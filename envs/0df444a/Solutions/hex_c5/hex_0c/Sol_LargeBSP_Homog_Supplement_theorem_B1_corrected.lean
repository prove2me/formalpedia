-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.theorem_B1_corrected
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:11.494121+00:00
-- url     : https://prove2.me/submissions/dc5c816b-cf78-4157-96fd-747aa0fb9199

import Mathlib
import Definitions.hex_c2.hex_37.Def_LargeBSP_Homog_Supplement_Budget
import Definitions.hex_d2.hex_0c.Def_LargeBSP_Homog_Supplement_Extremes

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement

/-- Theorem B1, p. A14, corrected on the whole printed interval `η_F ≤ b ≤ K_b η_F`. With
`k = ⌊b/η_F⌋`, `r = b - k η_F` and a positive discount at size `k` (`h k > 0`), the menu earns
`k (η_F - c)` in the limit, the benchmark and the optimum exceed this by `(r - c)^+`, and the printed
limit 1 in (B1) holds exactly when `r ≤ c`. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hXlaw : ∀ i, Measure.map (X i) P = ν)
    (hν0 : ν (Set.Iio 0) = 0)
    (hfinite : BddAbove {x : ℝ | cdf ν x < 1})
    (α : ℝ) (L : ℝ → ℝ) (htail : EndpointTail ν α L)
    (c : ℝ) (hc : 0 ≤ c) (hcη : c < endpoint ν)
    (Kb : ℕ) (b : ℝ) (hbl : endpoint ν ≤ b) (hbu : b ≤ (Kb : ℝ) * endpoint ν)
    (d : ℕ → ℝ) (hdω : Tendsto (fun N : ℕ => d N / extremeScale ν N) atTop atTop)
    (hdo : Tendsto d atTop (𝓝 0))
    (h : ℕ → ℝ) (hhmono : StrictMonoOn h (Set.Icc 1 Kb)) (hhk : 0 < h ⌊b / endpoint ν⌋₊) :
    let η : ℝ := endpoint ν
    let k : ℝ := (⌊b / η⌋₊ : ℝ)
    let r : ℝ := b - k * η
    let menuLimit : ℝ := k * (η - c)
    let bestLimit : ℝ := k * (η - c) + max (r - c) 0
    Tendsto (fun N : ℕ => budgetExpProfit P X c N (endpointMenu η Kb d h N) b)
      atTop (𝓝 menuLimit) ∧
    Tendsto (fun N : ℕ => budgetBenchmark P X c N b) atTop (𝓝 bestLimit) ∧
    Tendsto (fun N : ℕ => budgetOptProfit P X c N b) atTop (𝓝 bestLimit) ∧
    Tendsto (fun N : ℕ => budgetExpProfit P X c N (endpointMenu η Kb d h N) b /
      budgetBenchmark P X c N b) atTop (𝓝 (menuLimit / bestLimit)) ∧
    Tendsto (fun N : ℕ => budgetExpProfit P X c N (endpointMenu η Kb d h N) b /
      budgetOptProfit P X c N b) atTop (𝓝 (menuLimit / bestLimit)) ∧
    (Tendsto (fun N : ℕ => budgetExpProfit P X c N (endpointMenu η Kb d h N) b /
      budgetBenchmark P X c N b) atTop (𝓝 1) ↔ r ≤ c) := by
        intro η k r menuLimit bestLimit
        -- basic distribution facts
        have hηpos : 0 < η := lt_of_le_of_lt hc hcη
        have hne : (-1 : ℝ) ∈ {x : ℝ | cdf ν x < 1} := by
          show cdf ν (-1) < 1
          rw [cdf_eq_real]
          have : ν.real (Set.Iic (-1 : ℝ)) = 0 := by
            rw [measureReal_def]
            have h0 : ν (Set.Iic (-1 : ℝ)) = 0 :=
              measure_mono_null (fun x hx => by simp at hx ⊢; linarith) hν0
            simp [h0]
          rw [this]; norm_num
        have hFlt : ∀ t, t < η → cdf ν t < 1 := by
          intro t ht
          obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup ⟨_, hne⟩ ht
          exact lt_of_le_of_lt ((cdf ν).mono htx.le) hx
        have hFge : ∀ t, η < t → cdf ν t = 1 := by
          intro t ht
          by_contra hne1
          have h1 : cdf ν t < 1 := lt_of_le_of_ne (cdf_le_one ν t) hne1
          have : t ≤ η := le_csSup hfinite h1
          linarith
        have hPX : ∀ i t, P.real {ω | t < X i ω} = 1 - cdf ν t := by
          intro i t
          have : P {ω | t < X i ω} = ν (Set.Ioi t) := by
            rw [← hXlaw i, Measure.map_apply (hXm i) measurableSet_Ioi]; rfl
          rw [measureReal_def, this, ← measureReal_def, ← Set.compl_Iic,
            probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
        have hIoiη : ν (Set.Ioi η) = 0 := by
          have hU : Set.Ioi η = ⋃ n : ℕ, Set.Ioi (η + 1 / ((n : ℝ) + 1)) := by
            ext x; simp only [Set.mem_Ioi, Set.mem_iUnion]
            constructor
            · intro hx
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
              exact ⟨n, by linarith⟩
            · rintro ⟨n, hn⟩
              have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith
          rw [hU]
          refine measure_iUnion_null fun n => ?_
          have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have h1 := hFge (η + 1 / ((n : ℝ) + 1)) (by linarith)
          rw [cdf_eq_real] at h1
          rw [← Set.compl_Iic]
          have h2 : ν.real (Set.Iic (η + 1 / ((n : ℝ) + 1)))ᶜ = 0 := by
            rw [probReal_compl_eq_one_sub measurableSet_Iic, h1]; simp
          rwa [measureReal_eq_zero_iff] at h2
        have hXle : ∀ i, ∀ᵐ ω ∂P, X i ω ≤ η := by
          intro i
          have : P {ω | η < X i ω} = 0 := by
            rw [← hIoiη, ← hXlaw i, Measure.map_apply (hXm i) measurableSet_Ioi]; rfl
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω
          simpa using hω
        have hXge : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := by
          intro i
          have : P {ω | X i ω < 0} = 0 := by
            rw [← hν0, ← hXlaw i, Measure.map_apply (hXm i) measurableSet_Iio]; rfl
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with ω hω
          simpa using hω
        have hAll : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω ∧ X i ω ≤ η := by
          rw [ae_all_iff]; intro i
          filter_upwards [hXle i, hXge i] with ω h1 h2 using ⟨h2, h1⟩
        -- combinatorics of ranks
        have hrank_lt : ∀ (x : ℕ → ℝ) (N i j : ℕ), j < N →
            (x i < x j ∨ (x j = x i ∧ j < i)) → rank x N j < rank x N i := by
          intro x N i j hj hji
          unfold rank
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j, ?_, ?_⟩
            · simp [hj, hji]
            · simp
          · intro l hl
            simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
            refine ⟨hl.1, ?_⟩
            rcases hl.2 with h1 | ⟨h1, h2⟩ <;> rcases hji with h3 | ⟨h3, h4⟩
            · left; linarith
            · left; linarith
            · left; linarith
            · right; exact ⟨by linarith, by omega⟩
        have hrank_le : ∀ (x : ℕ → ℝ) (N i : ℕ), i < N → rank x N i < N := by
          intro x N i hi
          unfold rank
          calc ((Finset.range N).filter _).card ≤ ((Finset.range N).erase i).card := by
                apply Finset.card_le_card
                intro l hl
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hl ⊢
                refine ⟨?_, hl.1⟩
                rintro rfl
                rcases hl.2 with h1 | ⟨_, h2⟩
                · exact lt_irrefl _ h1
                · exact lt_irrefl _ h2
            _ < N := by rw [Finset.card_erase_of_mem (by simpa using hi)]; simp; omega
        have hrank_inj : ∀ (x : ℕ → ℝ) (N : ℕ), Set.InjOn (rank x N) (Finset.range N : Set ℕ) := by
          intro x N i hi j hj hij
          simp only [Finset.coe_range, Set.mem_Iio] at hi hj
          by_contra hne
          rcases lt_trichotomy (x i) (x j) with h1 | h1 | h1
          · have := hrank_lt x N i j hj (Or.inl h1); omega
          · rcases lt_or_gt_of_ne hne with h2 | h2
            · have := hrank_lt x N j i hi (Or.inr ⟨h1, h2⟩); omega
            · have := hrank_lt x N i j hj (Or.inr ⟨h1.symm, h2⟩); omega
          · have := hrank_lt x N j i hi (Or.inl h1); omega
        have hcard : ∀ (x : ℕ → ℝ) (N n : ℕ), (topSet x N n).card = min n N := by
          intro x N n
          have himg : (Finset.range N).image (rank x N) = Finset.range N := by
            apply Finset.eq_of_subset_of_card_le
            · intro m hm
              simp only [Finset.mem_image, Finset.mem_range] at hm ⊢
              obtain ⟨i, hi, rfl⟩ := hm
              exact hrank_le x N i hi
            · rw [Finset.card_image_of_injOn (hrank_inj x N)]
          unfold topSet
          rw [← Finset.card_image_of_injOn ((hrank_inj x N).mono (by
            intro a ha; simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha; simpa using ha.1))]
          have h2 : ((Finset.range N).filter (fun i => rank x N i < n)).image (rank x N)
              = Finset.range (min n N) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨i, ⟨hi, hlt⟩, rfl⟩
              have := hrank_le x N i hi
              omega
            · intro hm
              have hm' : m ∈ (Finset.range N).image (rank x N) := by
                rw [himg]; simp; omega
              simp only [Finset.mem_image, Finset.mem_range] at hm'
              obtain ⟨i, hi, rfl⟩ := hm'
              exact ⟨i, ⟨hi, by omega⟩, rfl⟩
          rw [h2, Finset.card_range]
        have hV0 : ∀ (x : ℕ → ℝ) (N : ℕ), V x N 0 = 0 := by
          intro x N; simp [V, topSet]
        have htop_mono : ∀ (x : ℕ → ℝ) (N m n : ℕ), m ≤ n → topSet x N m ⊆ topSet x N n := by
          intro x N m n hmn i hi
          simp only [topSet, Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, by omega⟩
        have hVlow : ∀ (x : ℕ → ℝ) (N : ℕ) (t : ℝ) (m n : ℕ), m ≤ n →
            n ≤ ((Finset.range N).filter (fun i => t < x i)).card →
            ((n : ℝ) - m) * t ≤ V x N n - V x N m := by
          intro x N t m n hmn hn
          have hnN : n ≤ N := le_trans hn (by
            calc _ ≤ (Finset.range N).card := Finset.card_filter_le _ _
              _ = N := Finset.card_range N)
          have hsub : topSet x N n ⊆ (Finset.range N).filter (fun i => t < x i) := by
            intro i hi
            simp only [topSet, Finset.mem_filter] at hi
            simp only [Finset.mem_filter]
            refine ⟨hi.1, ?_⟩
            by_contra hle
            push Not at hle
            have : ((Finset.range N).filter (fun i => t < x i)).card ≤ rank x N i := by
              unfold rank
              apply Finset.card_le_card
              intro j hj
              simp only [Finset.mem_filter] at hj ⊢
              exact ⟨hj.1, Or.inl (lt_of_le_of_lt hle hj.2)⟩
            omega
          unfold V
          rw [← Finset.sum_sdiff (htop_mono x N m n hmn)]
          have hc2 : (topSet x N n \ topSet x N m).card = n - m := by
            rw [Finset.card_sdiff_of_subset (htop_mono x N m n hmn), hcard, hcard]; omega
          have : ∑ i ∈ topSet x N n \ topSet x N m, t ≤ ∑ i ∈ topSet x N n \ topSet x N m, x i := by
            apply Finset.sum_le_sum
            intro i hi
            have := hsub (Finset.sdiff_subset hi)
            simp only [Finset.mem_filter] at this
            exact this.2.le
          rw [Finset.sum_const, hc2, nsmul_eq_mul, Nat.cast_sub hmn] at this
          linarith
        have hVup : ∀ (x : ℕ → ℝ) (N n : ℕ), (∀ i, 0 ≤ x i ∧ x i ≤ η) →
            0 ≤ V x N n ∧ V x N n ≤ n * η := by
          intro x N n hx
          constructor
          · exact Finset.sum_nonneg fun i _ => (hx i).1
          · unfold V
            calc ∑ i ∈ topSet x N n, x i ≤ ∑ i ∈ topSet x N n, η :=
                  Finset.sum_le_sum fun i _ => (hx i).2
              _ = (min n N : ℕ) * η := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
              _ ≤ n * η := by
                  apply mul_le_mul_of_nonneg_right _ hηpos.le
                  exact_mod_cast min_le_left n N
        -- measurability
        have hrankm : ∀ N i, Measurable (fun ω => rank (fun j => X j ω) N i) := by
          intro N i
          have : (fun ω => rank (fun j => X j ω) N i) = fun ω => ∑ j ∈ Finset.range N,
              (if (X i ω < X j ω ∨ (X j ω = X i ω ∧ j < i)) then 1 else 0) := by
            funext ω; simp only [rank, Finset.card_filter]
          rw [this]
          refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
          exact (measurableSet_lt (hXm i) (hXm j)).union
            ((measurableSet_eq_fun (hXm j) (hXm i)).inter (MeasurableSet.const _))
        have hVm : ∀ N n, Measurable (fun ω => V (fun j => X j ω) N n) := by
          intro N n
          have : (fun ω => V (fun j => X j ω) N n) = fun ω => ∑ i ∈ Finset.range N,
              (if rank (fun j => X j ω) N i < n then X i ω else 0) := by
            funext ω; simp only [V, topSet, Finset.sum_filter]
          rw [this]
          exact Finset.measurable_sum _ fun i _ => Measurable.ite
            (measurableSet_lt (hrankm N i) measurable_const) (hXm i) measurable_const
        have hcountm : ∀ N (t : ℝ), Measurable
            (fun ω => ((Finset.range N).filter (fun i => t < X i ω)).card) := by
          intro N t
          have : (fun ω => ((Finset.range N).filter (fun i => t < X i ω)).card) = fun ω =>
              ∑ i ∈ Finset.range N, (if t < X i ω then 1 else 0) := by
            funext ω; simp only [Finset.card_filter]
          rw [this]
          exact Finset.measurable_sum _ fun i _ => Measurable.ite
            (measurableSet_lt measurable_const (hXm i)) measurable_const measurable_const
        have hsInf : ∀ (S : Set ℕ) (n : ℕ), S.Nonempty → (sInf S = n ↔ n ∈ S ∧ ∀ m < n, m ∉ S) := by
          intro S n hS
          constructor
          · rintro rfl
            exact ⟨Nat.sInf_mem hS, fun m hm => Nat.notMem_of_lt_sInf hm⟩
          · rintro ⟨hn, hlt⟩
            apply le_antisymm (Nat.sInf_le hn)
            by_contra hcon
            push Not at hcon
            exact hlt _ hcon (Nat.sInf_mem hS)
        have hchoice_ne : ∀ (x : ℕ → ℝ) N p, ({n : ℕ | n ∈ affordable N p b ∧
            ∀ k ∈ affordable N p b, surplus x N p k ≤ surplus x N p n}).Nonempty := by
          intro x N p
          obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (affordable N p b) (fun m => surplus x N p m)
            ⟨0, by simp [affordable]⟩
          exact ⟨n, hn, hmax⟩
        have hsurm : ∀ N p m, Measurable (fun ω => surplus (fun j => X j ω) N p m) := by
          intro N p m
          exact (hVm N m).sub measurable_const
        have hchoicem : ∀ N p, Measurable (fun ω => budgetChoice (fun j => X j ω) N p b) := by
          intro N p
          have hmem : ∀ n, MeasurableSet {ω | n ∈ affordable N p b ∧ ∀ k ∈ affordable N p b,
              surplus (fun j => X j ω) N p k ≤ surplus (fun j => X j ω) N p n} := by
            intro n
            by_cases hn : n ∈ affordable N p b
            · simp only [hn, true_and]
              have : {ω | ∀ k ∈ affordable N p b,
                  surplus (fun j => X j ω) N p k ≤ surplus (fun j => X j ω) N p n} =
                  ⋂ k ∈ affordable N p b, {ω | surplus (fun j => X j ω) N p k ≤
                    surplus (fun j => X j ω) N p n} := by
                ext ω; simp
              rw [this]
              exact Finset.measurableSet_biInter _ fun k _ => measurableSet_le (hsurm N p k) (hsurm N p n)
            · simp [hn]
          apply measurable_to_countable'
          intro n
          have : (fun ω => budgetChoice (fun j => X j ω) N p b) ⁻¹' {n} =
              {ω | n ∈ affordable N p b ∧ ∀ k ∈ affordable N p b,
                surplus (fun j => X j ω) N p k ≤ surplus (fun j => X j ω) N p n} ∩
              ⋂ m ∈ Finset.range n, {ω | m ∈ affordable N p b ∧ ∀ k ∈ affordable N p b,
                surplus (fun j => X j ω) N p k ≤ surplus (fun j => X j ω) N p m}ᶜ := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_singleton_iff, budgetChoice]
            rw [hsInf _ _ (hchoice_ne _ N p)]
            simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
            rfl
          rw [this]
          exact (hmem n).inter (Finset.measurableSet_biInter _ fun m _ => (hmem m).compl)
        have hprofm : ∀ N p, Measurable (fun ω => budgetProfit (fun j => X j ω) c N p b) := by
          intro N p
          have : (fun ω => budgetProfit (fun j => X j ω) c N p b) =
              (fun m : ℕ => if m = 0 then (0:ℝ) else price p m - (m : ℝ) * c) ∘
                (fun ω => budgetChoice (fun j => X j ω) N p b) := by
            funext ω; simp [budgetProfit]
          rw [this]
          exact Measurable.of_discrete.comp (hchoicem N p)
        have hbenchm : ∀ N, Measurable (fun ω => ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n b - (n : ℝ) * c)).sup' (by simp) id) := by
          intro N
          have : (fun ω => ((Finset.range (N + 1)).image
            (fun n => restrictedValue (fun i => X i ω) N n b - (n : ℝ) * c)).sup' (by simp) id) =
              fun ω => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
                (fun n => restrictedValue (fun i => X i ω) N n b - (n : ℝ) * c) := by
            funext ω; rw [Finset.sup'_image]; rfl
          rw [this]
          refine Finset.measurable_range_sup'' fun n _ => ?_
          exact ((hVm N n).min measurable_const).sub measurable_const
        -- concentration of exceedance counts
        have hcheb : ∀ (t : ℕ → ℝ) (m : ℕ),
            Tendsto (fun N : ℕ => (N : ℝ) * (1 - cdf ν (t N))) atTop atTop →
            Tendsto (fun N : ℕ => P.real {ω | ((Finset.range N).filter (fun i => t N < X i ω)).card < m})
              atTop (𝓝 0) := by
          intro t m ht
          have key : ∀ N : ℕ, (2 * (m:ℝ) + 1) ≤ (N : ℝ) * (1 - cdf ν (t N)) →
              P.real {ω | ((Finset.range N).filter (fun i => t N < X i ω)).card < m} ≤
                4 / ((N : ℝ) * (1 - cdf ν (t N))) := by
            intro N hN
            set q := 1 - cdf ν (t N) with hq
            set y := (N:ℝ) * q with hy
            let Y : ℕ → Ω → ℝ := fun i ω => (Set.Ioi (t N)).indicator (1 : ℝ → ℝ) (X i ω)
            have hYeq : ∀ i, Y i = {ω | t N < X i ω}.indicator 1 := by
              intro i; funext ω; simp [Y, Set.indicator]
            have hYm : ∀ i, Measurable (Y i) := fun i =>
              (measurable_const.indicator measurableSet_Ioi).comp (hXm i)
            have hYb : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1 := by
              intro i ω; simp only [Y, Set.indicator]; split_ifs <;> norm_num
            have hYL2 : ∀ i, MemLp (Y i) 2 P := fun i =>
              MemLp.of_bound (hYm i).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hYb i ω])
            have hYint : ∀ i, ∫ ω, Y i ω ∂P = q := by
              intro i
              rw [hYeq, integral_indicator_one (measurableSet_lt measurable_const (hXm i)), hPX]
            have hYsq : ∀ i, Y i ^ 2 = Y i := by
              intro i; funext ω; simp only [Pi.pow_apply, Y, Set.indicator]; split_ifs <;> simp
            have hvarY : ∀ i, variance (Y i) P ≤ q := by
              intro i
              have := variance_le_expectation_sq (μ := P) (hYm i).aestronglyMeasurable
              rw [hYsq] at this
              rwa [hYint] at this
            have hind : Set.Pairwise ↑(Finset.range N) fun i j => IndepFun (Y i) (Y j) P := by
              intro i _ j _ hij
              have := hXi.comp (fun _ => (Set.Ioi (t N)).indicator (1 : ℝ → ℝ))
                (fun _ => measurable_const.indicator measurableSet_Ioi)
              exact this.indepFun hij
            set S : Ω → ℝ := ∑ i ∈ Finset.range N, Y i with hS
            have hSapp : ∀ ω, S ω = ((Finset.range N).filter (fun i => t N < X i ω)).card := by
              intro ω
              rw [hS, Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Y, Set.indicator, Set.mem_Ioi]; split_ifs <;> simp
            have hES : ∫ ω, S ω ∂P = y := by
              rw [hS]
              simp_rw [Finset.sum_apply]
              rw [integral_finset_sum _ fun i _ => (hYL2 i).integrable one_le_two]
              simp [hYint, hy]
            have hvarS : variance S P ≤ y := by
              rw [hS, IndepFun.variance_sum (fun i _ => hYL2 i) hind]
              calc ∑ i ∈ Finset.range N, variance (Y i) P ≤ ∑ i ∈ Finset.range N, q :=
                    Finset.sum_le_sum fun i _ => hvarY i
                _ = y := by simp [hy]
            have hSL2 : MemLp S 2 P := by
              rw [hS]; exact memLp_finset_sum' _ fun i _ => hYL2 i
            have hym : 0 < y - m := by linarith
            have hcheb := meas_ge_le_variance_div_sq hSL2 hym
            have hsub : {ω | ((Finset.range N).filter (fun i => t N < X i ω)).card < m} ⊆
                {ω | y - m ≤ |S ω - ∫ ω, S ω ∂P|} := by
              intro ω hω
              simp only [Set.mem_setOf_eq] at hω ⊢
              rw [hES, hSapp]
              have : (((Finset.range N).filter (fun i => t N < X i ω)).card : ℝ) < m := by
                exact_mod_cast hω
              rw [abs_sub_comm, abs_of_pos (by linarith)]
              linarith
            have h1 : P.real {ω | ((Finset.range N).filter (fun i => t N < X i ω)).card < m} ≤
                variance S P / (y - m) ^ 2 := by
              apply le_trans (measureReal_mono hsub)
              rw [measureReal_def]
              exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
            have hypos : 0 < y := by linarith
            calc _ ≤ variance S P / (y - m) ^ 2 := h1
              _ ≤ y / (y - m) ^ 2 := by gcongr
              _ ≤ 4 / y := by
                rw [div_le_div_iff₀ (by positivity) hypos]
                have h8 := mul_nonneg (show (0:ℝ) ≤ y - 2*m by linarith only [hN, hy]) (show (0:ℝ) ≤ 3*y - 2*m by linarith only [hN, hy]); nlinarith only [h8]
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (Tendsto.div_atTop tendsto_const_nhds ht)
          · exact Eventually.of_forall fun N => measureReal_nonneg
          · filter_upwards [ht.eventually_ge_atTop (2 * (m:ℝ) + 1)] with N hN using key N hN
        -- quantile / scale facts
        have hFη : cdf ν η = 1 := by
          rw [cdf_eq_real]
          have h2 : ν.real (Set.Iic η)ᶜ = 0 := by
            rw [Set.compl_Iic, measureReal_def, hIoiη]; simp
          rw [probReal_compl_eq_one_sub measurableSet_Iic] at h2; linarith
        have hQ : ∀ N : ℕ, 2 ≤ N → ∀ y, y < η - extremeScale ν N → cdf ν y < 1 - 1 / (N : ℝ) := by
          intro N hN y hy
          have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
          have hpos : 0 < 1 - 1 / (N : ℝ) := by
            rw [sub_pos, div_lt_one (by linarith)]; linarith
          unfold extremeScale at hy
          replace hy : y < quantile (cdf ν) (1 - 1 / (N : ℝ)) := by
            have : η = endpoint ν := rfl
            linarith
          by_cases hy0 : y < 0
          · have : cdf ν y = 0 := by
              rw [cdf_eq_real, measureReal_def]
              have : ν (Set.Iic y) = 0 :=
                measure_mono_null (fun z hz => by simp at hz ⊢; linarith) hν0
              simp [this]
            linarith
          · by_contra hcon
            push Not at hcon hy0
            have : quantile (cdf ν) (1 - 1 / (N : ℝ)) ≤ y :=
              csInf_le ⟨0, fun z hz => hz.1⟩ ⟨hy0, hcon⟩
            linarith
        have hsnn : ∀ N : ℕ, 0 ≤ extremeScale ν N := by
          intro N
          unfold extremeScale
          have : quantile (cdf ν) (1 - 1 / (N : ℝ)) ≤ η := by
            apply csInf_le ⟨0, fun z hz => hz.1⟩
            refine ⟨hηpos.le, ?_⟩
            show 1 - 1 / (N:ℝ) ≤ cdf ν η
            rw [hFη]
            have : 0 ≤ 1 / (N:ℝ) := by positivity
            linarith
          show 0 ≤ η - _
          linarith
        have hdpos : ∀ M : ℝ, 0 < M → ∀ᶠ N : ℕ in atTop,
            0 < extremeScale ν N ∧ M * extremeScale ν N ≤ d N := by
          intro M hM
          filter_upwards [hdω.eventually_ge_atTop M] with N hN
          have hs : 0 < extremeScale ν N := by
            rcases (hsnn N).lt_or_eq with h1 | h1
            · exact h1
            · rw [← h1, div_zero] at hN; linarith
          exact ⟨hs, by rwa [le_div_iff₀ hs] at hN⟩
        have hs0 : Tendsto (fun N => extremeScale ν N) atTop (𝓝[>] 0) := by
          apply tendsto_nhdsWithin_iff.2
          constructor
          · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdo
            · exact Eventually.of_forall hsnn
            · filter_upwards [hdpos 1 one_pos] with N hN; linarith [hN.2]
          · filter_upwards [hdpos 1 one_pos] with N hN using hN.1
        have hxN : Tendsto (fun N => (2 * extremeScale ν N)⁻¹) atTop atTop := by
          apply tendsto_inv_nhdsGT_zero.comp
          have := hs0
          rw [tendsto_nhdsWithin_iff] at this ⊢
          refine ⟨by simpa using this.1.const_mul 2, ?_⟩
          filter_upwards [this.2] with N hN
          simp only [Set.mem_Ioi] at hN ⊢; linarith
        have htailN : ∀ ε : ℝ, 0 < ε →
            Tendsto (fun N : ℕ => (N : ℝ) * (1 - cdf ν (η - ε * d N))) atTop atTop := by
          intro ε hε
          rw [tendsto_atTop]
          intro B
          obtain ⟨A, hA1, hAB⟩ := ((eventually_ge_atTop (1:ℝ)).and
            ((tendsto_rpow_atTop htail.1).eventually_ge_atTop (4 * max B 1))).exists
          have hApos : 0 < A := by linarith
          have hL := (htail.2.1 A⁻¹ (inv_pos.2 hApos)).comp hxN
          have hxA : Tendsto (fun N => A⁻¹ * (2 * extremeScale ν N)⁻¹) atTop atTop :=
            hxN.const_mul_atTop (inv_pos.2 hApos)
          filter_upwards [eventually_ge_atTop 2, hdpos (2 * A / ε) (by positivity),
            hxN.eventually htail.2.2, hxA.eventually htail.2.2,
            hL.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with N hN2 hdN hT1 hT2 hL2
          obtain ⟨hs, hds⟩ := hdN
          set s := extremeScale ν N with hsdef
          set x := (2 * s)⁻¹ with hx
          simp only [Function.comp] at hL2 hT1 hT2
          have hxpos : 0 < x := by positivity
          have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN2
          -- lower bound at x
          have h1x : 1 / x = 2 * s := by rw [hx, one_div, inv_inv]
          have h1xA : 1 / (A⁻¹ * x) = 2 * A * s := by
            rw [hx]; field_simp
          rw [h1x] at hT1
          rw [h1xA] at hT2
          have hG : 1 / (N:ℝ) < x ^ (-α) * L x := by
            rw [← hT1]
            have := hQ N hN2 (η - 2 * s) (by linarith)
            linarith
          have hxα : 0 < x ^ (-α) := Real.rpow_pos_of_pos hxpos _
          have hLx : 0 < L x := by
            have : 0 < x ^ (-α) * L x := lt_trans (by positivity) hG
            exact pos_of_mul_pos_right this hxα.le
          have hLA : L x / 2 ≤ L (A⁻¹ * x) := by
            have := hL2.le
            rw [le_div_iff₀ hLx] at this; linarith
          have hpow : (A⁻¹ * x) ^ (-α) = A ^ α * x ^ (-α) := by
            rw [Real.mul_rpow (by positivity) hxpos.le, Real.inv_rpow hApos.le, Real.rpow_neg hApos.le,
              inv_inv]
          have hmono : cdf ν (η - ε * d N) ≤ cdf ν (η - 2 * A * s) := by
            apply (cdf ν).mono
            have : 2 * A * s ≤ ε * d N := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hds; linarith
            linarith
          have hAα : 4 * max B 1 ≤ A ^ α := hAB
          have hNpos : (0:ℝ) < N := by linarith
          have : 1 - cdf ν (η - ε * d N) ≥ A ^ α * (x ^ (-α) * L x) / 2 := by
            have h3 : 1 - cdf ν (η - 2 * A * s) = A ^ α * x ^ (-α) * L (A⁻¹ * x) := by
              rw [hT2, hpow]
            have h4 : A ^ α * x ^ (-α) * (L x / 2) ≤ A ^ α * x ^ (-α) * L (A⁻¹ * x) := by
              apply mul_le_mul_of_nonneg_left hLA; positivity
            linarith only [hmono, h3, h4]
          have h5 : A ^ α * (x ^ (-α) * L x) / 2 ≥ A ^ α * (1 / (N:ℝ)) / 2 := by
            have : 0 ≤ A ^ α := by positivity
            have h5a := mul_le_mul_of_nonneg_left hG.le this; linarith only [h5a]
          have h6 : (N:ℝ) * (A ^ α * (1 / (N:ℝ)) / 2) = A ^ α / 2 := by field_simp
          have h7 : (N:ℝ) * (1 - cdf ν (η - ε * d N)) ≥ A ^ α / 2 := by
            rw [← h6]; apply mul_le_mul_of_nonneg_left _ hNpos.le; linarith
          have : B ≤ max B 1 := le_max_left _ _
          have : (1:ℝ) ≤ max B 1 := le_max_right _ _
          linarith
        -- generic limit of integrals
        have hlim : ∀ (f : ℕ → Ω → ℝ) (a e : ℕ → ℝ) (K A : ℝ) (B : ℕ → Set Ω), 0 ≤ K →
            (∀ N, Measurable (f N)) → (∀ N, MeasurableSet (B N)) →
            (∀ᶠ N in atTop, ∀ᵐ ω ∂P, |f N ω - a N| ≤ e N + K * (B N).indicator 1 ω) →
            Tendsto a atTop (𝓝 A) → Tendsto e atTop (𝓝 0) →
            Tendsto (fun N => P.real (B N)) atTop (𝓝 0) →
            Tendsto (fun N => ∫ ω, f N ω ∂P) atTop (𝓝 A) := by
          intro f a e K A B hK hfm hBm hb ha he hB
          have hbd : ∀ᶠ N in atTop, |∫ ω, f N ω ∂P - a N| ≤ e N + K * P.real (B N) := by
            filter_upwards [hb] with N hN
            have hind : ∀ ω, 0 ≤ (B N).indicator (1 : Ω → ℝ) ω ∧ (B N).indicator (1 : Ω → ℝ) ω ≤ 1 := by
              intro ω; simp only [Set.indicator]; split_ifs <;> simp
            have hint : Integrable (f N) P := by
              refine Integrable.mono' (integrable_const (|a N| + |e N| + K))
                (hfm N).aestronglyMeasurable ?_
              filter_upwards [hN] with ω hω
              rw [Real.norm_eq_abs]
              have := hind ω
              have h1 : K * (B N).indicator 1 ω ≤ K := by have h1a := mul_le_mul_of_nonneg_left (hind ω).2 hK; linarith only [h1a]
              have := abs_sub_abs_le_abs_sub (f N ω) (a N)
              have := le_abs_self (e N)
              linarith
            have hindint : Integrable ((B N).indicator (1 : Ω → ℝ)) P :=
              (integrable_const (1:ℝ)).indicator (hBm N)
            have h1 : ∫ ω, f N ω ∂P - a N = ∫ ω, (f N ω - a N) ∂P := by
              rw [integral_sub hint (integrable_const _)]; simp
            rw [h1]
            calc |∫ ω, (f N ω - a N) ∂P| ≤ ∫ ω, |f N ω - a N| ∂P := abs_integral_le_integral_abs
              _ ≤ ∫ ω, (e N + K * (B N).indicator 1 ω) ∂P := by
                  apply integral_mono_ae (hint.sub (integrable_const _)).abs
                    ((integrable_const _).add (hindint.const_mul K)) hN
              _ = e N + K * P.real (B N) := by
                  rw [integral_add (integrable_const _) (hindint.const_mul K), integral_const_mul,
                    integral_indicator_one (hBm N)]
                  simp
          have h0 : Tendsto (fun N => ∫ ω, f N ω ∂P - a N) atTop (𝓝 0) := by
            apply squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbd)
            simpa using he.add (hB.const_mul K)
          simpa using h0.add ha
        -- the integer part
        set kn := ⌊b / η⌋₊ with hkn
        have hkdef : k = (kn:ℝ) := rfl
        have hk1 : 1 ≤ kn := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hηpos).2 hbl)
        have hkKb : kn ≤ Kb := Nat.floor_le_of_le (by rw [div_le_iff₀ hηpos]; exact hbu)
        have hkb : (kn:ℝ) * η ≤ b := by
          have := Nat.floor_le (div_nonneg (by linarith) hηpos.le : 0 ≤ b / η)
          rwa [le_div_iff₀ hηpos] at this
        have hbk1 : b < ((kn:ℝ) + 1) * η := by
          have := Nat.lt_floor_add_one (b / η)
          rwa [div_lt_iff₀ hηpos] at this
        have hhk' : 0 < h kn := hhk
        let g : ℕ → ℝ := fun m => if m = 0 then 0 else h m
        have hgpos : ∀ m, m < kn → 0 < g kn - g m := by
          intro m hm
          have hkn0 : kn ≠ 0 := by omega
          simp only [g, hkn0, if_false]
          by_cases hm0 : m = 0
          · simp [hm0, hhk']
          · simp only [hm0, if_false, sub_pos]
            exact hhmono ⟨by omega, by omega⟩ ⟨hk1, hkKb⟩ hm
        obtain ⟨m0, hm0, hθmin⟩ := Finset.exists_min_image (Finset.range kn) (fun m => g kn - g m)
          ⟨0, by simp; omega⟩
        set θ := g kn - g m0 with hθ
        have hθpos : 0 < θ := hgpos m0 (by simpa using hm0)
        have hθle : ∀ m, m < kn → θ ≤ g kn - g m := fun m hm => hθmin m (by simpa using hm)
        have hknpos : (0:ℝ) < kn := by exact_mod_cast hk1
        set ε := θ / (2 * kn) with hε
        have hεpos : 0 < ε := by positivity
        have hknε : (kn:ℝ) * ε = θ / 2 := by rw [hε]; field_simp
        let t : ℕ → ℝ := fun N => η - ε * d N
        have hBad := hcheb t (kn + 1) (htailN ε hεpos)
        have ht_lim : Tendsto t atTop (𝓝 η) := by
          have := (hdo.const_mul ε).const_sub η
          simpa [t] using this
        -- eventual conditions
        have hEV : ∀ᶠ N : ℕ in atTop, kn + 1 ≤ N ∧ 0 < d N ∧ |d N| ≤ 1 ∧
            (∀ n ∈ Finset.range (Kb + 1), kn < n → b < (n:ℝ) * η - h n * d N) ∧
            (∀ n ∈ Finset.range (Kb + 1), n < kn → (n:ℝ) * η - h n * d N ≤ b) ∧
            b < ((kn:ℝ) + 1) * t N := by
          have e1 : ∀ n : ℕ, Tendsto (fun N => (n:ℝ) * η - h n * d N) atTop (𝓝 ((n:ℝ) * η)) := by
            intro n
            simpa using (hdo.const_mul (h n)).const_sub ((n:ℝ) * η)
          have c3 : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.range (Kb + 1), kn < n →
              b < (n:ℝ) * η - h n * d N := by
            refine (Filter.eventually_all_finset _).2 (fun n _ => ?_)
            by_cases hn : kn < n
            · have : b < (n:ℝ) * η := by
                have : ((kn:ℝ) + 1) ≤ n := by exact_mod_cast hn
                have h5a := mul_le_mul_of_nonneg_right this hηpos.le; linarith only [h5a, hbk1]
              filter_upwards [(e1 n).eventually (lt_mem_nhds this)] with N hN _ using hN
            · exact Eventually.of_forall fun N h' => absurd h' hn
          have c4 : ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.range (Kb + 1), n < kn →
              (n:ℝ) * η - h n * d N ≤ b := by
            refine (Filter.eventually_all_finset _).2 (fun n _ => ?_)
            by_cases hn : n < kn
            · have : (n:ℝ) * η < b := by
                have : (n:ℝ) + 1 ≤ kn := by exact_mod_cast hn
                have h5a := mul_le_mul_of_nonneg_right this hηpos.le; linarith only [h5a, hkb, hηpos]
              filter_upwards [(e1 n).eventually (gt_mem_nhds this)] with N hN _ using hN.le
            · exact Eventually.of_forall fun N h' => absurd h' hn
          have c5 : ∀ᶠ N : ℕ in atTop, b < ((kn:ℝ) + 1) * t N :=
            (ht_lim.const_mul ((kn:ℝ) + 1)).eventually (lt_mem_nhds hbk1)
          have c2 : ∀ᶠ N : ℕ in atTop, |d N| ≤ 1 :=
            (hdo.abs).eventually (ge_mem_nhds (by simp))
          filter_upwards [eventually_ge_atTop (kn + 1), hdpos 1 one_pos, c2, c3, c4, c5]
            with N h1 h2 h3 h4 h5 h6
          exact ⟨h1, by linarith [h2.1, h2.2], h3, h4, h5, h6⟩
        have hEV2 : ∀ᶠ N : ℕ in atTop, 2 * ε * d N ≤ η := by
          have := hdo.const_mul (2 * ε)
          rw [mul_zero] at this
          exact this.eventually (ge_mem_nhds hηpos)
        have hchoice_mem : ∀ (x : ℕ → ℝ) N p, budgetChoice x N p b ∈ affordable N p b ∧
            ∀ k ∈ affordable N p b, surplus x N p k ≤ surplus x N p (budgetChoice x N p b) :=
          fun x N p => Nat.sInf_mem (hchoice_ne x N p)
        have hbpos : 0 < b := by linarith
        have hprof_eq : ∀ (x : ℕ → ℝ) N p, budgetProfit x c N p b =
            price p (budgetChoice x N p b) - (budgetChoice x N p b : ℝ) * c := by
          intro x N p
          unfold budgetProfit
          split_ifs with h0
          · rw [h0]; simp [price]
          · rfl
        set H : ℝ := ∑ m ∈ Finset.range (kn + 1), |g m| with hHdef
        have hH0 : 0 ≤ H := Finset.sum_nonneg fun m _ => abs_nonneg _
        have hgH : ∀ m, m ≤ kn → |g m| ≤ H := by
          intro m hm
          exact Finset.single_le_sum (f := fun m => |g m|) (fun i _ => abs_nonneg _)
            (Finset.mem_range.2 (by omega))
        have hkn0 : kn ≠ 0 := by omega
        have hgk : g kn = h kn := by simp [g, hkn0]
        set Bset : ℕ → Set Ω := fun N =>
          {ω | ((Finset.range N).filter (fun i => t N < X i ω)).card < kn + 1} with hBset
        have hBm : ∀ N, MeasurableSet (Bset N) := fun N =>
          measurableSet_lt (hcountm N (t N)) measurable_const
        have hindic : ∀ N ω, ω ∈ Bset N → (Bset N).indicator (1 : Ω → ℝ) ω = 1 := fun N ω hω => by
          simp [Set.indicator_of_mem hω]
        have hindic0 : ∀ N ω, ω ∉ Bset N → (Bset N).indicator (1 : Ω → ℝ) ω = 0 := fun N ω hω => by
          simp [Set.indicator_of_notMem hω]
        -- part 1
        have hpart1 : Tendsto (fun N : ℕ => budgetExpProfit P X c N (endpointMenu η Kb d h N) b)
            atTop (𝓝 menuLimit) := by
          have ha : Tendsto (fun N : ℕ => (kn:ℝ) * η - h kn * d N - kn * c) atTop (𝓝 menuLimit) := by
            have := ((hdo.const_mul (h kn)).const_sub ((kn:ℝ) * η)).sub_const ((kn:ℝ) * c)
            simp only [mul_zero, sub_zero] at this
            convert this using 2
            show (kn:ℝ) * (η - c) = _
            ring
          refine hlim (fun N ω => budgetProfit (fun i => X i ω) c N (endpointMenu η Kb d h N) b)
            (fun N => (kn:ℝ) * η - h kn * d N - kn * c) (fun _ => 0)
            (2 * ((kn:ℝ) * η + kn * c + H)) menuLimit Bset (by positivity)
            (fun N => hprofm N _) hBm ?_ ha tendsto_const_nhds hBad
          filter_upwards [hEV] with N hNev
          obtain ⟨hN1, hd0, hd1, hgt, -, -⟩ := hNev
          refine Eventually.of_forall fun ω => ?_
          beta_reduce
          set x : ℕ → ℝ := fun i => X i ω with hx
          set p := endpointMenu η Kb d h N with hp
          have hpr : ∀ n, n ≤ min Kb N → price p n = n * η - g n * d N := by
            intro n hn
            by_cases hn0 : n = 0
            · subst hn0; simp [price, g]
            · have e1 : p n = (((n:ℝ) * η - h n * d N : ℝ) : WithTop ℝ) := by rw [hp]; exact if_pos hn
              rw [show price p n = WithTop.untopD 0 (p n) from if_neg hn0, e1, WithTop.untopD_coe]
              simp only [g, hn0, if_false]
          have haff : ∀ n ∈ affordable N p b, n ≤ kn ∧ n ≤ min Kb N := by
            intro n hn
            simp only [affordable, offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hn
            rcases hn with rfl | ⟨rfl | ⟨⟨hn1, hnN⟩, hntop⟩, hnb⟩
            · omega
            · omega
            · have hnK : n ≤ min Kb N := by
                by_contra hcon
                apply hntop
                simp [hp, endpointMenu, hcon]
              refine ⟨?_, hnK⟩
              by_contra hcon
              push Not at hcon
              have := hgt n (Finset.mem_range.2 (by omega)) hcon
              rw [hpr n hnK] at hnb
              have hgn : g n = h n := by simp [g, show n ≠ 0 by omega]
              rw [hgn] at hnb
              linarith
          have hkK : kn ≤ min Kb N := le_min hkKb (by omega)
          have hkaff : kn ∈ affordable N p b := by
            simp only [affordable, offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
            right
            refine ⟨Or.inr ⟨⟨hk1, by omega⟩, ?_⟩, ?_⟩
            · rw [hp]; simp only [endpointMenu, if_pos hkK]; exact WithTop.coe_ne_top
            · rw [hpr kn hkK, hgk]
              have : 0 < h kn * d N := mul_pos hhk' hd0
              linarith
          obtain ⟨hcm, hcmax⟩ := hchoice_mem x N p
          set m := budgetChoice x N p b with hm
          obtain ⟨hmk, hmK⟩ := haff m hcm
          rw [hprof_eq, ← hm, hpr m hmK]
          by_cases hB : ω ∈ Bset N
          · rw [hindic N ω hB, mul_one, zero_add]
            have hmR : (m:ℝ) ≤ kn := by exact_mod_cast hmk
            have hm0 : (0:ℝ) ≤ m := by positivity
            have h1 : |g m * d N| ≤ H := by
              rw [abs_mul]
              calc |g m| * |d N| ≤ |g m| * 1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
                _ ≤ H := by rw [mul_one]; exact hgH m hmk
            have h2 : |h kn * d N| ≤ H := by
              rw [abs_mul, ← hgk]
              calc |g kn| * |d N| ≤ |g kn| * 1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
                _ ≤ H := by rw [mul_one]; exact hgH kn le_rfl
            have hmη := mul_le_mul_of_nonneg_right hmR hηpos.le
            have hmc := mul_le_mul_of_nonneg_right hmR hc
            have hmη0 := mul_nonneg hm0 hηpos.le
            have hmc0 := mul_nonneg hm0 hc
            rw [abs_le] at h1 h2 ⊢
            constructor
            · linarith only [h1, h2, hmη, hmc, hmη0, hmc0, hH0]
            · linarith only [h1, h2, hmη, hmc, hmη0, hmc0, hH0]
          · rw [hindic0 N ω hB, mul_zero, zero_add]
            have hGood : kn + 1 ≤ ((Finset.range N).filter (fun i => t N < X i ω)).card := by
              simp only [hBset, Set.mem_setOf_eq, not_lt] at hB; exact hB
            have hmeq : m = kn := by
              by_contra hne
              have hlt : m < kn := lt_of_le_of_ne hmk hne
              have h1 := hcmax kn hkaff
              simp only [surplus] at h1
              rw [hpr kn hkK, hpr m hmK] at h1
              have h2 := hVlow x N (t N) m kn hlt.le (le_trans (Nat.le_succ kn) hGood)
              have h3 := hθle m hlt
              have hmR : (m:ℝ) ≤ kn := by exact_mod_cast hmk
              have hm0 : (0:ℝ) ≤ m := by positivity
              have h4 : ((kn:ℝ) - m) * (ε * d N) ≤ kn * (ε * d N) := by
                have h4a : 0 ≤ ε * d N := mul_nonneg hεpos.le hd0.le
                have h4b := mul_le_mul_of_nonneg_right (show (kn:ℝ) - m ≤ kn by linarith only [hm0]) h4a
                exact h4b
              have h5 : θ * d N ≤ (g kn - g m) * d N := mul_le_mul_of_nonneg_right h3 hd0.le
              have h6 : (kn:ℝ) * (ε * d N) = θ / 2 * d N := by rw [← mul_assoc, hknε]
              have h7 : 0 < θ / 2 * d N := by positivity
              simp only [t] at h2
              linarith only [h1, h2, h4, h5, h6, h7]
            rw [hmeq, hgk]
            simp
        have hηc : c < η := hcη
        -- part 2
        set Sb : ℕ → Ω → ℝ := fun N ω => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
            (fun n => restrictedValue (fun i => X i ω) N n b - (n : ℝ) * c) with hSbdef
        have hbench_eq : ∀ N, budgetBenchmark P X c N b = ∫ ω, Sb N ω ∂P := by
          intro N; unfold budgetBenchmark; congr 1; funext ω; rw [Finset.sup'_image]; rfl
        have hSbm : ∀ N, Measurable (Sb N) := by
          intro N
          exact Finset.measurable_range_sup'' fun n _ =>
            ((hVm N n).min measurable_const).sub measurable_const
        have hSb_ge : ∀ N ω n, n ≤ N → min (V (fun i => X i ω) N n) b - (n:ℝ) * c ≤ Sb N ω := by
          intro N ω n hn
          exact Finset.le_sup' (fun n => restrictedValue (fun i => X i ω) N n b - (n : ℝ) * c)
            (Finset.mem_range.2 (by omega))
        have hSb_nonneg : ∀ N ω, 0 ≤ Sb N ω := by
          intro N ω
          have := hSb_ge N ω 0 (Nat.zero_le _)
          rw [hV0, min_eq_left hbpos.le] at this
          simpa using this
        have hSb_le_b : ∀ N ω, Sb N ω ≤ b := by
          intro N ω
          apply Finset.sup'_le
          intro n _
          have h1 : restrictedValue (fun i => X i ω) N n b ≤ b := min_le_right _ _
          have h2 : 0 ≤ (n:ℝ) * c := mul_nonneg (Nat.cast_nonneg n) hc
          linarith only [h1, h2]
        have hbest : bestLimit = (kn:ℝ) * (η - c) + max (b - kn * η - c) 0 := rfl
        have hSb_le_best : ∀ N ω, (∀ i, 0 ≤ X i ω ∧ X i ω ≤ η) → Sb N ω ≤ bestLimit := by
          intro N ω hω
          rw [hbest]
          apply Finset.sup'_le
          intro n _
          have hV := (hVup (fun i => X i ω) N n hω).2
          have hmx : 0 ≤ max (b - kn * η - c) 0 := le_max_right _ _
          have hmx2 : b - kn * η - c ≤ max (b - kn * η - c) 0 := le_max_left _ _
          show min (V (fun i => X i ω) N n) b - (n:ℝ) * c ≤ _
          by_cases hnk : n ≤ kn
          · have h1 : min (V (fun i => X i ω) N n) b ≤ V (fun i => X i ω) N n := min_le_left _ _
            have hnR : (n:ℝ) ≤ kn := by exact_mod_cast hnk
            have h2 := mul_le_mul_of_nonneg_right hnR (sub_nonneg.2 hηc.le)
            linarith only [h1, hV, h2, hmx]
          · have h1 : min (V (fun i => X i ω) N n) b ≤ b := min_le_right _ _
            have hnR : (kn:ℝ) + 1 ≤ n := by exact_mod_cast (show kn + 1 ≤ n by omega)
            have h2 := mul_le_mul_of_nonneg_right hnR hc
            linarith only [h1, h2, hmx2]
        have hbestpos : 0 < bestLimit := by
          rw [hbest]
          have := le_max_right (b - kn * η - c) 0
          have h2 := mul_pos hknpos (sub_pos.2 hηc)
          linarith only [this, h2]
        have hpart2 : Tendsto (fun N : ℕ => budgetBenchmark P X c N b) atTop (𝓝 bestLimit) := by
          have hfe : (fun N : ℕ => budgetBenchmark P X c N b) = fun N => ∫ ω, Sb N ω ∂P :=
            funext hbench_eq
          rw [hfe]
          have he : Tendsto (fun N : ℕ => (kn:ℝ) * ε * d N) atTop (𝓝 0) := by
            have := hdo.const_mul ((kn:ℝ) * ε); rwa [mul_zero] at this
          refine hlim Sb (fun _ => bestLimit) (fun N => (kn:ℝ) * ε * d N) bestLimit bestLimit Bset
            hbestpos.le hSbm hBm ?_ tendsto_const_nhds he hBad
          filter_upwards [hEV] with N hNev
          obtain ⟨hN1, hd0, -, -, -, hbt⟩ := hNev
          filter_upwards [hAll] with ω hω
          beta_reduce
          have hup := hSb_le_best N ω hω
          have he0 : 0 ≤ (kn:ℝ) * ε * d N := mul_nonneg (mul_nonneg hknpos.le hεpos.le) hd0.le
          by_cases hB : ω ∈ Bset N
          · rw [hindic N ω hB, mul_one, abs_le]
            have := hSb_nonneg N ω
            constructor <;> linarith only [hup, this, he0]
          · rw [hindic0 N ω hB, mul_zero, add_zero, abs_le]
            have hGood : kn + 1 ≤ ((Finset.range N).filter (fun i => t N < X i ω)).card := by
              simp only [hBset, Set.mem_setOf_eq, not_lt] at hB; exact hB
            have hVk := hVlow (fun i => X i ω) N (t N) 0 kn (Nat.zero_le _)
              (le_trans (Nat.le_succ kn) hGood)
            have hVk1 := hVlow (fun i => X i ω) N (t N) 0 (kn + 1) (Nat.zero_le _) hGood
            rw [hV0] at hVk hVk1
            have hs1 := hSb_ge N ω kn (by omega)
            have hs2 := hSb_ge N ω (kn + 1) hN1
            simp only [t, Nat.cast_zero, sub_zero] at hVk hVk1 hbt
            push_cast at hVk1 hs2
            have hm1 : min (V (fun i => X i ω) N (kn + 1)) b = b :=
              min_eq_right (by linarith only [hVk1, hbt])
            have hm2 : (kn:ℝ) * (η - ε * d N) ≤ min (V (fun i => X i ω) N kn) b :=
              le_min (by linarith only [hVk]) (by linarith only [hkb, he0])
            rw [hm1] at hs2
            rw [hbest]
            rw [hbest] at hup
            constructor
            · rcases le_total (b - kn * η - c) 0 with hr | hr
              · rw [max_eq_right hr]; linarith only [hs1, hm2, he0]
              · rw [max_eq_left hr]; linarith only [hs2, he0]
            · linarith only [hup, he0]
        -- part 3
        have hprice_nn : ∀ p : Menu, IsBSPMenu p → ∀ n, 0 ≤ price p n := by
          intro p hp n
          unfold price
          split_ifs
          · exact le_rfl
          · by_cases hpt : p n = ⊤
            · rw [hpt, WithTop.untopD_top]
            · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hpt
              rw [← hr, WithTop.untopD_coe]; exact hp n r hr.symm
        have hE_le : ∀ N (p : Menu), IsBSPMenu p →
            budgetExpProfit P X c N p b ≤ budgetBenchmark P X c N b := by
          intro N p hp
          rw [hbench_eq]
          unfold budgetExpProfit
          have hpt : ∀ ω, budgetProfit (fun i => X i ω) c N p b ≤ Sb N ω ∧
              -((N:ℝ) * c) ≤ budgetProfit (fun i => X i ω) c N p b := by
            intro ω
            obtain ⟨hcm, hcmax⟩ := hchoice_mem (fun i => X i ω) N p
            set m := budgetChoice (fun i => X i ω) N p b with hm
            rw [hprof_eq, ← hm]
            have h0aff : (0:ℕ) ∈ affordable N p b := Finset.mem_insert_self _ _
            have hs0 := hcmax 0 h0aff
            simp only [surplus, hV0] at hs0
            have hp0 : price p 0 = 0 := if_pos rfl
            rw [hp0] at hs0
            have hmb : m ≤ N ∧ price p m ≤ b := by
              simp only [affordable, offered, Finset.mem_insert, Finset.mem_filter,
                Finset.mem_Icc] at hcm
              rcases hcm with h0 | ⟨h0 | ⟨⟨_, hmN⟩, _⟩, hmb⟩
              · rw [h0, hp0]; exact ⟨Nat.zero_le _, hbpos.le⟩
              · rw [h0] at hmb ⊢; exact ⟨Nat.zero_le _, hmb⟩
              · exact ⟨hmN, hmb⟩
            have hmc := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast hmb.1) hc
            constructor
            · have h1 := hSb_ge N ω m hmb.1
              have hmin : price p m ≤ min (V (fun i => X i ω) N m) b :=
                le_min (by linarith only [hs0]) hmb.2
              linarith only [h1, hmin]
            · linarith only [hprice_nn p hp m, hmc]
          have hint1 : Integrable (fun ω => budgetProfit (fun i => X i ω) c N p b) P := by
            refine Integrable.mono' (integrable_const (b + (N:ℝ) * c)) (hprofm N p).aestronglyMeasurable
              (Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_le]
            have h1 := (hpt ω).1
            have h2 := (hpt ω).2
            have h3 := hSb_le_b N ω
            have h4 : 0 ≤ (N:ℝ) * c := mul_nonneg (Nat.cast_nonneg N) hc
            constructor <;> linarith only [h1, h2, h3, h4, hbpos]
          have hint2 : Integrable (Sb N) P := by
            refine Integrable.mono' (integrable_const b) (hSbm N).aestronglyMeasurable
              (Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_le]
            have h1 := hSb_nonneg N ω
            have h2 := hSb_le_b N ω
            constructor <;> linarith only [h1, h2, hbpos]
          exact integral_mono hint1 hint2 fun ω => (hpt ω).1
        haveI hne_menu : Nonempty {p : Menu // IsBSPMenu p} :=
          ⟨⟨fun _ => ⊤, fun n r hr => absurd hr.symm WithTop.coe_ne_top⟩⟩
        have hopt_le : ∀ N, budgetOptProfit P X c N b ≤ budgetBenchmark P X c N b := fun N =>
          ciSup_le fun p => hE_le N p.1 p.2
        have hbdd : ∀ N, BddAbove (Set.range fun p : {p : Menu // IsBSPMenu p} =>
            budgetExpProfit P X c N p.1 b) :=
          fun N => ⟨budgetBenchmark P X c N b, by rintro _ ⟨p, rfl⟩; exact hE_le N p.1 p.2⟩
        have hSS : ∀ N m (π : ℝ), 1 ≤ m → m ≤ N → π ≤ b → ∀ x : ℕ → ℝ,
            (budgetProfit x c N (singleSizeMenu m π) b = 0 ∨
              budgetProfit x c N (singleSizeMenu m π) b = π - m * c) ∧
            (π < V x N m → budgetProfit x c N (singleSizeMenu m π) b = π - m * c) := by
          intro N m π hm1 hmN hπb x
          have hm0 : m ≠ 0 := by omega
          have hpm : price (singleSizeMenu m π) m = π := by
            show (if m = 0 then (0:ℝ) else WithTop.untopD 0 (if m = m then (π : WithTop ℝ) else ⊤)) = π
            rw [if_neg hm0, if_pos rfl, WithTop.untopD_coe]
          have hsub : ∀ n ∈ affordable N (singleSizeMenu m π) b, n = 0 ∨ n = m := by
            intro n hn
            simp only [affordable, offered, Finset.mem_insert, Finset.mem_filter,
              Finset.mem_Icc] at hn
            rcases hn with h0 | ⟨h0 | ⟨_, hntop⟩, _⟩
            · exact Or.inl h0
            · exact Or.inl h0
            · right; by_contra hnm; apply hntop
              show (if n = m then (π : WithTop ℝ) else ⊤) = ⊤
              rw [if_neg hnm]
          have hmaff : m ∈ affordable N (singleSizeMenu m π) b := by
            simp only [affordable, offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
            right
            refine ⟨Or.inr ⟨⟨hm1, hmN⟩, ?_⟩, ?_⟩
            · show (if m = m then (π : WithTop ℝ) else ⊤) ≠ ⊤
              rw [if_pos rfl]; exact WithTop.coe_ne_top
            · rw [hpm]; exact hπb
          obtain ⟨hcm, hcmax⟩ := hchoice_mem x N (singleSizeMenu m π)
          unfold budgetProfit
          set ch := budgetChoice x N (singleSizeMenu m π) b with hch
          constructor
          · rcases hsub ch hcm with h0 | h0
            · left; exact if_pos h0
            · right; rw [if_neg (by rw [h0]; exact hm0), h0, hpm]
          · intro hV
            have hchm : ch = m := by
              rcases hsub ch hcm with h0 | h0
              · exfalso
                have h1 := hcmax m hmaff
                rw [h0] at h1
                simp only [surplus, hV0, hpm] at h1
                have : price (singleSizeMenu m π) 0 = 0 := if_pos rfl
                rw [this] at h1
                linarith only [h1, hV]
              · exact h0
            rw [if_neg (by rw [hchm]; exact hm0), hchm, hpm]
        have hBSP : ∀ m (π : ℝ), 0 ≤ π → IsBSPMenu (singleSizeMenu m π) := by
          intro m π hπ n r hr
          unfold singleSizeMenu at hr
          split_ifs at hr
          · have := WithTop.coe_injective hr
            rw [← this]; exact hπ
          · exact absurd hr.symm WithTop.coe_ne_top
        have hK0 : 0 ≤ b + ((kn:ℝ) + 1) * c := by
          have := mul_nonneg (show (0:ℝ) ≤ (kn:ℝ) + 1 by linarith only [hknpos]) hc
          linarith only [this, hbpos]
        have hE1 : Tendsto (fun N => budgetExpProfit P X c N
            (singleSizeMenu kn ((kn:ℝ) * (η - 2 * ε * d N))) b) atTop (𝓝 ((kn:ℝ) * (η - c))) := by
          have ha : Tendsto (fun N => (kn:ℝ) * (η - 2 * ε * d N) - kn * c) atTop
              (𝓝 ((kn:ℝ) * (η - c))) := by
            have := (((hdo.const_mul (2 * ε)).const_sub η).const_mul (kn:ℝ)).sub_const ((kn:ℝ) * c)
            rw [mul_zero, sub_zero] at this
            convert this using 2
            ring
          refine hlim (fun N ω => budgetProfit (fun i => X i ω) c N
              (singleSizeMenu kn ((kn:ℝ) * (η - 2 * ε * d N))) b)
            (fun N => (kn:ℝ) * (η - 2 * ε * d N) - kn * c) (fun _ => 0) (b + ((kn:ℝ) + 1) * c) _
            Bset hK0 (fun N => hprofm N _) hBm ?_ ha tendsto_const_nhds hBad
          filter_upwards [hEV, hEV2] with N hNev hN2
          obtain ⟨hN1, hd0, -, -, -, -⟩ := hNev
          refine Eventually.of_forall fun ω => ?_
          beta_reduce
          have he0 : 0 < (kn:ℝ) * ε * d N := mul_pos (mul_pos hknpos hεpos) hd0
          have hπb : (kn:ℝ) * (η - 2 * ε * d N) ≤ b := by linarith only [hkb, he0]
          have hπ0 : 0 ≤ (kn:ℝ) * (η - 2 * ε * d N) :=
            mul_nonneg hknpos.le (by linarith only [hN2])
          obtain ⟨hor, hgood⟩ := hSS N kn _ hk1 (by omega) hπb (fun i => X i ω)
          have hkc := mul_le_mul_of_nonneg_right (show (kn:ℝ) ≤ kn + 1 by linarith only []) hc
          have hkc0 := mul_nonneg hknpos.le hc
          by_cases hB : ω ∈ Bset N
          · rw [hindic N ω hB, mul_one, zero_add]
            rcases hor with h0 | h0 <;> rw [h0]
            · rw [abs_le]; constructor <;> linarith only [hπ0, hπb, hkc, hkc0]
            · rw [sub_self, abs_zero]; exact hK0
          · rw [hindic0 N ω hB, mul_zero, zero_add]
            have hGood : kn + 1 ≤ ((Finset.range N).filter (fun i => t N < X i ω)).card := by
              simp only [hBset, Set.mem_setOf_eq, not_lt] at hB; exact hB
            have hVk := hVlow (fun i => X i ω) N (t N) 0 kn (Nat.zero_le _)
              (le_trans (Nat.le_succ kn) hGood)
            rw [hV0] at hVk
            simp only [t, Nat.cast_zero, sub_zero] at hVk
            rw [hgood (by linarith only [hVk, he0]), sub_self, abs_zero]
        have hE2 : Tendsto (fun N => budgetExpProfit P X c N (singleSizeMenu (kn + 1) b) b) atTop
            (𝓝 (b - ((kn + 1 : ℕ) : ℝ) * c)) := by
          refine hlim (fun N ω => budgetProfit (fun i => X i ω) c N (singleSizeMenu (kn + 1) b) b)
            (fun _ => b - ((kn + 1 : ℕ) : ℝ) * c) (fun _ => 0) (b + ((kn:ℝ) + 1) * c) _
            Bset hK0 (fun N => hprofm N _) hBm ?_ tendsto_const_nhds tendsto_const_nhds hBad
          filter_upwards [hEV] with N hNev
          obtain ⟨hN1, hd0, -, -, -, hbt⟩ := hNev
          refine Eventually.of_forall fun ω => ?_
          beta_reduce
          obtain ⟨hor, hgood⟩ := hSS N (kn + 1) b (by omega) hN1 le_rfl (fun i => X i ω)
          have hkc0 := mul_nonneg (show (0:ℝ) ≤ (kn:ℝ) + 1 by linarith only [hknpos]) hc
          by_cases hB : ω ∈ Bset N
          · rw [hindic N ω hB, mul_one, zero_add]
            rcases hor with h0 | h0 <;> rw [h0]
            · rw [abs_le]; push_cast; constructor <;> linarith only [hkc0, hbpos]
            · rw [sub_self, abs_zero]; exact hK0
          · rw [hindic0 N ω hB, mul_zero, zero_add]
            have hGood : kn + 1 ≤ ((Finset.range N).filter (fun i => t N < X i ω)).card := by
              simp only [hBset, Set.mem_setOf_eq, not_lt] at hB; exact hB
            have hVk1 := hVlow (fun i => X i ω) N (t N) 0 (kn + 1) (Nat.zero_le _) hGood
            rw [hV0] at hVk1
            simp only [t, Nat.cast_zero, sub_zero] at hVk1 hbt
            push_cast at hVk1
            rw [hgood (by linarith only [hVk1, hbt]), sub_self, abs_zero]
        have hopt_ge : ∀ᶠ N : ℕ in atTop,
            max (budgetExpProfit P X c N (singleSizeMenu kn ((kn:ℝ) * (η - 2 * ε * d N))) b)
              (budgetExpProfit P X c N (singleSizeMenu (kn + 1) b) b) ≤ budgetOptProfit P X c N b := by
          filter_upwards [hEV, hEV2] with N hNev hN2
          obtain ⟨hN1, hd0, -, -, -, -⟩ := hNev
          have hπ0 : 0 ≤ (kn:ℝ) * (η - 2 * ε * d N) :=
            mul_nonneg hknpos.le (by linarith only [hN2])
          unfold budgetOptProfit
          exact max_le (le_ciSup (hbdd N) ⟨_, hBSP kn _ hπ0⟩)
            (le_ciSup (hbdd N) ⟨_, hBSP (kn + 1) b hbpos.le⟩)
        have hpart3 : Tendsto (fun N => budgetOptProfit P X c N b) atTop (𝓝 bestLimit) := by
          have hmax := hE1.max hE2
          have heq : max ((kn:ℝ) * (η - c)) (b - ((kn + 1 : ℕ) : ℝ) * c) = bestLimit := by
            rw [hbest]; push_cast
            rcases le_total (b - kn * η - c) 0 with hr | hr
            · rw [max_eq_right hr, max_eq_left (by linarith only [hr])]; ring
            · rw [max_eq_left hr, max_eq_right (by linarith only [hr])]; ring
          rw [heq] at hmax
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmax hpart2 hopt_ge
            (Eventually.of_forall hopt_le)
        have hpart4 := hpart1.div hpart2 hbestpos.ne'
        have hpart5 := hpart1.div hpart3 hbestpos.ne'
        refine ⟨hpart1, hpart2, hpart3, hpart4, hpart5, ?_⟩
        have hmenu : menuLimit = (kn:ℝ) * (η - c) := rfl
        have hr : r = b - kn * η := rfl
        constructor
        · intro h1
          have h2 := tendsto_nhds_unique hpart4 h1
          rw [div_eq_one_iff_eq hbestpos.ne', hmenu, hbest] at h2
          have h3 : max (b - kn * η - c) 0 = 0 := by linarith only [h2]
          rw [hr]
          have := le_max_left (b - kn * η - c) 0
          linarith only [this, h3]
        · intro hrc
          have h3 : menuLimit / bestLimit = 1 := by
            rw [hr] at hrc
            rw [div_eq_one_iff_eq hbestpos.ne', hmenu, hbest,
              max_eq_right (by linarith only [hrc])]
            ring
          rw [← h3]; exact hpart4
