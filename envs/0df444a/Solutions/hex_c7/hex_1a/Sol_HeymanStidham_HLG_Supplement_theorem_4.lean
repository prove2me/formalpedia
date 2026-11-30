-- Prove2me | solution 1 for HeymanStidham.HLG.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:06.25812+00:00
-- url     : https://prove2.me/submissions/1bc8945e-c096-4965-9c94-60ada0c50af8

import Mathlib
import Definitions.hex_c5.hex_94.Def_HeymanStidham_HLG_Setting
import Definitions.hex_e6.hex_bb.Def_HeymanStidham_HLG_Supplement_Stationary
import Definitions.hex_35.hex_8e.Def_HeymanStidham_HLG_Supplement_Lift
import Definitions.hex_ac.hex_ed.Def_HeymanStidham_HLG_Supplement_Ensemble

open HeymanStidham
open HeymanStidham.HLG
open HeymanStidham.HLG.Supplement

open MeasureTheory

/-- THEOREM 4, p. 988: the stationary/ergodic companion, in both the
nonnegative and signed inherited domains. The arrival rate is constant;
the customer limit need not be constant. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (t : Ω → ℕ → ℝ) (f : Ω → ℕ → ℝ → ℝ) (s : Ω → ℕ → ℝ)
    (hpath : ∀ᵐ ω ∂P, InheritedPath (t ω) (f ω) (s ω))
    (hvi : IsStationaryErgodic
      (fun n ω => interarrival (t ω) n) P)
    (hvii : StationaryIntegrable (fun n ω => custTotal (f ω) n) P) :
    ∃ (lam : ℝ) (G H : Ω → ℝ), 0 < lam ∧
      Integrable G P ∧ Integrable H P ∧
      (∀ᵐ ω ∂P, IsArrivalRate (t ω) lam ∧
        IsCustomerAverage (custTotal (f ω)) (G ω) ∧
        IsTimeAverage (rate (f ω)) (H ω) ∧ H ω = lam * G ω) ∧
      ensembleAverage P H = lam * ensembleAverage P G := by
        open Filter Topology in (
          have hA : ∀ (t : ℕ → ℝ), Monotone t → ∀ l : ℝ, 0 < l → IsArrivalRate t l →
              ∀ T n, n < arrivalCount t T ↔ t n ≤ T := by
            intro t ht l hl0 hl T n
            have hfin : ∀ T, {n | t n ≤ T}.Finite := by
              intro T
              obtain ⟨T', h1, h2⟩ := ((hl.eventually (lt_mem_nhds (half_lt_self hl0))).and
                (eventually_ge_atTop (max T 1))).exists
              have hT'pos : 0 < T' := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) h2)
              have hne : arrivalCount t T' ≠ 0 := by
                intro h0
                rw [h0] at h1
                simp at h1
                linarith
              have : {n | t n ≤ T'}.Finite := by
                by_contra hinf
                exact hne (Set.Infinite.ncard hinf)
              exact this.subset (fun n hn => le_trans (Set.mem_setOf.mp hn) (le_trans (le_max_left _ _) h2))
            classical
            set S := (hfin T).toFinset with hS
            have hcard : arrivalCount t T = S.card := Set.ncard_eq_toFinset_card _ (hfin T)
            have hmem : ∀ m, m ∈ S ↔ t m ≤ T := by intro m; simp [hS]
            have hsub : S ⊆ Finset.range S.card := by
              intro m hm
              have : Finset.range (m+1) ⊆ S := by
                intro k hk
                rw [hmem]
                exact le_trans (ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ((hmem m).1 hm)
              have := Finset.card_le_card this
              simp at this
              exact Finset.mem_range.mpr (by omega)
            have heq : S = Finset.range S.card := Finset.eq_of_subset_of_card_le hsub (by simp)
            rw [hcard, ← hmem, heq, Finset.mem_range, ← heq]
          have htele : ∀ (t : ℕ → ℝ) n, ∑ i ∈ Finset.range (n+1), interarrival t i = t n := by
            intro t
            intro n
            induction n with
            | zero => simp [interarrival]
            | succ k ih => rw [Finset.sum_range_succ, ih]; simp [interarrival]
          have hinvl : ∀ (t : ℕ → ℝ) (l : ℝ), Monotone t → 0 < l → IsArrivalRate t l →
              Tendsto (fun n : ℕ => t n / ((n:ℝ) + 1)) atTop (𝓝 (1 / l)) := by
            intro t l ht hl0 hl
            have hN := hA t ht l hl0 hl
            have htop : Tendsto t atTop atTop := by
              rw [tendsto_atTop]
              intro T
              filter_upwards [eventually_ge_atTop (arrivalCount t T)] with n hn
              by_contra h
              push_neg at h
              have := (hN T n).2 h.le
              omega
            have ha : Tendsto (fun n => (arrivalCount t (t n) : ℝ) / t n) atTop (𝓝 l) := hl.comp htop
            have htop1 : Tendsto (fun n => t n - 1) atTop atTop := by
              simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) htop
            have hb : Tendsto (fun n => (arrivalCount t (t n - 1) : ℝ) / (t n - 1) * (1 - (t n)⁻¹))
                atTop (𝓝 (l * (1 - 0))) :=
              (hl.comp htop1).mul (tendsto_const_nhds.sub htop.inv_tendsto_atTop)
            rw [sub_zero, mul_one] at hb
            have hsq : Tendsto (fun n : ℕ => ((n:ℝ) + 1) / t n) atTop (𝓝 l) := by
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ha ?_ ?_
              · filter_upwards [htop.eventually_gt_atTop 1] with n hn
                have h1 : arrivalCount t (t n - 1) ≤ n := by
                  by_contra h
                  push_neg at h
                  have := (hN _ n).1 h
                  linarith
                have h1' : (arrivalCount t (t n - 1) : ℝ) ≤ n := by exact_mod_cast h1
                have : (arrivalCount t (t n - 1) : ℝ) / (t n - 1) * (1 - (t n)⁻¹)
                    = (arrivalCount t (t n - 1) : ℝ) / t n := by
                  field_simp
                rw [this]
                apply div_le_div_of_nonneg_right _ (by linarith)
                linarith
              · filter_upwards [htop.eventually_gt_atTop 1] with n hn
                have h1 : n + 1 ≤ arrivalCount t (t n) := (hN _ n).2 le_rfl
                have h1' : (n:ℝ) + 1 ≤ arrivalCount t (t n) := by exact_mod_cast h1
                exact div_le_div_of_nonneg_right h1' (by linarith)
            have := hsq.inv₀ hl0.ne'
            simpa [inv_div, one_div] using this
          have hpt : ∀ (f : ℕ → ℝ → ℝ) n τ, f n τ = posPartFn f n τ - negPartFn f n τ := by
            intro f n τ
            simp only [posPartFn, negPartFn]
            rw [max_comm, max_comm 0]
            exact (max_zero_sub_max_neg_zero_eq_self _).symm
          have hsplitC : ∀ f : ℕ → ℝ → ℝ, (∀ n, IntegrableOn (f n) (Set.Ici 0)) →
              (∀ n, IntegrableOn (posPartFn f n) (Set.Ici 0)) ∧
              (∀ n, IntegrableOn (negPartFn f n) (Set.Ici 0)) ∧
              ∀ n, custTotal f n = custTotal (posPartFn f) n - custTotal (negPartFn f) n := by
            intro f hfi
            have h1 : ∀ n, IntegrableOn (posPartFn f n) (Set.Ici 0) := fun n =>
              (Integrable.pos_part (hfi n)).congr (ae_of_all _ fun τ => max_comm _ _)
            have h2 : ∀ n, IntegrableOn (negPartFn f n) (Set.Ici 0) := fun n =>
              (Integrable.pos_part (hfi n).neg).congr (ae_of_all _ fun τ => max_comm _ _)
            refine ⟨h1, h2, fun n => ?_⟩
            unfold custTotal
            rw [← integral_sub (h1 n) (h2 n)]
            congr 1
            ext τ
            exact hpt f n τ
          have hcust : ∀ (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ), InheritedPath t f s →
              ∃ G, IsCustomerAverage (custTotal f) G := by
            intro t f s hP
            obtain ⟨_, _, _, _, hfi, _, hcase⟩ := hP
            rcases hcase with ⟨_, G, hG⟩ | ⟨Gp, Gm, hGp, hGm⟩
            · exact ⟨G, hG⟩
            · obtain ⟨_, _, hcs⟩ := hsplitC f hfi
              refine ⟨Gp - Gm, (hGp.sub hGm).congr' (Eventually.of_forall fun N => ?_)⟩
              simp only [hcs, Finset.sum_sub_distrib, sub_div]
          have hpathT : ∀ (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ), InheritedPath t f s →
              ∀ l, 0 < l → IsArrivalRate t l → ∀ G, IsCustomerAverage (custTotal f) G →
              IsTimeAverage (rate f) (l * G) := by
            intro t f s hP l hl0 hl G hG
            obtain ⟨ht, ht0, ⟨hs0, hI⟩, hII, hfi, _, hcase⟩ := hP
            have hN := hA t ht l hl0 hl
            have hrep : ∀ (f : ℕ → ℝ → ℝ), (∀ n τ, 0 ≤ τ → τ ∉ Set.Icc (t n) (t n + s n) → f n τ = 0) →
                (∀ n, IntegrableOn (f n) (Set.Ici 0)) →
                ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (rate f) volume 0 T ∧
                ∫ τ in (0:ℝ)..T, rate f τ = ∑ n ∈ Finset.range (arrivalCount t T), ∫ τ in (0:ℝ)..T, f n τ := by
              intro f hI hfi
              intro T hT
              have heq : Set.EqOn (rate f) (fun τ => ∑ n ∈ Finset.range (arrivalCount t T), f n τ) (Set.Icc 0 T) := by
                intro τ hτ
                unfold rate
                apply tsum_eq_sum
                intro n hn
                apply hI n τ hτ.1
                intro h
                apply hn
                rw [Finset.mem_range, hN]
                exact le_trans h.1 hτ.2
              have hfii : ∀ n, IntervalIntegrable (f n) volume 0 T := fun n =>
                (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
                  ((hfi n).mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
              have hsumi : IntervalIntegrable (fun τ => ∑ n ∈ Finset.range (arrivalCount t T), f n τ) volume 0 T :=
                by
                have h := IntervalIntegrable.sum (Finset.range (arrivalCount t T)) (fun n _ => hfii n)
                have e : (∑ i ∈ Finset.range (arrivalCount t T), f i) =
                    fun τ => ∑ n ∈ Finset.range (arrivalCount t T), f n τ := by
                  ext τ; simp [Finset.sum_apply]
                rw [e] at h
                exact h
              refine ⟨?_, ?_⟩
              · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hsumi ⊢
                exact hsumi.congr_fun (fun τ hτ => (heq ⟨hτ.1.le, hτ.2⟩).symm) measurableSet_Ioc
              · rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hT]; exact heq)]
                exact intervalIntegral.integral_finsetSum (fun n _ => hfii n)
            have heqT : ∀ (f : ℕ → ℝ → ℝ), (∀ n τ, 0 ≤ τ → τ ∉ Set.Icc (t n) (t n + s n) → f n τ = 0) →
                ∀ n (T : ℝ), 0 ≤ T → t n + s n ≤ T → ∫ τ in (0:ℝ)..T, f n τ = custTotal f n := by
              intro f hI n T hT hn
              rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc, custTotal]
              symm
              apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Set.Icc_subset_Ici_self
              intro x hx
              have hx0 : 0 ≤ x := hx.1
              have hxT : T < x := by
                by_contra h; push_neg at h; exact hx.2 ⟨hx0, h⟩
              exact hI n x hx0 (fun h => by linarith [h.2])
            have hle : ∀ (f : ℕ → ℝ → ℝ), (∀ n τ, 0 ≤ τ → 0 ≤ f n τ) → (∀ n, IntegrableOn (f n) (Set.Ici 0)) →
                ∀ n (T : ℝ), 0 ≤ T → ∫ τ in (0:ℝ)..T, f n τ ≤ custTotal f n ∧ 0 ≤ ∫ τ in (0:ℝ)..T, f n τ := by
              intro f hpos hfi n T hT
              rw [intervalIntegral.integral_of_le hT, custTotal]
              constructor
              · apply setIntegral_mono_set (hfi n)
                · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using hpos n x hx
                · exact (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self).eventuallyLE
              · apply setIntegral_nonneg measurableSet_Ioc
                intro x hx; exact hpos n x hx.1.le
            have hcore : ∀ (f : ℕ → ℝ → ℝ), (∀ n τ, 0 ≤ τ → τ ∉ Set.Icc (t n) (t n + s n) → f n τ = 0) →
                (∀ n, IntegrableOn (f n) (Set.Ici 0)) → (∀ n τ, 0 ≤ τ → 0 ≤ f n τ) →
                ∀ G, IsCustomerAverage (custTotal f) G →
                Tendsto (fun T => (∑ n ∈ Finset.range (arrivalCount t T), ∫ τ in (0:ℝ)..T, f n τ) / T)
                  atTop (𝓝 (l * G)) := by
              intro f hI hfi hpos G hG
              have heqT := heqT f hI
              have hle := hle f hpos hfi
              set N := arrivalCount t with hNdef
              set U : ℝ → ℝ := fun T => ∑ n ∈ Finset.range (N T), custTotal f n with hU
              set I : ℝ → ℝ := fun T => ∑ n ∈ Finset.range (N T), ∫ τ in (0:ℝ)..T, f n τ with hIdef
              have hNtop : Tendsto N atTop atTop := by
                rw [tendsto_atTop]
                intro m
                filter_upwards [eventually_ge_atTop (t m)] with T hT using ((hN T m).2 hT).le
              have hUlim : Tendsto (fun T => U T / T) atTop (𝓝 (l * G)) := by
                have h1 := hl.mul (hG.comp hNtop)
                refine h1.congr' (Eventually.of_forall fun T => ?_)
                simp only [Function.comp, hU]
                by_cases h : (N T : ℝ) = 0
                · have : N T = 0 := by exact_mod_cast h
                  simp [this]
                · field_simp
                  rw [hNdef]; ring
              have hG0 : 0 ≤ G := by
                apply ge_of_tendsto' hG
                intro n
                apply div_nonneg _ (Nat.cast_nonneg _)
                apply Finset.sum_nonneg
                intro i _
                exact le_trans (hle i 0 le_rfl).2 (hle i 0 le_rfl).1
              have hIU : ∀ T, 0 ≤ T → I T ≤ U T := fun T hT =>
                Finset.sum_le_sum (fun n _ => (hle n T hT).1)
              have hI0 : ∀ T, 0 ≤ T → 0 ≤ I T := fun T hT =>
                Finset.sum_nonneg (fun n _ => (hle n T hT).2)
              rw [tendsto_order]
              refine ⟨fun a ha => ?_, fun b hb => ?_⟩
              · by_cases ha0 : a < 0
                · filter_upwards [eventually_gt_atTop 0] with T hT
                  exact lt_of_lt_of_le ha0 (div_nonneg (hI0 T hT.le) hT.le)
                push_neg at ha0
                have hlG : 0 < l * G := lt_of_le_of_lt ha0 ha
                set ρ := (l * G + a) / (2 * (l * G)) with hρ
                have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
                have hρ0 : 0 < ρ := by rw [hρ]; apply div_pos <;> linarith
                have hρa : a < ρ * (l * G) := by
                  rw [hρ, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; nlinarith
                have hρtop : Tendsto (fun T : ℝ => ρ * T) atTop atTop := tendsto_id.const_mul_atTop hρ0
                have hUρ : Tendsto (fun T => U (ρ * T) / T) atTop (𝓝 (ρ * (l * G))) := by
                  refine ((hUlim.comp hρtop).const_mul ρ).congr' ?_
                  filter_upwards [eventually_gt_atTop 0] with T hT
                  simp only [Function.comp]
                  field_simp
                -- bound on s
                set δ := (1 - ρ) / (2 * (l + 1)) with hδ
                have hδ0 : 0 < δ := by rw [hδ]; apply div_pos <;> linarith
                obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hII.eventually (gt_mem_nhds hδ0))
                set C := ∑ n ∈ Finset.range n0, s n with hC
                have hC0 : 0 ≤ C := Finset.sum_nonneg (fun n _ => hs0 n)
                have hsb : ∀ n, s n ≤ C + δ * ((n:ℝ) + 1) := by
                  intro n
                  by_cases hn : n < n0
                  · have : s n ≤ C := Finset.single_le_sum (fun i _ => hs0 i) (Finset.mem_range.2 hn)
                    have : 0 ≤ δ * ((n:ℝ) + 1) := by positivity
                    linarith
                  · push_neg at hn
                    have := hn0 n hn
                    rw [div_lt_iff₀ (by positivity)] at this
                    linarith
                have hNρ : ∀ᶠ T in atTop, (N (ρ * T) : ℝ) / (ρ * T) < l + 1 :=
                  (hl.comp hρtop).eventually (gt_mem_nhds (by linarith))
                have hlow : ∀ᶠ T in atTop, U (ρ * T) ≤ I T := by
                  filter_upwards [hNρ, eventually_gt_atTop 0, eventually_ge_atTop (2 * C / (1 - ρ))]
                    with T h1 hT0 hT1
                  have hρT : 0 < ρ * T := by positivity
                  rw [div_lt_iff₀ hρT] at h1
                  have hfin : ∀ n, n < N (ρ * T) → t n + s n ≤ T := by
                    intro n hn
                    have htn := (hN _ n).1 hn
                    have hn' : (n:ℝ) + 1 ≤ N (ρ * T) := by exact_mod_cast hn
                    have := hsb n
                    have h2 : 2 * C ≤ (1 - ρ) * T := by
                      rw [div_le_iff₀ (by linarith)] at hT1; linarith
                    have h3 : δ * ((n:ℝ) + 1) ≤ δ * ((l + 1) * (ρ * T)) :=
                      mul_le_mul_of_nonneg_left (by linarith) hδ0.le
                    have h4 : δ * ((l + 1) * (ρ * T)) = (1 - ρ) * ρ * T / 2 := by
                      rw [hδ]; field_simp
                    have h5 : (1 - ρ) * ρ * T ≤ (1 - ρ) * T := by
                      have : 0 ≤ (1 - ρ) * T := by apply mul_nonneg <;> linarith
                      nlinarith
                    nlinarith
                  have hNle : N (ρ * T) ≤ N T := by
                    by_contra h
                    push_neg at h
                    have := (hN _ _).1 h
                    have h' : t (N T) ≤ T := le_trans this (by nlinarith)
                    have := (hN T (N T)).2 h'
                    omega
                  calc U (ρ * T) = ∑ n ∈ Finset.range (N (ρ * T)), ∫ τ in (0:ℝ)..T, f n τ := by
                        apply Finset.sum_congr rfl
                        intro n hn
                        exact (heqT n T hT0.le (hfin n (Finset.mem_range.1 hn))).symm
                    _ ≤ I T := by
                        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNle)
                        intro n _ _; exact (hle n T hT0.le).2
                filter_upwards [hUρ.eventually (lt_mem_nhds hρa), hlow, eventually_gt_atTop 0] with T h1 h2 hT
                exact lt_of_lt_of_le h1 (div_le_div_of_nonneg_right h2 hT.le)
              · filter_upwards [hUlim.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with T h1 hT
                exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hIU T hT.le) hT.le) h1
            rcases hcase with ⟨hpos, _⟩ | ⟨Gp, Gm, hGp, hGm⟩
            · refine ⟨fun T hT => (hrep f hI hfi T hT).1, (hcore f hI hfi hpos G hG).congr' ?_⟩
              filter_upwards [eventually_ge_atTop 0] with T hT
              rw [(hrep f hI hfi T hT).2]
            · obtain ⟨hpi, hmi, hcs⟩ := hsplitC f hfi
              have hpI : ∀ n τ, 0 ≤ τ → τ ∉ Set.Icc (t n) (t n + s n) → posPartFn f n τ = 0 := by
                intro n τ h1 h2; simp [posPartFn, hI n τ h1 h2]
              have hmI : ∀ n τ, 0 ≤ τ → τ ∉ Set.Icc (t n) (t n + s n) → negPartFn f n τ = 0 := by
                intro n τ h1 h2; simp [negPartFn, hI n τ h1 h2]
              have hpp : ∀ n τ, 0 ≤ τ → 0 ≤ posPartFn f n τ := fun n τ _ => le_max_left _ _
              have hmp : ∀ n τ, 0 ≤ τ → 0 ≤ negPartFn f n τ := fun n τ _ => le_max_left _ _
              have hGG : G = Gp - Gm := by
                have : IsCustomerAverage (custTotal f) (Gp - Gm) :=
                  (hGp.sub hGm).congr' (Eventually.of_forall fun N => by
                    simp only [hcs, Finset.sum_sub_distrib, sub_div])
                exact tendsto_nhds_unique hG this
              have hii : ∀ (g : ℕ → ℝ → ℝ), (∀ n, IntegrableOn (g n) (Set.Ici 0)) →
                  ∀ n (T : ℝ), 0 ≤ T → IntervalIntegrable (g n) volume 0 T := fun g hg n T hT =>
                (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
                  ((hg n).mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
              have hsplitT : ∀ (T : ℝ), 0 ≤ T → ∀ n, ∫ τ in (0:ℝ)..T, f n τ =
                  (∫ τ in (0:ℝ)..T, posPartFn f n τ) - ∫ τ in (0:ℝ)..T, negPartFn f n τ := by
                intro T hT n
                rw [← intervalIntegral.integral_sub (hii _ hpi n T hT) (hii _ hmi n T hT)]
                congr 1
                ext τ
                exact hpt f n τ
              refine ⟨fun T hT => (hrep f hI hfi T hT).1, ?_⟩
              rw [hGG, mul_sub]
              refine ((hcore _ hpI hpi hpp Gp hGp).sub (hcore _ hmI hmi hmp Gm hGm)).congr' ?_
              filter_upwards [eventually_ge_atTop 0] with T hT
              rw [(hrep f hI hfi T hT).2, Finset.sum_congr rfl (fun n _ => hsplitT T hT n),
                Finset.sum_sub_distrib, sub_div]
          have hErg : (∀ᵐ ω ∂P, ∃ c, Tendsto (fun n : ℕ => t ω n / ((n:ℝ) + 1)) atTop (𝓝 c)) →
              ∃ c : ℝ, ∀ᵐ ω ∂P, ∀ c', Tendsto (fun n : ℕ => t ω n / ((n:ℝ) + 1)) atTop (𝓝 c') → c' = c := by
            intro hconv
            set X : Ω → ℕ → ℝ := fun ω n => interarrival (t ω) n with hX
            have hXm : Measurable X := measurable_pi_lambda _ hvi.1
            set μ := P.map X with hμ
            set u : ℕ → (ℕ → ℝ) → ℝ := fun n x => (∑ i ∈ Finset.range (n+1), x i) / ((n:ℝ) + 1) with hu
            have hum : ∀ n, Measurable (u n) := by
              intro n
              simp only [hu]
              apply Measurable.div_const
              apply Finset.measurable_sum
              intro i _
              exact measurable_pi_apply i
            have huX : ∀ ω n, u n (X ω) = t ω n / ((n:ℝ) + 1) := by
              intro ω n; simp only [hu, hX]; rw [htele]
            set E := {x | ∃ c, Tendsto (fun n => u n x) atTop (𝓝 c)} with hE
            have hEm : MeasurableSet E := measurableSet_exists_tendsto hum
            have hEae : ∀ᵐ x ∂μ, x ∈ E := by
              rw [hμ]
              refine (ae_map_iff hXm.aemeasurable (p := fun x => x ∈ E) hEm).2 ?_
              filter_upwards [hconv] with ω ⟨c, hc⟩
              exact ⟨c, by simpa [huX] using hc⟩
            set φ : (ℕ → ℝ) → ℝ := fun x => limUnder atTop (fun n => u n x) with hφ
            have hφlim : ∀ x ∈ E, Tendsto (fun n => u n x) atTop (𝓝 (φ x)) := fun x hx =>
              tendsto_nhds_limUnder hx
            have hφm : AEStronglyMeasurable φ μ :=
              aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hum n).aestronglyMeasurable)
                (hEae.mono hφlim)
            have hinv : φ ∘ seqShift =ᵐ[μ] φ := by
              filter_upwards [hEae] with x hx
              have h1 := hφlim x hx
              have h2 : Tendsto (fun n => u n (seqShift x)) atTop (𝓝 (φ x)) := by
                have ha : Tendsto (fun n : ℕ => u (n+1) x * (1 + 1 / ((n:ℝ) + 1)) - x 0 * (1 / ((n:ℝ) + 1)))
                    atTop (𝓝 (φ x * (1 + 0) - x 0 * 0)) :=
                  ((h1.comp (tendsto_add_atTop_nat 1)).mul
                    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)).sub
                    (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
                rw [add_zero, mul_one, mul_zero, sub_zero] at ha
                refine ha.congr' (Eventually.of_forall fun n => ?_)
                simp only [hu, seqShift]
                rw [Finset.sum_range_succ' (fun i => x i) (n+1)]
                push_cast
                field_simp
                ring
              exact h2.limUnder_eq
            obtain ⟨c, hc⟩ := hvi.2.ae_eq_const_of_ae_eq_comp_ae hφm hinv
            refine ⟨c, ?_⟩
            have hc' : ∀ᵐ ω ∂P, φ (X ω) = c := ae_of_ae_map hXm.aemeasurable hc
            filter_upwards [hc', hconv] with ω h1 ⟨c0, h2⟩ c' h3
            have hXE : X ω ∈ E := ⟨c0, by simpa [huX] using h2⟩
            have h4 := hφlim _ hXE
            simp only [huX] at h4
            rw [← h1]
            exact tendsto_nhds_unique h3 h4
          have hFint : ∀ (g : ℕ → Ω → ℝ), StationaryIntegrable g P → ∀ G : Ω → ℝ,
              (∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, g n ω) / (N:ℝ)) atTop (𝓝 (G ω))) →
              Integrable G P := by
            intro g hst G hG
            obtain ⟨⟨hgm, hmp⟩, hgi⟩ := hst
            set Y : Ω → ℕ → ℝ := fun ω n => g n ω with hY
            have hYm : Measurable Y := measurable_pi_lambda _ hgm
            have hstat : ∀ n, ∫ ω, |g n ω| ∂P = ∫ ω, |g 0 ω| ∂P := by
              have key : ∀ n, ∫ ω, |g n ω| ∂P = ∫ x, |x n| ∂(P.map Y) := by
                intro n
                rw [integral_map hYm.aemeasurable]
                exact ((measurable_pi_apply n).abs).aestronglyMeasurable
              intro n
              induction n with
              | zero => rfl
              | succ k ih =>
                rw [← ih, key, key]
                have h2 := integral_map (μ := P.map Y) hmp.measurable.aemeasurable (f := fun y : ℕ → ℝ => |y k|)
                  (by rw [hmp.map_eq]; exact ((measurable_pi_apply k).abs).aestronglyMeasurable)
                rw [hmp.map_eq] at h2
                exact h2.symm
            set A : ℕ → Ω → ℝ := fun N ω => (∑ n ∈ Finset.range N, g n ω) / (N:ℝ) with hA
            have hAi : ∀ N, Integrable (A N) P := fun N =>
              (integrable_finsetSum _ (fun n _ => hgi n)).div_const _
            have hAm : ∀ N, AEStronglyMeasurable (A N) P := fun N => (hAi N).aestronglyMeasurable
            have hGm : AEStronglyMeasurable G P := aestronglyMeasurable_of_tendsto_ae atTop hAm hG
            set K := ∫ ω, |g 0 ω| ∂P with hK
            have hAb : ∀ N, ∫ ω, |A N ω| ∂P ≤ K := by
              intro N
              rcases Nat.eq_zero_or_pos N with h0 | hpos
              · subst h0; simp [hA, hK]; exact integral_nonneg (fun _ => abs_nonneg _)
              have hNpos : (0:ℝ) < N := by exact_mod_cast hpos
              calc ∫ ω, |A N ω| ∂P ≤ ∫ ω, (∑ n ∈ Finset.range N, |g n ω|) / (N:ℝ) ∂P := by
                    apply integral_mono (hAi N).abs
                    · exact (integrable_finsetSum _ (fun n _ => (hgi n).abs)).div_const _
                    · intro ω
                      simp only [hA, abs_div, Nat.abs_cast]
                      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNpos.le
                _ = (∑ n ∈ Finset.range N, ∫ ω, |g n ω| ∂P) / (N:ℝ) := by
                    rw [integral_div, integral_finsetSum _ (fun n _ => (hgi n).abs)]
                _ = K := by
                    rw [Finset.sum_congr rfl (fun n _ => hstat n)]
                    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hK]
                    field_simp
            have hnorm : ∀ N, eLpNorm (A N) 1 P = ENNReal.ofReal (∫ ω, |A N ω| ∂P) := by
              intro N
              rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hAi N)]
              rfl
            have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) hAm G hG
            have hfin : eLpNorm G 1 P < ⊤ := by
              refine lt_of_le_of_lt hlim (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := K)))
              apply Filter.liminf_le_of_frequently_le'
              apply Frequently.of_forall
              intro N
              rw [hnorm]
              exact ENNReal.ofReal_le_ofReal (hAb N)
            exact memLp_one_iff_integrable.1 ⟨hGm, hfin⟩
          have hpw : ∀ᵐ ω ∂P, ∃ l, 0 < l ∧ IsArrivalRate (t ω) l ∧
              Tendsto (fun n : ℕ => t ω n / ((n:ℝ) + 1)) atTop (𝓝 (1 / l)) := by
            filter_upwards [hpath] with ω hP
            obtain ⟨l, hl0, hl⟩ := hP.2.2.2.2.2.1
            exact ⟨l, hl0, hl, hinvl _ l hP.1 hl0 hl⟩
          obtain ⟨c, hc⟩ := hErg (hpw.mono fun ω ⟨l, _, _, h⟩ => ⟨_, h⟩)
          obtain ⟨ω0, hω0c, ⟨l0, hl00, _, hl0t⟩⟩ := (hc.and hpw).exists
          have hc_eq := hω0c _ hl0t
          have hcpos : 0 < c := by rw [← hc_eq]; positivity
          set lam := 1 / c with hlam
          set G : Ω → ℝ := fun ω => limUnder atTop
            (fun N : ℕ => (∑ n ∈ Finset.range N, custTotal (f ω) n) / (N:ℝ)) with hGdef
          have hGlim : ∀ᵐ ω ∂P, IsCustomerAverage (custTotal (f ω)) (G ω) := by
            filter_upwards [hpath] with ω hP
            obtain ⟨G0, h0⟩ := hcust _ _ _ hP
            exact tendsto_nhds_limUnder ⟨G0, h0⟩
          have hGint : Integrable G P := hFint (fun n ω => custTotal (f ω) n) hvii G hGlim
          refine ⟨lam, G, fun ω => lam * G ω, by positivity, hGint, hGint.const_mul lam, ?_, ?_⟩
          · filter_upwards [hpath, hc, hGlim, hpw] with ω hP hcω hGω hlω
            obtain ⟨l, hl0, hl, hlt⟩ := hlω
            have hll : l = lam := by
              have := hcω _ hlt
              rw [hlam, ← this]; field_simp
            rw [← hll]
            exact ⟨hl, hGω, hpathT _ _ _ hP l hl0 hl _ hGω, rfl⟩
          · unfold ensembleAverage
            exact integral_const_mul lam G)
