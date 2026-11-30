-- Prove2me | solution 1 for GreedyRS.Greedy.Supplement.theorem3_full
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:42.072203+00:00
-- url     : https://prove2.me/submissions/5823753c-4129-4e5d-a8fc-f26fcf91a638

import Mathlib
import Definitions.hex_b7.hex_66.Def_GreedyRS_Greedy_Setting
import Theorems.hex_90.hex_bd.Thm_GreedyRS_EFG_theorem3_efg_sample_optimality

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

set_option autoImplicit false

open GreedyRS
open GreedyRS.Greedy

/-- Theorem 3 in full: the general lower bound and SC-CV convergence.
The first conjunct is exactly the published lower-bound clause, available from the imported theorem.
The SC-CV calibration uses the actual common σ, as in Theorem 2 and EC.2.2. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ℕ → ℝ) (v : ℕ → ℝ≥0) (X : ℕ → ℕ → Ω → ℝ)
    (hX : NormalArray P μ v X) (hv : ∀ i, 0 < v i)
    (γ σbar : ℝ) (hγ : 0 < γ) (hσbar : 0 < σbar)
    (hgap : ∀ i, 1 ≤ i → μ i ≤ μ 0 - γ) (hvar : ∀ i, (v i : ℝ) ≤ σbar ^ 2)
    (n0 : ℕ) (hn0 : 1 ≤ n0) (ng : ℝ)
    (hng : Cn0 (γ / σbar) n0 < ENNReal.ofReal ((n0 : ℝ) + ng)) :
    ((∃ γ0 ∈ Set.Ioo 0 γ, Cn0 ((γ - γ0) / σbar) n0 = ENNReal.ofReal ((n0 : ℝ) + ng)) ∧
      ∀ γ0 ∈ Set.Ioo 0 γ, Cn0 ((γ - γ0) / σbar) n0 = ENNReal.ofReal ((n0 : ℝ) + ng) →
        P {ω | AboveFrom (runMean (fun i j => X i j ω) 0) n0 (μ 0 - γ0)} ≤
          Filter.liminf (fun k : ℕ => pcs P X k n0 ⌊((n0 : ℝ) + ng) * k⌋₊) Filter.atTop) ∧
    (∀ (σ : ℝ), 0 < σ → (∀ i, 1 ≤ i → μ i = μ 0 - γ) →
      (∀ i, (v i : ℝ) = σ ^ 2) →
      (∃ γ0 ∈ Set.Ioo 0 γ, Cn0 ((γ - γ0) / σ) n0 = ENNReal.ofReal ((n0 : ℝ) + ng)) ∧
      ∀ γ0 ∈ Set.Ioo 0 γ, Cn0 ((γ - γ0) / σ) n0 = ENNReal.ofReal ((n0 : ℝ) + ng) →
        Tendsto (fun k : ℕ => pcs P X k n0 ⌊((n0 : ℝ) + ng) * k⌋₊) atTop
          (𝓝 (P {ω | AboveFrom (runMean (fun i j => X i j ω) 0) n0 (μ 0 - γ0)}))) := by
            have lead : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (s : ℕ → ℕ), 0 < k →
                leader k x s < k ∧ (∀ j < k, runMean x j (s j) ≤ runMean x (leader k x s) (s (leader k x s)))
                ∧ ∀ i < leader k x s, runMean x i (s i) < runMean x (leader k x s) (s (leader k x s)) := by
              intro k x s hk
              classical
              have h1 : ∃ h, leader k x s = @Nat.find _ h (exists_leader k hk x s) := by
                unfold leader
                rw [dif_pos hk]
                exact ⟨_, rfl⟩
              obtain ⟨h, h1⟩ := h1
              have h2 := (@Nat.find_eq_iff (leader k x s) _ h (exists_leader k hk x s)).1 h1.symm
              obtain ⟨⟨h3, h4⟩, h5⟩ := h2
              refine ⟨h3, h4, fun i hi => ?_⟩
              have h6 := h5 i hi
              by_contra h7
              push Not at h7
              exact h6 ⟨hi.trans h3, fun j hj => (h4 j hj).trans h7⟩
            have sz_succ : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (m : ℕ), efgSizes k n0 x (m+1) =
                Function.update (efgSizes k n0 x m) (leader k x (efgSizes k n0 x m))
                  (efgSizes k n0 x m (leader k x (efgSizes k n0 x m)) + 1) := fun k x m => rfl
            have sz_zero : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ), efgSizes k n0 x 0 = fun _ => n0 := fun k x => rfl
            have sz_mono : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (m i : ℕ),
                efgSizes k n0 x m i ≤ efgSizes k n0 x (m+1) i := by
              intro k x m i
              rw [sz_succ, Function.update_apply]
              split_ifs with h
              · rw [h]; omega
              · exact le_rfl
            have sz_ge : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (m i : ℕ), n0 ≤ efgSizes k n0 x m i := by
              intro k x m
              induction m with
              | zero => intro i; rw [sz_zero]
              | succ m ih => intro i; exact (ih i).trans (sz_mono k x m i)
            have sz_sum : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (m : ℕ), 0 < k →
                ∑ i ∈ Finset.range k, efgSizes k n0 x m i = n0 * k + m := by
              intro k x m hk
              induction m with
              | zero => rw [sz_zero]; simp [mul_comm]
              | succ m ih =>
                have hl := (lead k x (efgSizes k n0 x m) hk).1
                rw [sz_succ, Finset.sum_update_of_mem (Finset.mem_range.2 hl)]
                have := Finset.add_sum_erase (Finset.range k) (efgSizes k n0 x m) (Finset.mem_range.2 hl)
                rw [Finset.sdiff_singleton_eq_erase]
                omega
            have inv2 : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (m : ℕ), 0 < k → ∀ i, 1 ≤ i → ∀ n, n0 ≤ n →
                n < efgSizes k n0 x m i → ∃ l, n0 ≤ l ∧ l ≤ efgSizes k n0 x m 0 ∧
                  runMean x 0 l < runMean x i n := by
              intro k x m hk
              induction m with
              | zero => intro i hi n hn hn'; simp only [sz_zero] at hn'; omega
              | succ m ih =>
                intro i hi n hn hn'
                by_cases hc : n < efgSizes k n0 x m i
                · obtain ⟨l, h1, h2, h3⟩ := ih i hi n hn hc
                  exact ⟨l, h1, h2.trans (sz_mono k x m 0), h3⟩
                · rw [sz_succ, Function.update_apply] at hn'
                  split_ifs at hn' with hil
                  · have hne : n = efgSizes k n0 x m i := by rw [← hil] at hn'; omega
                    refine ⟨efgSizes k n0 x m 0, sz_ge k x m 0, sz_mono k x m 0, ?_⟩
                    have := (lead k x (efgSizes k n0 x m) hk).2.2 0 (by omega)
                    rw [← hil] at this
                    rw [hne]; exact this
                  · omega
            have inv3 : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (m : ℕ), 0 < k → ∀ l, n0 ≤ l →
                l < efgSizes k n0 x m 0 → ∀ i < k, ∃ n, n0 ≤ n ∧ n ≤ efgSizes k n0 x m i ∧
                  runMean x i n ≤ runMean x 0 l := by
              intro k x m hk
              induction m with
              | zero => intro l hl hl'; simp only [sz_zero] at hl'; omega
              | succ m ih =>
                intro l hl hl' i hi
                by_cases hc : l < efgSizes k n0 x m 0
                · obtain ⟨n, h1, h2, h3⟩ := ih l hl hc i hi
                  exact ⟨n, h1, h2.trans (sz_mono k x m i), h3⟩
                · rw [sz_succ, Function.update_apply] at hl'
                  split_ifs at hl' with hil
                  · have hne : l = efgSizes k n0 x m 0 := by rw [← hil] at hl'; omega
                    refine ⟨efgSizes k n0 x m i, sz_ge k x m i, sz_mono k x m i, ?_⟩
                    have := (lead k x (efgSizes k n0 x m) hk).2.1 i hi
                    rw [← hil] at this
                    rw [hne]; exact this
                  · omega
            have det : ∀ (k B : ℕ) (x : ℕ → ℕ → ℝ) (b1 b2 : ℝ) (T : ℕ), 0 < k → n0 * k ≤ B → n0 ≤ T →
                runMean x 0 T < b1 → (∀ l, n0 ≤ l → l < T → b2 < runMean x 0 l) → efgSelect k n0 B x = 0 →
                ∃ s : ℕ → ℕ, (∑ i ∈ Finset.range k, s i = B) ∧
                  ((∀ i < k, ∃ n, n0 ≤ n ∧ n ≤ s i ∧ runMean x i n < b1) ∨
                   (s 0 < T ∧ ∀ i, 1 ≤ i → ∀ n, n0 ≤ n → n < s i → b2 < runMean x i n)) := by
              intro k B x b1 b2 T hk hB hT hT1 hT2 hsel
              refine ⟨efgSizes k n0 x (B - n0 * k), ?_, ?_⟩
              · rw [sz_sum k x _ hk]; omega
              · unfold efgSelect at hsel
                rcases lt_trichotomy (efgSizes k n0 x (B - n0 * k) 0) T with h | h | h
                · right
                  refine ⟨h, fun i hi n hn hn' => ?_⟩
                  obtain ⟨l, h1, h2, h3⟩ := inv2 k x _ hk i hi n hn hn'
                  exact (hT2 l h1 (by omega)).trans h3
                · left
                  intro i hi
                  refine ⟨_, sz_ge k x _ i, le_rfl, ?_⟩
                  have := (lead k x (efgSizes k n0 x (B - n0 * k)) hk).2.1 i hi
                  rw [hsel, h] at this
                  exact this.trans_lt hT1
                · left
                  intro i hi
                  obtain ⟨n, h1, h2, h3⟩ := inv3 k x _ hk T hT h i hi
                  exact ⟨n, h1, h2, h3.trans_lt hT1⟩
            have inv4 : ∀ (k : ℕ) (x : ℕ → ℕ → ℝ) (T : ℕ), 0 < k → n0 ≤ T →
                (∀ l, n0 ≤ l → runMean x 0 T ≤ runMean x 0 l) → ∀ m, T < efgSizes k n0 x m 0 →
                ∀ i, 1 ≤ i → i < k → runMean x i (efgSizes k n0 x m i) ≤ runMean x 0 T := by
              intro k x T hk hT hTm m
              induction m with
              | zero => intro h; simp only [sz_zero] at h; omega
              | succ m ih =>
                intro h i hi hik
                by_cases hc : T < efgSizes k n0 x m 0
                · have hl0 : leader k x (efgSizes k n0 x m) = 0 := by
                    by_contra hne
                    have h1 := (lead k x (efgSizes k n0 x m) hk).2.2 0 (by omega)
                    have h2 := ih hc _ (by omega) (lead k x (efgSizes k n0 x m) hk).1
                    have h3 := hTm _ (sz_ge k x m 0)
                    linarith
                  rw [sz_succ, hl0, Function.update_apply, if_neg (by omega)]
                  exact ih hc i hi hik
                · rw [sz_succ, Function.update_apply] at h
                  split_ifs at h with hil
                  · have hne : T = efgSizes k n0 x m 0 := by rw [← hil] at h; omega
                    rw [sz_succ, ← hil, Function.update_apply, if_neg (by omega)]
                    have := (lead k x (efgSizes k n0 x m) hk).2.1 i hik
                    rw [← hil] at this
                    rw [hne]; exact this
                  · omega
            have c_anti : ∀ (x y : ℝ) (z : ℕ → ℝ), x ≤ y → crossTime y n0 z ≤ crossTime x n0 z := by
              intro x y z hxy
              unfold crossTime
              refine le_iInf₂ fun n hn => ?_
              exact iInf₂_le n ⟨hn.1, hn.2.trans_le hxy⟩
            have c_le : ∀ (x : ℝ) (z : ℕ → ℝ) (n : ℕ), n0 ≤ n → zbar z n < x → crossTime x n0 z ≤ n := by
              intro x z n h1 h2
              unfold crossTime
              exact iInf₂_le n ⟨h1, h2⟩
            have c_ge : ∀ (x : ℝ) (z : ℕ → ℝ) (s : ℕ), (∀ n, n0 ≤ n → n < s → x ≤ zbar z n) →
                (s : ℕ∞) ≤ crossTime x n0 z := by
              intro x z s h
              unfold crossTime
              refine le_iInf₂ fun n hn => ?_
              by_contra hc
              push Not at hc
              have : n < s := by exact_mod_cast hc
              exact absurd hn.2 (not_lt.2 (h n hn.1 this))
            have C_anti : ∀ (x y : ℝ), x ≤ y → Cn0 y n0 ≤ Cn0 x n0 := by
              intro x y hxy
              unfold Cn0
              exact lintegral_mono fun z => ENat.toENNReal_le.2 (c_anti x y z hxy)
            have zb_meas : ∀ n, Measurable (fun z : ℕ → ℝ => zbar z n) := by
              intro n
              unfold zbar
              exact (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).div_const _
            have c_meas : ∀ (x : ℝ), Measurable (fun z => ((crossTime x n0 z : ℕ∞) : ℝ≥0∞)) := by
              intro x
              classical
              have : (fun z => ((crossTime x n0 z : ℕ∞) : ℝ≥0∞)) = fun z => ⨅ n : ℕ,
                  if n0 ≤ n ∧ zbar z n < x then (n : ℝ≥0∞) else ⊤ := by
                funext z
                unfold crossTime
                rw [ENat.toENNReal_iInf]
                congr 1
                funext n
                rw [ENat.toENNReal_iInf]
                by_cases h : n0 ≤ n ∧ zbar z n < x
                · simp [h]
                · simp [h]
              rw [this]
              refine Measurable.iInf fun n => Measurable.ite ?_ measurable_const measurable_const
              by_cases h : n0 ≤ n
              · simp only [h, true_and]
                exact measurableSet_lt (zb_meas n) measurable_const
              · simp [h]
            have hprob : IsProbabilityMeasure stdNormalSeq := by
              unfold stdNormalSeq; infer_instance
            have std_facts : (∀ x : ℝ, 0 < x → Cn0 x n0 ≠ ⊤) ∧ (∀ᵐ z ∂stdNormalSeq, ∃ n, n0 ≤ n ∧ zbar z n < 0) ∧
                (∀ c : ℝ≥0∞, c ≠ ⊤ → ∃ x : ℝ, 0 < x ∧ c < Cn0 x n0) ∧
                (∀ x : ℝ, 0 < x → ContinuousAt (fun x => Cn0 x n0) x) := by
              have ind : iIndepFun (fun (j : ℕ) (z : ℕ → ℝ) => z j) stdNormalSeq := by
                unfold stdNormalSeq
                exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ y => y)
                  (fun _ => measurable_id)
              have law : ∀ j : ℕ, stdNormalSeq.map (fun z : ℕ → ℝ => z j) = gaussianReal 0 1 := by
                intro j
                unfold stdNormalSeq
                exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) j).map_eq
              have gsum : ∀ m n : ℕ, stdNormalSeq.map (∑ j ∈ Finset.range n, fun z : ℕ → ℝ => z (m + j)) =
                  gaussianReal 0 n := by
                intro m n
                have hind : iIndepFun (fun (j : ℕ) (z : ℕ → ℝ) => z (m + j)) stdNormalSeq :=
                  ind.precomp (g := fun j => m + j) (fun a b h => by simpa using h)
                induction n with
                | zero =>
                  simp only [Finset.range_zero, Finset.sum_empty]
                  have : (0 : (ℕ → ℝ) → ℝ) = fun _ => 0 := rfl
                  rw [this, Measure.map_const]
                  simp
                | succ n ih =>
                  rw [Finset.sum_range_succ]
                  have := gaussianReal_add_gaussianReal_of_indepFun
                    (hind.indepFun_sum_range_succ (fun j => measurable_pi_apply _) n) ih (law (m + n))
                  rw [this]
                  congr 1
                  · simp
                  · push_cast; ring
              have smeas : ∀ m n : ℕ, Measurable (∑ j ∈ Finset.range n, fun z : ℕ → ℝ => z (m + j)) := by
                intro m n
                have h3 : (∑ j ∈ Finset.range n, fun z : ℕ → ℝ => z (m + j)) =
                    fun z => ∑ j ∈ Finset.range n, z (m + j) := by
                  funext ω; rw [Finset.sum_apply]
                rw [h3]
                exact Finset.measurable_sum _ fun j _ => measurable_pi_apply _
              have nul : ∀ x : ℝ, ∀ᵐ z ∂stdNormalSeq, ∀ n, 1 ≤ n → zbar z n ≠ x := by
                intro x
                rw [ae_all_iff]
                intro n
                by_cases hn : 1 ≤ n
                · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
                  have hvn : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                  have h1 : stdNormalSeq ((∑ j ∈ Finset.range n, fun z : ℕ → ℝ => z (0 + j)) ⁻¹' {(n : ℝ) * x}) = 0 := by
                    rw [← Measure.map_apply (smeas 0 n) (measurableSet_singleton _), gsum 0 n]
                    exact gaussianReal_absolutelyContinuous _ hvn (by simp)
                  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with z hz _ hz2
                  apply hz
                  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_apply, zero_add]
                  unfold zbar at hz2
                  rw [div_eq_iff hn'.ne'] at hz2
                  linarith
                · exact Eventually.of_forall fun ω h => absurd h hn
              have indepM : ∀ m : ℕ, IndepFun (fun (z : ℕ → ℝ) (j : ℕ) => if j < m then z j else 0)
                  (fun (z : ℕ → ℝ) (j : ℕ) => z (m + j)) stdNormalSeq := by
                intro m
                rw [IndepFun_iff_Indep]
                have h0 := indep_iSup_of_disjoint (fun p : ℕ => (measurable_pi_apply (X := fun _ : ℕ => ℝ) p).comap_le)
                  ind.iIndep (S := {p | p < m}) (T := {p | m ≤ p})
                  (Set.disjoint_left.2 fun p hp hp' => by simp at hp hp'; omega)
                have hl1 : MeasurableSpace.comap (fun (z : ℕ → ℝ) (j : ℕ) => if j < m then z j else 0)
                    MeasurableSpace.pi ≤ ⨆ p ∈ {p : ℕ | p < m}, MeasurableSpace.comap (fun z : ℕ → ℝ => z p) inferInstance := by
                  unfold MeasurableSpace.pi
                  rw [MeasurableSpace.comap_iSup]
                  refine iSup_le fun j => ?_
                  rw [MeasurableSpace.comap_comp]
                  by_cases hj : j < m
                  · refine le_iSup₂_of_le j hj (le_of_eq ?_)
                    congr 1
                    funext z
                    simp [hj]
                  · have : ((fun b : ℕ → ℝ => b j) ∘ fun (z : ℕ → ℝ) (j : ℕ) => if j < m then z j else 0) = fun _ => 0 := by
                      funext z; simp [hj]
                    rw [this, MeasurableSpace.comap_const]
                    exact bot_le
                have hl2 : MeasurableSpace.comap (fun (z : ℕ → ℝ) (j : ℕ) => z (m + j))
                    MeasurableSpace.pi ≤ ⨆ p ∈ {p : ℕ | m ≤ p}, MeasurableSpace.comap (fun z : ℕ → ℝ => z p) inferInstance := by
                  unfold MeasurableSpace.pi
                  rw [MeasurableSpace.comap_iSup]
                  refine iSup_le fun j => ?_
                  rw [MeasurableSpace.comap_comp]
                  exact le_iSup₂_of_le (m + j) (by simp) le_rfl
                exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h0 hl2) hl1
              have zb_trunc : ∀ (m n : ℕ) (z : ℕ → ℝ), n ≤ m → zbar (fun j => if j < m then z j else 0) n = zbar z n := by
                intro m n z hnm
                unfold zbar
                congr 1
                refine Finset.sum_congr rfl fun j hj => ?_
                exact if_pos (by have := Finset.mem_range.1 hj; omega)
              have Cfin : ∀ x : ℝ, 0 < x → Cn0 x n0 ≠ ⊤ := by
                intro x hx
                -- pointwise bound
                have hpt : ∀ z : ℕ → ℝ, ((crossTime x n0 z : ℕ∞) : ℝ≥0∞) ≤
                    (n0 : ℝ≥0∞) + ∑' n : ℕ, ({z : ℕ → ℝ | x ≤ zbar z (n + 1)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) z := by
                  intro z
                  by_cases hd : ∃ n, n0 ≤ n ∧ zbar z n < x
                  · classical
                    obtain ⟨hT1, hT2⟩ := Nat.find_spec hd
                    have hmin := fun l (hl : l < Nat.find hd) => Nat.find_min hd hl
                    generalize Nat.find hd = T at hT1 hT2 hmin
                    have h1 : ((crossTime x n0 z : ℕ∞) : ℝ≥0∞) ≤ (T : ℝ≥0∞) := by
                      simpa using ENat.toENNReal_le.2 (c_le x z T hT1 hT2)
                    refine h1.trans ?_
                    have h2 : ∑ n ∈ Finset.Ico n0 T, (1 : ℝ≥0∞) ≤ ∑' n : ℕ,
                        ({z : ℕ → ℝ | x ≤ zbar z (n + 1)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) z := by
                      have h3 : ∑ n ∈ Finset.Ico (n0 - 1) (T - 1), (1 : ℝ≥0∞) ≤ ∑ n ∈ Finset.Ico (n0 - 1) (T - 1),
                          ({z : ℕ → ℝ | x ≤ zbar z (n + 1)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) z := by
                        refine Finset.sum_le_sum fun n hn => ?_
                        have := Finset.mem_Ico.1 hn
                        rw [Set.indicator_of_mem]
                        · simp
                        · show x ≤ zbar z (n + 1)
                          by_contra hcc
                          exact hmin (n + 1) (by omega) ⟨by omega, not_le.1 hcc⟩
                      refine le_trans (le_of_eq ?_) (h3.trans (ENNReal.sum_le_tsum _))
                      simp only [Finset.sum_const, Nat.card_Ico]
                      congr 1
                      omega
                    calc (T : ℝ≥0∞) = (n0 : ℝ≥0∞) + ((T - n0 : ℕ) : ℝ≥0∞) := by
                          rw [← Nat.cast_add]; congr 1; omega
                      _ ≤ _ := by
                          refine add_le_add_right (le_trans (le_of_eq ?_) h2) _
                          simp
                  · push Not at hd
                    have h1 : (∑' n : ℕ, ({z : ℕ → ℝ | x ≤ zbar z (n + 1)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) z) = ⊤ := by
                      by_contra hcc
                      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hcc
                      refine absurd hN (not_lt.2 ?_)
                      have h3 : ∑ n ∈ Finset.Ico n0 (n0 + N), (1 : ℝ≥0∞) ≤ ∑ n ∈ Finset.Ico n0 (n0 + N),
                          ({z : ℕ → ℝ | x ≤ zbar z (n + 1)}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) z := by
                        refine Finset.sum_le_sum fun n hn => ?_
                        have := Finset.mem_Ico.1 hn
                        rw [Set.indicator_of_mem]
                        · simp
                        · exact hd (n + 1) (by omega)
                      refine le_trans (le_of_eq ?_) (h3.trans (ENNReal.sum_le_tsum _))
                      simp
                    rw [h1]; simp
                have htail : ∀ n : ℕ, stdNormalSeq {z : ℕ → ℝ | x ≤ zbar z (n + 1)} ≤
                    ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)) ^ n) := by
                  intro n
                  have hn' : (0 : ℝ) < (n + 1 : ℕ) := by positivity
                  have h1 := measure_ge_le_exp_mul_mgf (μ := stdNormalSeq)
                    (X := ∑ j ∈ Finset.range (n+1), fun z : ℕ → ℝ => z (0 + j)) (t := x) ((n + 1 : ℕ) * x) hx.le (by
                      have h2 : Integrable (fun y => Real.exp (x * y)) (gaussianReal 0 ((n + 1 : ℕ) : ℝ≥0)) :=
                        integrable_exp_mul_gaussianReal x
                      rw [← gsum 0 (n + 1)] at h2
                      exact h2.comp_measurable (smeas 0 (n + 1)))
                  rw [mgf_gaussianReal (gsum 0 (n + 1)), ← Real.exp_add] at h1
                  have h3 : {z : ℕ → ℝ | x ≤ zbar z (n + 1)} = {z | ((n + 1 : ℕ) : ℝ) * x ≤
                      (∑ j ∈ Finset.range (n+1), fun z : ℕ → ℝ => z (0 + j)) z} := by
                    ext z
                    simp only [Set.mem_ofPred_eq, Finset.sum_apply, zero_add]
                    unfold zbar
                    rw [le_div_iff₀ hn', mul_comm]
                  rw [h3, ← ENNReal.ofReal_toReal (measure_ne_top stdNormalSeq _)]
                  refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
                  rw [← Real.exp_nat_mul]
                  apply Real.exp_le_exp.2
                  push_cast
                  nlinarith [sq_nonneg x]
                have h1 : Cn0 x n0 ≤ (n0 : ℝ≥0∞) + ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(x ^ 2 / 2)) ^ n) := by
                  unfold Cn0
                  refine (lintegral_mono hpt).trans ?_
                  rw [lintegral_add_left measurable_const, lintegral_tsum]
                  · refine add_le_add (by simp) (ENNReal.tsum_le_tsum fun n => ?_)
                    exact (lintegral_indicator_one_le _).trans (htail n)
                  · intro n
                    exact (measurable_one.indicator (measurableSet_le measurable_const (zb_meas _))).aemeasurable
                refine ne_top_of_le_ne_top ?_ h1
                refine ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ?_⟩
                refine (Summable.tsum_ofReal_ne_top ?_)
                exact summable_geometric_of_lt_one (Real.exp_pos _).le (by
                  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [sq_pos_of_pos hx]))
              have Ccont : ∀ x : ℝ, 0 < x → ContinuousAt (fun x => Cn0 x n0) x := by
                intro x hx
                unfold ContinuousAt Cn0
                refine tendsto_lintegral_filter_of_dominated_convergence
                  (fun z => ((crossTime (x / 2) n0 z : ℕ∞) : ℝ≥0∞)) (Eventually.of_forall fun y => c_meas y) ?_
                  (Cfin (x / 2) (by linarith)) ?_
                · filter_upwards [eventually_gt_nhds (show x / 2 < x by linarith)] with y hy
                  exact Eventually.of_forall fun z => ENat.toENNReal_le.2 (c_anti _ _ z hy.le)
                · have hlt := ae_lt_top (c_meas x) (Cfin x hx)
                  filter_upwards [hlt, nul x] with z hz1 hz2
                  have hd : ∃ n, n0 ≤ n ∧ zbar z n < x := by
                    by_contra hcc
                    push Not at hcc
                    have : crossTime x n0 z = ⊤ := by
                      rw [ENat.eq_top_iff_forall_ge]
                      intro s
                      exact c_ge x z s fun n hn _ => hcc n hn
                    rw [this] at hz1
                    simp at hz1
                  classical
                  obtain ⟨hT1, hT2⟩ := Nat.find_spec hd
                  have hmin := fun l (hl : l < Nat.find hd) => Nat.find_min hd hl
                  generalize Nat.find hd = T at hT1 hT2 hmin
                  have key : ∀ y, zbar z T < y → (∀ n ∈ Finset.range T, n0 ≤ n → y ≤ zbar z n) → crossTime y n0 z = T := by
                    intro y h1 h2
                    exact le_antisymm (c_le y z T hT1 h1) (c_ge y z T fun n hn hn' => h2 n (Finset.mem_range.2 hn') hn)
                  have hx' : ∀ n ∈ Finset.range T, n0 ≤ n → x < zbar z n := by
                    intro n hn hn1
                    refine lt_of_le_of_ne ?_ (hz2 n (by omega)).symm
                    by_contra hcc
                    exact hmin n (Finset.mem_range.1 hn) ⟨hn1, not_le.1 hcc⟩
                  rw [key x hT2 (fun n hn hn1 => (hx' n hn hn1).le)]
                  refine tendsto_const_nhds.congr' ?_
                  have f2 : ∀ᶠ y in 𝓝 x, ∀ n ∈ Finset.range T, n0 ≤ n → y ≤ zbar z n := by
                    rw [Filter.eventually_all_finset]
                    intro n hn
                    by_cases hn1 : n0 ≤ n
                    · exact (eventually_lt_nhds (hx' n hn hn1)).mono fun y hy _ => hy.le
                    · exact Eventually.of_forall fun y h => absurd h hn1
                  filter_upwards [eventually_gt_nhds hT2, f2] with y h1 h2
                  rw [key y h1 h2]
              have Umeas : ∀ (m : ℕ), MeasurableSet {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n} := by
                intro m
                simp only [Set.ofPred_forall]
                exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
                  measurableSet_le measurable_const (zb_meas n)
              have hp1 : gaussianReal 0 1 (Set.Ici (-1)) < 1 := by
                refine lt_of_le_of_ne prob_le_one fun h => ?_
                rw [← prob_compl_eq_zero_iff measurableSet_Ici] at h
                have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
                rw [Set.compl_Ici, Real.volume_Iio] at h2
                exact ENNReal.top_ne_zero h2
              have hscale : ∀ m L : ℕ, 1 ≤ L → stdNormalSeq ((fun (z : ℕ → ℝ) (j : ℕ) => z (m + j)) ⁻¹'
                  {y | -(L : ℝ) ≤ ∑ j ∈ Finset.range (L ^ 2), y j}) = gaussianReal 0 1 (Set.Ici (-1)) := by
                intro m L hL
                have hL' : (0 : ℝ) < L := by exact_mod_cast hL
                have h1 : (fun (z : ℕ → ℝ) (j : ℕ) => z (m + j)) ⁻¹'
                  {y | -(L : ℝ) ≤ ∑ j ∈ Finset.range (L ^ 2), y j} =
                  (∑ j ∈ Finset.range (L ^ 2), fun z : ℕ → ℝ => z (m + j)) ⁻¹' (Set.Ici (-(L : ℝ))) := by
                  ext z
                  simp [Finset.sum_apply]
                rw [h1, ← Measure.map_apply (smeas m (L ^ 2)) measurableSet_Ici, gsum]
                have h2 := gaussianReal_map_const_mul (μ := 0) (v := 1) (L : ℝ)
                have h3 : gaussianReal 0 ((L ^ 2 : ℕ) : ℝ≥0) = (gaussianReal 0 1).map (fun y => (L : ℝ) * y) := by
                  rw [h2]
                  congr 1
                  · simp
                  · apply NNReal.eq
                    simp
                rw [h3, Measure.map_apply (by fun_prop) measurableSet_Ici]
                congr 1
                ext y
                simp only [Set.mem_preimage, Set.mem_Ici]
                constructor
                · intro h; by_contra hcc; push Not at hcc; nlinarith
                · intro h; nlinarith
              have rec0 : stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} = 0 := by
                have s1 : ∀ m L : ℕ, n0 ≤ m → 1 ≤ L → stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} ≤
                    stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n} * gaussianReal 0 1 (Set.Ici (-1)) +
                    stdNormalSeq {z : ℕ → ℝ | (L : ℝ) < ∑ j ∈ Finset.range m, z j} := by
                  intro m L hm hL
                  have h1 := (indepM m).measure_inter_preimage_eq_mul _ {y | -(L : ℝ) ≤ ∑ j ∈ Finset.range (L ^ 2), y j}
                    (Umeas m) (measurableSet_le measurable_const
                      (Finset.measurable_sum _ fun j _ => measurable_pi_apply j))
                  rw [hscale m L hL] at h1
                  have h2 : (fun (z : ℕ → ℝ) (j : ℕ) => if j < m then z j else 0) ⁻¹'
                      {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n} =
                      {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n} := by
                    ext z
                    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
                    refine forall_congr' fun n => imp_congr_right fun _ => ?_
                    exact forall_congr' fun h => by rw [zb_trunc m n z h]
                  rw [h2] at h1
                  rw [← h1]
                  refine (measure_mono ?_).trans (measure_union_le _ _)
                  intro z hz
                  by_cases hS : (L : ℝ) < ∑ j ∈ Finset.range m, z j
                  · exact Or.inr hS
                  · refine Or.inl ⟨fun n h _ => hz n h, ?_⟩
                    show -(L : ℝ) ≤ ∑ j ∈ Finset.range (L ^ 2), z (m + j)
                    have h3 := hz (m + L ^ 2) (by omega)
                    unfold zbar at h3
                    have h4 : (0 : ℝ) < ((m + L ^ 2 : ℕ) : ℝ) := by
                      have : 0 < L ^ 2 := by positivity
                      exact_mod_cast (by omega : 0 < m + L ^ 2)
                    rw [le_div_iff₀ h4, zero_mul, Finset.sum_range_add] at h3
                    linarith
                have s2 : ∀ m : ℕ, Tendsto (fun L : ℕ => stdNormalSeq {z : ℕ → ℝ | (L : ℝ) < ∑ j ∈ Finset.range m, z j})
                    atTop (𝓝 0) := by
                  intro m
                  have h1 := tendsto_measure_iInter_atTop (μ := stdNormalSeq)
                    (s := fun L : ℕ => {z : ℕ → ℝ | (L : ℝ) < ∑ j ∈ Finset.range m, z j})
                    (fun L => (measurableSet_lt measurable_const
                      (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)).nullMeasurableSet)
                    (fun L L' h z hz => by
                      have : (L : ℝ) ≤ L' := by exact_mod_cast h
                      exact lt_of_le_of_lt this hz) ⟨0, measure_ne_top _ _⟩
                  have h2 : (⋂ L : ℕ, {z : ℕ → ℝ | (L : ℝ) < ∑ j ∈ Finset.range m, z j}) = ∅ := by
                    ext z
                    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
                    exact exists_nat_ge _
                  rw [h2, measure_empty] at h1
                  exact h1
                have s3 : ∀ m : ℕ, n0 ≤ m → stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} ≤
                    stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n} * gaussianReal 0 1 (Set.Ici (-1)) := by
                  intro m hm
                  have h1 := (tendsto_const_nhds (x := stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n} *
                    gaussianReal 0 1 (Set.Ici (-1)))).add (s2 m)
                  rw [add_zero] at h1
                  refine ge_of_tendsto h1 ?_
                  filter_upwards [eventually_ge_atTop 1] with L hL
                  exact s1 m L hm hL
                have s4 : Tendsto (fun m : ℕ => stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n}) atTop
                    (𝓝 (stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n})) := by
                  have h1 := tendsto_measure_iInter_atTop (μ := stdNormalSeq)
                    (s := fun m : ℕ => {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n})
                    (fun m => (Umeas m).nullMeasurableSet)
                    (fun m m' h z hz n h1 h2 => hz n h1 (h2.trans h)) ⟨0, measure_ne_top _ _⟩
                  have h2 : (⋂ m : ℕ, {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 ≤ zbar z n}) =
                      {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} := by
                    ext z
                    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
                    exact ⟨fun h n hn => h n n hn le_rfl, fun h m n hn _ => h n hn⟩
                  rw [h2] at h1
                  exact h1
                have s5 : stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} ≤
                    stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} * gaussianReal 0 1 (Set.Ici (-1)) := by
                  refine ge_of_tendsto (ENNReal.Tendsto.mul_const s4 (Or.inr hp1.ne_top)) ?_
                  filter_upwards [eventually_ge_atTop n0] with m hm
                  exact s3 m hm
                have hdt : stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} ≠ ⊤ := measure_ne_top _ _
                generalize stdNormalSeq {z : ℕ → ℝ | ∀ n, n0 ≤ n → 0 ≤ zbar z n} = d at s5 hdt
                generalize gaussianReal 0 1 (Set.Ici (-1)) = p at s5 hp1
                have t1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hdt hp1.ne_top) s5
                rw [ENNReal.toReal_mul] at t1
                have t2 : p.toReal < 1 := by
                  have := (ENNReal.toReal_lt_toReal hp1.ne_top ENNReal.one_ne_top).2 hp1
                  simpa using this
                have t3 : 0 ≤ d.toReal := ENNReal.toReal_nonneg
                have t4 : d.toReal = 0 := by nlinarith
                exact ((ENNReal.toReal_eq_zero_iff d).1 t4).resolve_right hdt
              have recur : ∀ᵐ z ∂stdNormalSeq, ∃ n, n0 ≤ n ∧ zbar z n < 0 := by
                filter_upwards [measure_eq_zero_iff_ae_notMem.1 rec0] with z hz
                by_contra hcc
                push Not at hcc
                exact hz hcc
              have Cinf : ∀ c : ℝ≥0∞, c ≠ ⊤ → ∃ x : ℝ, 0 < x ∧ c < Cn0 x n0 := by
                intro c hc
                by_contra hcon
                push Not at hcon
                have Vmeas : ∀ (m : ℕ), MeasurableSet {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 < zbar z n} := by
                  intro m
                  simp only [Set.ofPred_forall]
                  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
                    measurableSet_lt measurable_const (zb_meas n)
                obtain ⟨V, hV⟩ : ∃ V : ℕ → Set (ℕ → ℝ), V = fun m => {z : ℕ → ℝ | ∀ n, n0 ≤ n → n ≤ m → 0 < zbar z n} :=
                  ⟨_, rfl⟩
                have Vm : ∀ m, MeasurableSet (V m) := by rw [hV]; exact Vmeas
                have Vmem : ∀ m z, z ∈ V m ↔ ∀ n, n0 ≤ n → n ≤ m → 0 < zbar z n := by
                  intro m z; rw [hV]; rfl
                have Vtr : ∀ m z, (fun j => if j < m then z j else 0) ∈ V m ↔ z ∈ V m := by
                  intro m z
                  rw [Vmem, Vmem]
                  refine forall_congr' fun n => imp_congr_right fun _ => ?_
                  exact forall_congr' fun h => by rw [zb_trunc m n z h]
                have w1 : ∑' j, stdNormalSeq (V j) ≤ c := by
                  have h1 : ∑' j, stdNormalSeq (V j) = ∫⁻ z, ∑' j, (V j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ∂stdNormalSeq := by
                    rw [lintegral_tsum fun j => (measurable_one.indicator (Vm j)).aemeasurable]
                    congr 1
                    funext j
                    rw [lintegral_indicator_one (Vm j)]
                  rw [h1]
                  have h2 : ∀ z, ∑' j, (V j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ≤
                      ⨆ m : ℕ, ((crossTime (1 / ((m : ℝ) + 1)) n0 z : ℕ∞) : ℝ≥0∞) := by
                    intro z
                    refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
                    induction J with
                    | zero => simp
                    | succ J ih =>
                      by_cases hz : z ∈ V J
                      · have h3 : ∑ j ∈ Finset.range (J + 1), (V j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) z ≤ ((J + 1 : ℕ) : ℝ≥0∞) := by
                          refine (Finset.sum_le_sum fun j _ => Set.indicator_le_self (V j) (1 : (ℕ → ℝ) → ℝ≥0∞) z).trans ?_
                          simp
                        have f2 : ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.range (J + 1), n0 ≤ n →
                            1 / ((m : ℝ) + 1) < zbar z n := by
                          rw [Filter.eventually_all_finset]
                          intro n hn
                          by_cases hn1 : n0 ≤ n
                          · have := (Vmem J z).1 hz n hn1 (by have := Finset.mem_range.1 hn; omega)
                            exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const this).mono
                              fun m hm _ => hm
                          · exact Eventually.of_forall fun m h => absurd h hn1
                        obtain ⟨m, hm⟩ := f2.exists
                        have h4 := c_ge (1 / ((m : ℝ) + 1)) z (J + 1) fun n hn hn' =>
                          (hm n (Finset.mem_range.2 hn') hn).le
                        refine h3.trans (le_trans ?_ (le_iSup _ m))
                        simpa using ENat.toENNReal_le.2 h4
                      · rw [Finset.sum_range_succ, Set.indicator_of_notMem hz, add_zero]
                        exact ih
                  refine (lintegral_mono h2).trans ?_
                  rw [lintegral_iSup (fun m => c_meas _) (by
                    intro m m' hmm z
                    refine ENat.toENNReal_le.2 (c_anti _ _ z ?_)
                    exact one_div_le_one_div_of_le (by positivity) (by
                      have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
                      linarith))]
                  exact iSup_le fun m => hcon _ (by positivity)
                have hi : ∀ j : ℕ, Integrable (fun z : ℕ → ℝ => z j) stdNormalSeq := by
                  intro j
                  have h1 : Integrable (fun y : ℝ => y) (stdNormalSeq.map (fun z : ℕ → ℝ => z j)) := by
                    rw [law]
                    exact (memLp_id_gaussianReal 1).integrable le_rfl
                  exact h1.comp_measurable (measurable_pi_apply j)
                have hi0 : ∀ j : ℕ, ∫ z : ℕ → ℝ, z j ∂stdNormalSeq = 0 := by
                  intro j
                  have h1 : ∫ y, y ∂(stdNormalSeq.map (fun z : ℕ → ℝ => z j)) = ∫ z : ℕ → ℝ, z j ∂stdNormalSeq :=
                    integral_map (measurable_pi_apply j).aemeasurable aestronglyMeasurable_id
                  rw [← h1, law, integral_id_gaussianReal]
                have hi1 : ∀ j : ℕ, ∫⁻ z : ℕ → ℝ, ‖z j‖ₑ ∂stdNormalSeq = ∫⁻ y, ‖y‖ₑ ∂(gaussianReal 0 1) := by
                  intro j
                  rw [← law j, lintegral_map (by fun_prop) (measurable_pi_apply j)]
                have hi2 : ∫⁻ y, ‖y‖ₑ ∂(gaussianReal 0 1) ≠ ⊤ := by
                  rw [← hi1 0]
                  exact (hi 0).hasFiniteIntegral.ne
                obtain ⟨F, hF⟩ : ∃ F : ℕ → (ℕ → ℝ) → ℝ, F = fun j z => z j * (V j).indicator (1 : (ℕ → ℝ) → ℝ) z := ⟨_, rfl⟩
                have Fm : ∀ j, Measurable (F j) := by
                  intro j
                  rw [hF]
                  exact (measurable_pi_apply j).mul (measurable_one.indicator (Vm j))
                have F0 : ∀ j, ∫ z, F j z ∂stdNormalSeq = 0 := by
                  intro j
                  have h1 := (indepM j).comp (φ := (V j).indicator (1 : (ℕ → ℝ) → ℝ)) (ψ := fun y : ℕ → ℝ => y 0)
                    (measurable_one.indicator (Vm j))
                    (show Measurable fun y : ℕ → ℝ => y 0 from measurable_pi_apply 0)
                  have h2 : (V j).indicator (1 : (ℕ → ℝ) → ℝ) ∘ (fun (z : ℕ → ℝ) (i : ℕ) => if i < j then z i else 0) =
                      (V j).indicator (1 : (ℕ → ℝ) → ℝ) := by
                    funext z
                    rw [Function.comp_apply]
                    by_cases hz : z ∈ V j
                    · rw [Set.indicator_of_mem ((Vtr j z).2 hz), Set.indicator_of_mem hz]
                      rfl
                    · rw [Set.indicator_of_notMem (fun h => hz ((Vtr j z).1 h)), Set.indicator_of_notMem hz]
                  rw [h2] at h1
                  have h3 := h1.symm.integral_fun_mul_eq_mul_integral
                    (measurable_pi_apply (X := fun _ : ℕ => ℝ) (j + 0)).aestronglyMeasurable
                    (measurable_one.indicator (Vm j)).aestronglyMeasurable
                  have h4 : ∫ z : ℕ → ℝ, z (j + 0) ∂stdNormalSeq = 0 := hi0 (j + 0)
                  rw [hF]
                  refine Eq.trans h3 ?_
                  refine mul_eq_zero_of_left h4 _
                have F1 : ∀ j, ∫⁻ z, ‖F j z‖ₑ ∂stdNormalSeq = (∫⁻ y, ‖y‖ₑ ∂(gaussianReal 0 1)) * stdNormalSeq (V j) := by
                  intro j
                  have h1 := (indepM j).comp (φ := (V j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) (ψ := fun y : ℕ → ℝ => ‖y 0‖ₑ)
                    (measurable_one.indicator (Vm j)) (by fun_prop)
                  have h2 : (V j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ∘ (fun (z : ℕ → ℝ) (i : ℕ) => if i < j then z i else 0) =
                      (V j).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) := by
                    funext z
                    rw [Function.comp_apply]
                    by_cases hz : z ∈ V j
                    · rw [Set.indicator_of_mem ((Vtr j z).2 hz), Set.indicator_of_mem hz]
                      rfl
                    · rw [Set.indicator_of_notMem (fun h => hz ((Vtr j z).1 h)), Set.indicator_of_notMem hz]
                  rw [h2] at h1
                  have h3 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (by fun_prop)
                    (measurable_one.indicator (Vm j)) h1.symm
                  rw [lintegral_indicator_one (Vm j)] at h3
                  rw [← hi1 j]
                  refine Eq.trans ?_ h3
                  refine lintegral_congr fun z => ?_
                  rw [hF]
                  by_cases hz : z ∈ V j
                  · simp [hz]
                  · simp [hz]
                have F2 : ∑' j, ∫⁻ z, ‖F j z‖ₑ ∂stdNormalSeq ≠ ⊤ := by
                  simp only [F1]
                  rw [ENNReal.tsum_mul_left]
                  exact ENNReal.mul_ne_top hi2 (ne_top_of_le_ne_top hc w1)
                have F3 : ∫ z, ∑' j, F j z ∂stdNormalSeq = 0 := by
                  rw [integral_tsum (fun j => (Fm j).aestronglyMeasurable) F2]
                  simp [F0]
                have F4 : ∀ᵐ z ∂stdNormalSeq, ∃ a < 0, HasSum (fun j => F j z) a := by
                  filter_upwards [recur, nul 0] with z hz1 hz2
                  have hd : ∃ n, n0 ≤ n ∧ zbar z n ≤ 0 := by
                    obtain ⟨n, h1, h2⟩ := hz1
                    exact ⟨n, h1, h2.le⟩
                  classical
                  obtain ⟨hT1, hT2⟩ := Nat.find_spec hd
                  have hmin := fun l (hl : l < Nat.find hd) => Nat.find_min hd hl
                  generalize Nat.find hd = T at hT1 hT2 hmin
                  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
                  have hz3 : zbar z T < 0 := lt_of_le_of_ne hT2 (hz2 T (by omega))
                  have hin : ∀ j, j < T → F j z = z j := by
                    intro j hj
                    have : z ∈ V j := by
                      rw [Vmem]
                      intro n h1 h2
                      by_contra hcc
                      exact hmin n (by omega) ⟨h1, not_lt.1 hcc⟩
                    rw [hF]
                    simp [this]
                  have hout : ∀ j, T ≤ j → F j z = 0 := by
                    intro j hj
                    have : z ∉ V j := by
                      rw [Vmem]
                      intro h
                      exact absurd (h T hT1 hj) (not_lt.2 hT2)
                    rw [hF]
                    simp [this]
                  refine ⟨∑ j ∈ Finset.range T, F j z, ?_, hasSum_sum_of_ne_finset_zero fun j hj => hout j (by simpa using hj)⟩
                  rw [Finset.sum_congr rfl fun j hj => hin j (Finset.mem_range.1 hj)]
                  unfold zbar at hz3
                  rw [div_lt_iff₀ hT0, zero_mul] at hz3
                  exact hz3
                have F5 : AEStronglyMeasurable (fun z => ∑' j, F j z) stdNormalSeq := by
                  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (N : ℕ) z => ∑ j ∈ Finset.range N, F j z)
                    (fun N => (Finset.measurable_sum _ fun j _ => Fm j).aestronglyMeasurable) ?_
                  filter_upwards [F4] with z hz
                  obtain ⟨a, _, ha⟩ := hz
                  rw [ha.tsum_eq]
                  exact ha.tendsto_sum_nat
                have F6 : Integrable (fun z => ∑' j, F j z) stdNormalSeq := by
                  refine ⟨F5, ?_⟩
                  unfold HasFiniteIntegral
                  have h1 : ∫⁻ z, ∑' j, ‖F j z‖ₑ ∂stdNormalSeq ≠ ⊤ := by
                    rw [lintegral_tsum fun j => (Fm j).enorm.aemeasurable]
                    exact F2
                  refine lt_of_le_of_lt (lintegral_mono fun z => ?_) h1.lt_top
                  exact enorm_tsum_le_tsum_enorm
                have F7 : ∫ z, -(∑' j, F j z) ∂stdNormalSeq = 0 := by
                  rw [integral_neg, F3, neg_zero]
                have F8 := (integral_eq_zero_iff_of_nonneg_ae (by
                  filter_upwards [F4] with z hz
                  obtain ⟨a, ha0, ha⟩ := hz
                  show (0 : ℝ) ≤ -(∑' j, F j z)
                  rw [ha.tsum_eq]
                  linarith) F6.neg).1 F7
                obtain ⟨z, hz1, hz2⟩ := (F4.and F8).exists
                obtain ⟨a, ha0, ha⟩ := hz1
                simp only [Pi.neg_apply, Pi.zero_apply, ha.tsum_eq] at hz2
                linarith
              exact ⟨Cfin, recur, Cinf, Ccont⟩
            obtain ⟨Cfin, recur, Cinf, Ccont⟩ := std_facts
            obtain ⟨sd, hsd, hsd2⟩ : ∃ sd : ℕ → ℝ, (∀ i, 0 < sd i) ∧ ∀ i, (v i : ℝ) = sd i ^ 2 :=
              ⟨fun i => Real.sqrt (v i), fun i => Real.sqrt_pos.2 (by exact_mod_cast hv i),
                fun i => (Real.sq_sqrt (v i).coe_nonneg).symm⟩
            have gs : ∀ i n, P.map (∑ j ∈ Finset.range n, X i j) = gaussianReal (n * μ i) (n * v i) := by
              intro i n
              have hind : iIndepFun (fun j => X i j) P :=
                hX.indep.precomp (g := fun j => (i, j)) (fun a b h => (Prod.mk.inj h).2)
              induction n with
              | zero =>
                simp only [Finset.range_zero, Finset.sum_empty]
                have : (0 : Ω → ℝ) = fun _ => 0 := rfl
                rw [this, Measure.map_const]
                simp
              | succ n ih =>
                rw [Finset.sum_range_succ]
                have := gaussianReal_add_gaussianReal_of_indepFun
                  (hind.indepFun_sum_range_succ (fun j => hX.meas i j) n) ih (hX.law i n)
                rw [this]
                congr 1
                · push_cast; ring
                · push_cast; ring
            have zmeas : ∀ i, Measurable (fun ω (j : ℕ) => (X i j ω - μ i) / sd i) := by
              intro i
              exact measurable_pi_lambda _ fun j => ((hX.meas i j).sub_const _).div_const _
            have zlaw : ∀ i, P.map (fun ω (j : ℕ) => (X i j ω - μ i) / sd i) = stdNormalSeq := by
              intro i
              have hind : iIndepFun (fun j => X i j) P :=
                hX.indep.precomp (g := fun j => (i, j)) (fun a b h => (Prod.mk.inj h).2)
              have hind2 := hind.comp (fun _ y => (y - μ i) / sd i) (fun _ => by fun_prop)
              have hm : ∀ j, Measurable ((fun y : ℝ => (y - μ i) / sd i) ∘ X i j) := fun j =>
                ((hX.meas i j).sub_const _).div_const _
              have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).1 hind2
              have h2 : ∀ j, P.map ((fun y : ℝ => (y - μ i) / sd i) ∘ X i j) = gaussianReal 0 1 := by
                intro j
                rw [← Measure.map_map (by fun_prop) (hX.meas i j), hX.law i j]
                have h3 : (fun y : ℝ => (y - μ i) / sd i) = (fun y => y / sd i) ∘ (fun y => y - μ i) := rfl
                rw [h3, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
                  gaussianReal_map_div_const]
                congr 1
                · simp
                · apply NNReal.eq
                  push_cast
                  rw [hsd2 i]
                  simp [(hsd i).ne']
              simp only [h2] at h1
              exact h1
            have zindep : ∀ i i', i ≠ i' → IndepFun (fun ω (j : ℕ) => (X i j ω - μ i) / sd i)
                (fun ω (j : ℕ) => (X i' j ω - μ i') / sd i') P := by
              intro i i' hii
              have key : IndepFun (fun ω (j : ℕ) => X i j ω) (fun ω (j : ℕ) => X i' j ω) P := by
                rw [IndepFun_iff_Indep]
                have h0 := indep_iSup_of_disjoint (fun p : ℕ × ℕ => (hX.meas p.1 p.2).comap_le)
                  hX.indep.iIndep (S := {p | p.1 = i}) (T := {p | p.1 = i'})
                  (Set.disjoint_left.2 fun p hp hp' => hii (hp.symm.trans hp'))
                have hle' : ∀ a, MeasurableSpace.comap (fun ω (j : ℕ) => X a j ω) MeasurableSpace.pi ≤
                    ⨆ p ∈ {p : ℕ × ℕ | p.1 = a}, MeasurableSpace.comap (X p.1 p.2) inferInstance := by
                  intro a
                  unfold MeasurableSpace.pi
                  rw [MeasurableSpace.comap_iSup]
                  refine iSup_le fun j => ?_
                  rw [MeasurableSpace.comap_comp]
                  exact le_iSup₂_of_le (a, j) rfl le_rfl
                exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h0 (hle' i')) (hle' i)
              have hg : ∀ a, Measurable (fun (y : ℕ → ℝ) (j : ℕ) => (y j - μ a) / sd a) := fun a => by fun_prop
              exact key.comp (hg i) (hg i')
            have zrm : ∀ i n ω, 1 ≤ n → zbar (fun j => (X i j ω - μ i) / sd i) n =
                (runMean (fun i j => X i j ω) i n - μ i) / sd i := by
              intro i n ω hn
              unfold zbar runMean
              have hn' : (n : ℝ) ≠ 0 := by positivity
              have hsi := (hsd i).ne'
              rw [← Finset.sum_div, Finset.sum_sub_distrib]
              simp
              field_simp
            have Dpos : ∀ x y : ℝ, x < y → stdNormalSeq {z | x ≤ zbar z n0 ∧ zbar z n0 < y} ≠ 0 := by
              intro x y hxy h0
              have hms : MeasurableSet {z : ℕ → ℝ | x ≤ zbar z n0 ∧ zbar z n0 < y} :=
                (measurableSet_le measurable_const (zb_meas n0)).inter
                  (measurableSet_lt (zb_meas n0) measurable_const)
              rw [← zlaw 1, Measure.map_apply (zmeas 1) hms] at h0
              have hn' : (0 : ℝ) < n0 := by positivity
              have h1 : (fun ω (j : ℕ) => (X 1 j ω - μ 1) / sd 1) ⁻¹' {z : ℕ → ℝ | x ≤ zbar z n0 ∧ zbar z n0 < y}
                  = (∑ j ∈ Finset.range n0, X 1 j) ⁻¹' (Set.Ico (n0 * (μ 1 + sd 1 * x)) (n0 * (μ 1 + sd 1 * y))) := by
                ext ω
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico, zrm 1 n0 ω hn0]
                unfold runMean
                rw [le_div_iff₀ (hsd 1), div_lt_iff₀ (hsd 1), Finset.sum_apply]
                refine and_congr ?_ ?_
                · rw [le_sub_iff_add_le, le_div_iff₀ hn']
                  constructor <;> intro h <;> linarith
                · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
                  constructor <;> intro h <;> linarith
              have hms2 : Measurable (∑ j ∈ Finset.range n0, X 1 j) := by
                have h3 : (∑ j ∈ Finset.range n0, X 1 j) = fun ω => ∑ j ∈ Finset.range n0, X 1 j ω := by
                  funext ω; rw [Finset.sum_apply]
                rw [h3]
                exact Finset.measurable_sum _ fun j _ => hX.meas 1 j
              rw [h1, ← Measure.map_apply hms2 measurableSet_Ico, gs 1 n0] at h0
              have hvn : (n0 : ℝ≥0) * v 1 ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : n0 ≠ 0)) (hv 1).ne'
              have h2 := gaussianReal_absolutelyContinuous' (n0 * μ 1) hvn h0
              rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at h2
              have : (n0 : ℝ) * (μ 1 + sd 1 * x) < n0 * (μ 1 + sd 1 * y) := by
                apply mul_lt_mul_of_pos_left _ hn'
                have := mul_lt_mul_of_pos_left hxy (hsd 1)
                linarith
              linarith
            have C_strict : ∀ x y : ℝ, x < y → Cn0 y n0 ≠ ⊤ → Cn0 y n0 < Cn0 x n0 := by
              intro x y hxy hfin
              have hms : MeasurableSet {z : ℕ → ℝ | x ≤ zbar z n0 ∧ zbar z n0 < y} :=
                (measurableSet_le measurable_const (zb_meas n0)).inter
                  (measurableSet_lt (zb_meas n0) measurable_const)
              have h1 : Cn0 y n0 + stdNormalSeq {z | x ≤ zbar z n0 ∧ zbar z n0 < y} ≤ Cn0 x n0 := by
                have h2 := lintegral_indicator_one (μ := stdNormalSeq) hms
                rw [← h2]
                unfold Cn0
                rw [← lintegral_add_left (c_meas y)]
                refine lintegral_mono fun z => ?_
                by_cases hz : z ∈ {z : ℕ → ℝ | x ≤ zbar z n0 ∧ zbar z n0 < y}
                · simp only [Set.indicator_of_mem hz, Pi.one_apply]
                  have h3 := c_le y z n0 le_rfl hz.2
                  have h4 := c_ge x z (n0 + 1) (fun n hn hn' => by
                    have : n = n0 := by omega
                    rw [this]; exact hz.1)
                  calc ((crossTime y n0 z : ℕ∞) : ℝ≥0∞) + 1 ≤ (((n0 : ℕ∞)) : ℝ≥0∞) + 1 :=
                        add_le_add_left (ENat.toENNReal_le.2 h3) 1
                    _ = (((n0 + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := by simp
                    _ ≤ _ := ENat.toENNReal_le.2 h4
                · simp only [Set.indicator_of_notMem hz, add_zero]
                  exact ENat.toENNReal_le.2 (c_anti x y z hxy.le)
              exact (ENNReal.lt_add_right hfin (Dpos x y hxy)).trans_le h1
            have slln : ∀ f : (ℕ → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ z, f z ∂stdNormalSeq ≠ ⊤ →
                (∀ᵐ ω ∂P, Tendsto (fun K : ℕ => (∑ i ∈ Finset.range K,
                  (f (fun j => (X (i+1) j ω - μ (i+1)) / sd (i+1))).toReal) / (K : ℝ)) atTop
                  (𝓝 (∫⁻ z, f z ∂stdNormalSeq).toReal)) ∧
                (∀ᵐ ω ∂P, ∀ i, f (fun j => (X i j ω - μ i) / sd i) ≠ ⊤) := by
              intro f hf hfin
              have hl : ∀ i, ∫⁻ ω, f (fun j => (X i j ω - μ i) / sd i) ∂P = ∫⁻ z, f z ∂stdNormalSeq := by
                intro i
                rw [← zlaw i, lintegral_map hf (zmeas i)]
              have hlt : ∀ i, ∀ᵐ ω ∂P, f (fun j => (X i j ω - μ i) / sd i) < ⊤ := by
                intro i
                exact ae_lt_top (hf.comp (zmeas i)) (by rw [hl i]; exact hfin)
              constructor
              · have h := strong_law_ae_real (μ := P)
                  (fun i ω => (f (fun j => (X (i+1) j ω - μ (i+1)) / sd (i+1))).toReal)
                  (integrable_toReal_of_lintegral_ne_top (hf.comp (zmeas _)).aemeasurable
                    (by exact (hl _).trans_ne hfin))
                  (fun i i' hii => by
                    have := (zindep (i+1) (i'+1) (by omega)).comp hf.ennreal_toReal hf.ennreal_toReal
                    exact this)
                  (fun i => by
                    have h1 : IdentDistrib (fun ω (j : ℕ) => (X (i+1) j ω - μ (i+1)) / sd (i+1))
                        (fun ω (j : ℕ) => (X (0+1) j ω - μ (0+1)) / sd (0+1)) P P :=
                      ⟨(zmeas _).aemeasurable, (zmeas _).aemeasurable, by rw [zlaw, zlaw]⟩
                    exact h1.comp hf.ennreal_toReal)
                have h2 : ∫ ω, (f (fun j => (X (0+1) j ω - μ (0+1)) / sd (0+1))).toReal ∂P =
                    (∫⁻ z, f z ∂stdNormalSeq).toReal := by
                  have h3 := integral_toReal (hf.comp (zmeas (0+1))).aemeasurable (hlt (0+1))
                  exact h3.trans (congrArg _ (hl (0+1)))
                rw [h2] at h
                exact h
              · rw [ae_all_iff]
                exact fun i => (hlt i).mono fun ω h => h.ne
            have trunc : ∀ x : ℝ, ∀ c : ℝ≥0∞, c < Cn0 x n0 → ∃ M : ℕ, c < ∫⁻ z,
                min ((crossTime x n0 z : ℕ∞) : ℝ≥0∞) (M : ℝ≥0∞) ∂stdNormalSeq := by
              intro x c hc
              have h1 : Cn0 x n0 = ⨆ M : ℕ, ∫⁻ z,
                  min ((crossTime x n0 z : ℕ∞) : ℝ≥0∞) (M : ℝ≥0∞) ∂stdNormalSeq := by
                rw [← lintegral_iSup (fun M => (c_meas x).min measurable_const)
                  (fun M M' h z => min_le_min le_rfl (by exact_mod_cast h))]
                unfold Cn0
                congr 1
                funext z
                rw [← inf_iSup_eq, ENNReal.iSup_natCast]
                simp
              rw [h1, lt_iSup_iff] at hc
              exact hc
            have C_ge : ∀ x, (n0 : ℝ≥0∞) ≤ Cn0 x n0 := by
              intro x
              have h1 : ∫⁻ _z, (n0 : ℝ≥0∞) ∂stdNormalSeq = n0 := by simp
              rw [← h1]
              unfold Cn0
              refine lintegral_mono fun z => ?_
              have := c_ge x z n0 (fun n h1 h2 => by omega)
              have h2 := ENat.toENNReal_le.2 this
              simpa using h2
            have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => runMean (fun i j => X i j ω) 0 n) atTop (𝓝 (μ 0)) := by
              have hind : iIndepFun (fun j => X 0 j) P :=
                hX.indep.precomp (g := fun j => (0, j)) (fun a b h => (Prod.mk.inj h).2)
              have hid : ∀ j, IdentDistrib (X 0 j) (X 0 0) P P := fun j =>
                ⟨(hX.meas 0 j).aemeasurable, (hX.meas 0 0).aemeasurable, by rw [hX.law, hX.law]⟩
              have hint : Integrable (X 0 0) P := by
                have h1 : Integrable (fun y : ℝ => y) (P.map (X 0 0)) := by
                  rw [hX.law]
                  exact (memLp_id_gaussianReal 1).integrable le_rfl
                exact h1.comp_measurable (hX.meas 0 0)
              have h := strong_law_ae_real (X 0) hint (fun i j hij => hind.indepFun hij) hid
              have hmean : ∫ ω, X 0 0 ω ∂P = μ 0 := by
                have h1 : ∫ y, y ∂(P.map (X 0 0)) = ∫ ω, X 0 0 ω ∂P :=
                  integral_map (hX.meas 0 0).aemeasurable aestronglyMeasurable_id
                rw [← h1, hX.law, integral_id_gaussianReal]
              rw [hmean] at h
              exact h
            have hmeas : ∀ k B : ℕ, MeasurableSet {ω | efgSelect k n0 B (fun i j => X i j ω) = 0} := by
              intro k B
              have rmm : ∀ (i : ℕ) (s : Ω → ℕ), Measurable s →
                  Measurable (fun ω => runMean (fun i j => X i j ω) i (s ω)) := by
                intro i s hs
                have h1 : Measurable (fun p : Ω × ℕ => runMean (fun i j => X i j p.1) i p.2) := by
                  refine measurable_from_prod_countable_left fun n => ?_
                  show Measurable fun ω => (∑ j ∈ Finset.range n, X i j ω) / (n : ℝ)
                  exact (Finset.measurable_sum _ fun j _ => hX.meas i j).div_const _
                exact h1.comp (measurable_id.prodMk hs)
              have lm : ∀ (s : Ω → ℕ → ℕ), (∀ i, Measurable fun ω => s ω i) →
                  Measurable (fun ω => leader k (fun i j => X i j ω) (s ω)) := by
                intro s hs
                rcases Nat.eq_zero_or_pos k with hk | hk
                · have : (fun ω => leader k (fun i j => X i j ω) (s ω)) = fun _ => 0 := by
                    funext ω
                    unfold leader
                    rw [dif_neg (by omega)]
                  rw [this]; exact measurable_const
                · refine measurable_to_countable' fun i => ?_
                  have : (fun ω => leader k (fun i j => X i j ω) (s ω)) ⁻¹' {i} =
                      {ω : Ω | i < k} ∩ ((⋂ j, ⋂ (_ : j < k), {ω | runMean (fun i j => X i j ω) j (s ω j) ≤
                          runMean (fun i j => X i j ω) i (s ω i)}) ∩
                        (⋂ j, ⋂ (_ : j < i), {ω | runMean (fun i j => X i j ω) j (s ω j) <
                          runMean (fun i j => X i j ω) i (s ω i)})) := by
                    ext ω
                    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_inter_iff,
                      Set.mem_iInter]
                    obtain ⟨l1, l2, l3⟩ := lead k (fun i j => X i j ω) (s ω) hk
                    constructor
                    · rintro rfl
                      exact ⟨l1, l2, l3⟩
                    · rintro ⟨r1, r2, r3⟩
                      rcases lt_trichotomy (leader k (fun i j => X i j ω) (s ω)) i with h | h | h
                      · exact absurd (r3 _ h) (not_lt.2 (l2 i r1))
                      · exact h
                      · exact absurd (l3 _ h) (not_lt.2 (r2 _ l1))
                  rw [this]
                  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
                  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
                      measurableSet_le (rmm j _ (hs j)) (rmm i _ (hs i))
                  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
                      measurableSet_lt (rmm j _ (hs j)) (rmm i _ (hs i))
              have sm : ∀ m i, Measurable (fun ω => efgSizes k n0 (fun i j => X i j ω) m i) := by
                intro m
                induction m with
                | zero => intro i; simp only [sz_zero]; exact measurable_const
                | succ m ih =>
                  intro i
                  simp only [sz_succ, Function.update_apply]
                  have hl := lm (fun ω => efgSizes k n0 (fun i j => X i j ω) m) ih
                  have : (fun ω => if i = leader k (fun i j => X i j ω) (efgSizes k n0 (fun i j => X i j ω) m)
                      then efgSizes k n0 (fun i j => X i j ω) m
                        (leader k (fun i j => X i j ω) (efgSizes k n0 (fun i j => X i j ω) m)) + 1
                      else efgSizes k n0 (fun i j => X i j ω) m i) =
                      (fun ω => if i = leader k (fun i j => X i j ω) (efgSizes k n0 (fun i j => X i j ω) m)
                      then efgSizes k n0 (fun i j => X i j ω) m i + 1
                      else efgSizes k n0 (fun i j => X i j ω) m i) := by
                    funext ω
                    split_ifs with h
                    · rw [← h]
                    · rfl
                  rw [this]
                  exact Measurable.ite (measurableSet_eq_fun measurable_const hl)
                    ((ih i).add_const 1) (ih i)
              unfold efgSelect
              exact (lm _ (sm (B - n0 * k))) (measurableSet_singleton 0)
            have thm3 : ∀ σb : ℝ, 0 < σb → (∀ i, (v i : ℝ) ≤ σb ^ 2) →
                Cn0 (γ / σb) n0 < ENNReal.ofReal ((n0 : ℝ) + ng) →
                (∃ γ0 ∈ Set.Ioo 0 γ, Cn0 ((γ - γ0) / σb) n0 = ENNReal.ofReal ((n0 : ℝ) + ng)) ∧
                ∀ γ0 ∈ Set.Ioo 0 γ, Cn0 ((γ - γ0) / σb) n0 = ENNReal.ofReal ((n0 : ℝ) + ng) →
                  P {ω | AboveFrom (runMean (fun i j => X i j ω) 0) n0 (μ 0 - γ0)} ≤
                    Filter.liminf (fun k : ℕ => pcs P X k n0 ⌊((n0 : ℝ) + ng) * k⌋₊) Filter.atTop := by
              intro σb hσb hvb hngb
              constructor
              · obtain ⟨x1, hx1, hx1c⟩ := Cinf (ENNReal.ofReal ((n0 : ℝ) + ng)) ENNReal.ofReal_ne_top
                have hxle : x1 ≤ γ / σb := by
                  by_contra hcc
                  push Not at hcc
                  have := C_anti _ _ hcc.le
                  exact absurd (hx1c.trans_le this) (not_lt.2 hngb.le)
                obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc' (f := fun x => Cn0 x n0) hxle
                  (fun y hy => (Ccont y (by linarith [hy.1])).continuousWithinAt) ⟨hngb.le, hx1c.le⟩
                simp only at hxc
                have hxlt : x < γ / σb := by
                  refine lt_of_le_of_ne hx.2 fun h => ?_
                  rw [h] at hxc
                  exact hngb.ne hxc
                rw [lt_div_iff₀ hσb] at hxlt
                have hxp : 0 < x := by linarith [hx.1]
                refine ⟨γ - σb * x, ⟨by nlinarith, by nlinarith⟩, ?_⟩
                rw [← hxc]
                congr 1
                field_simp
                try ring
              · intro γ0 hγ0 hC
                have hfin0 : Cn0 ((γ - γ0) / σb) n0 ≠ ⊤ := by rw [hC]; exact ENNReal.ofReal_ne_top
                obtain ⟨c, hcdef⟩ : ∃ c, c = (n0 : ℝ) + ng := ⟨_, rfl⟩
                rw [← hcdef] at hC ⊢
                have hcn : (n0 : ℝ) ≤ c := by
                  have h1 := C_ge ((γ - γ0) / σb)
                  rw [hC] at h1
                  have h2 : (n0 : ℝ≥0∞) = ENNReal.ofReal (n0 : ℝ) := by simp
                  rw [h2] at h1
                  have hn0' : (0:ℝ) < n0 := by positivity
                  exact (ENNReal.ofReal_le_ofReal_iff'.1 h1).resolve_right (by linarith)
                have hn0r : (1:ℝ) ≤ n0 := by exact_mod_cast hn0
                have hc0 : 0 ≤ c := by linarith
                obtain ⟨b0, hb0⟩ : ∃ b0, b0 = μ 0 - γ0 := ⟨_, rfl⟩
                rw [← hb0]
                have hlev : ∀ (δ : ℝ) i, 0 < δ → 1 ≤ i → ∀ r, b0 + δ < r →
                    (γ - γ0) / σb + δ / σb ≤ (r - μ i) / sd i := by
                  intro δ i hδ hi r hr
                  have h1 := hgap i hi
                  have h2 : sd i ≤ σb := by
                    have := hvb i
                    rw [hsd2 i] at this
                    exact (sq_le_sq₀ (hsd i).le hσb.le).1 this
                  rw [← add_div]
                  have h3 : 0 < γ - γ0 := by linarith [hγ0.2]
                  refine (div_le_div_of_nonneg_left (by linarith) (hsd i) h2).trans ?_
                  exact div_le_div_of_nonneg_right (by linarith) (hsd i).le
                have hev : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ T, n0 ≤ T →
                    (∀ l, n0 ≤ l → runMean (fun i j => X i j ω) 0 T ≤ runMean (fun i j => X i j ω) 0 l) →
                    (∀ l, n0 ≤ l → b0 + δ < runMean (fun i j => X i j ω) 0 l) →
                    ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0 := by
                  intro δ hδ
                  have hx2 : Cn0 ((γ - γ0) / σb + δ / σb) n0 < Cn0 ((γ - γ0) / σb) n0 := by
                    have : 0 < δ / σb := div_pos hδ hσb
                    refine C_strict _ _ (by linarith) ?_
                    exact ne_top_of_le_ne_top hfin0 (C_anti _ _ (by linarith))
                  have hf2fin : ∫⁻ z, ((crossTime ((γ - γ0) / σb + δ / σb) n0 z : ℕ∞) : ℝ≥0∞)
                      ∂stdNormalSeq ≠ ⊤ := hx2.ne_top
                  have hm2 : (∫⁻ z, ((crossTime ((γ - γ0) / σb + δ / σb) n0 z : ℕ∞) : ℝ≥0∞)
                      ∂stdNormalSeq).toReal < c := by
                    rw [hC] at hx2
                    exact ENNReal.toReal_lt_of_lt_ofReal hx2
                  obtain ⟨A2, A3⟩ := slln _ (c_meas ((γ - γ0) / σb + δ / σb)) hf2fin
                  generalize hm2' : (∫⁻ z, ((crossTime ((γ - γ0) / σb + δ / σb) n0 z : ℕ∞) : ℝ≥0∞)
                      ∂stdNormalSeq).toReal = m2 at hm2 A2
                  filter_upwards [A2, A3] with ω hω2 hω3 T hT hT1 hT2
                  have e2 := hω2.eventually_lt_const (show m2 < (c + m2) / 2 by linarith)
                  have e4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((T + 1) / ((c - m2) / 2))
                  have e5 := eventually_gt_atTop (0 : ℕ)
                  have e := e2.and (e4.and e5)
                  have e' := (tendsto_sub_atTop_nat 1).eventually e
                  filter_upwards [e', eventually_ge_atTop 1] with k hk hk1
                  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
                  simp only [Nat.add_sub_cancel] at hk
                  obtain ⟨h2, h4, h5⟩ := hk
                  have hK : (0 : ℝ) < K := by exact_mod_cast h5
                  rw [div_lt_iff₀ hK] at h2
                  rw [div_lt_iff₀ (by linarith)] at h4
                  have hB : n0 * (K + 1) ≤ ⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ := by
                    apply Nat.le_floor
                    push_cast
                    exact mul_le_mul_of_nonneg_right hcn (by positivity)
                  have hB2 : c * (K + 1) < ((⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) + 1 := by
                    have := Nat.lt_floor_add_one (c * ((K + 1 : ℕ) : ℝ))
                    push_cast at this ⊢
                    exact this
                  by_contra hsel
                  unfold efgSelect at hsel
                  have hk0 : 0 < K + 1 := by omega
                  have hs := sz_sum (K + 1) (fun i j => X i j ω) (⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ - n0 * (K + 1)) hk0
                  rw [Nat.add_sub_cancel' hB] at hs
                  have hi2 := inv2 (K + 1) (fun i j => X i j ω) (⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ - n0 * (K + 1)) hk0
                  have hi4 := inv4 (K + 1) (fun i j => X i j ω) T hk0 hT hT1 (⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ - n0 * (K + 1))
                  have hge := sz_ge (K + 1) (fun i j => X i j ω) (⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ - n0 * (K + 1)) 0
                  generalize efgSizes (K + 1) n0 (fun i j => X i j ω) (⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ - n0 * (K + 1)) = s
                    at hsel hs hi2 hi4 hge
                  obtain ⟨l1, l2, l3⟩ := lead (K + 1) (fun i j => X i j ω) s hk0
                  have hs0 : s 0 ≤ T := by
                    by_contra hcc
                    push Not at hcc
                    have q1 := hi4 hcc _ (by omega) l1
                    have q2 := l3 0 (by omega)
                    have q3 := hT1 _ hge
                    linarith
                  rw [Finset.sum_range_succ'] at hs
                  have hs' : (∑ i ∈ Finset.range K, (s (i + 1) : ℝ)) + s 0 =
                      ((⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
                    rw [← hs]; push_cast; ring
                  have hle2 : ∀ i ∈ Finset.range K, (s (i + 1) : ℝ) ≤ ((crossTime ((γ - γ0) / σb + δ / σb) n0
                      (fun j => (X (i+1) j ω - μ (i+1)) / sd (i+1)) : ℕ∞) : ℝ≥0∞).toReal := by
                    intro i hi
                    have h6 := c_ge ((γ - γ0) / σb + δ / σb) (fun j => (X (i+1) j ω - μ (i+1)) / sd (i+1)) (s (i+1)) (by
                      intro n hn hn'
                      rw [zrm (i+1) n ω (by omega)]
                      obtain ⟨l, r1, _, r3⟩ := hi2 (i+1) (by omega) n hn hn'
                      exact hlev δ (i+1) hδ (by omega) _ ((hT2 l r1).trans r3))
                    have h8 := ENNReal.toReal_mono (hω3 (i+1)) (ENat.toENNReal_le.2 h6)
                    simpa using h8
                  have h10 := Finset.sum_le_sum hle2
                  have h11 : (s 0 : ℝ) ≤ T := by exact_mod_cast hs0
                  linarith only [h2, h10, hs', hB2, h4, h11, hc0]
                have hTex : ∀ᵐ ω ∂P, ∃ T, n0 ≤ T ∧ ∀ l, n0 ≤ l →
                    runMean (fun i j => X i j ω) 0 T ≤ runMean (fun i j => X i j ω) 0 l := by
                  have h0 : ∀ᵐ ω ∂P, ∃ n, n0 ≤ n ∧ zbar (fun j => (X 0 j ω - μ 0) / sd 0) n < 0 := by
                    rw [← zlaw 0] at recur
                    exact ae_of_ae_map (zmeas 0).aemeasurable recur
                  filter_upwards [h0, hlim] with ω h1 h2
                  obtain ⟨n, hn, hn2⟩ := h1
                  rw [zrm 0 n ω (by omega), div_lt_iff₀ (hsd 0)] at hn2
                  have g1 := h2.eventually_const_lt (show runMean (fun i j => X i j ω) 0 n < μ 0 by linarith)
                  obtain ⟨N, hN⟩ := eventually_atTop.1 g1
                  obtain ⟨T, hT, hTmin⟩ := Finset.exists_min_image (Finset.Icc n0 (max N n))
                    (fun l => runMean (fun i j => X i j ω) 0 l) ⟨n, Finset.mem_Icc.2 ⟨hn, le_max_right _ _⟩⟩
                  refine ⟨T, (Finset.mem_Icc.1 hT).1, fun l hl => ?_⟩
                  by_cases hlN : l ≤ max N n
                  · exact hTmin l (Finset.mem_Icc.2 ⟨hl, hlN⟩)
                  · have h3 := hTmin n (Finset.mem_Icc.2 ⟨hn, le_max_right _ _⟩)
                    have h4 := hN l (by omega)
                    exact h3.trans h4.le
                have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ T, n0 ≤ T →
                    (∀ l, n0 ≤ l → runMean (fun i j => X i j ω) 0 T ≤ runMean (fun i j => X i j ω) 0 l) →
                    (∀ l, n0 ≤ l → b0 + 1 / ((m : ℝ) + 1) < runMean (fun i j => X i j ω) 0 l) →
                    ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0 := by
                  rw [ae_all_iff]
                  exact fun m => hev _ (by positivity)
                have main : ∀ᵐ ω ∂P, AboveFrom (runMean (fun i j => X i j ω) 0) n0 b0 →
                    ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0 := by
                  filter_upwards [hTex, hall] with ω h1 h2 hA
                  obtain ⟨T, hT, hTm⟩ := h1
                  have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
                    tendsto_one_div_add_atTop_nhds_zero_nat
                  obtain ⟨m, hm⟩ := (h0.eventually_lt_const (sub_pos.2 hA.2)).exists
                  refine h2 m T hT hTm fun l hl => ?_
                  have h3 := ciInf_le hA.1 (l - n0)
                  simp only [Nat.add_sub_cancel' hl] at h3
                  linarith
                have hFm : MeasurableSet {ω | ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0} := by
                  have : {ω | ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0} =
                      ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), {ω | efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0} := by
                    ext ω
                    simp only [Set.mem_ofPred_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
                  rw [this]
                  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
                    hmeas k _
                have h1 : ∀ k : ℕ, pcs P X k n0 ⌊c * k⌋₊ = ∫⁻ ω,
                    ({ω | efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0}.indicator (1 : Ω → ℝ≥0∞)) ω ∂P := by
                  intro k
                  rw [lintegral_indicator_one (hmeas _ _)]
                  rfl
                simp only [h1]
                refine le_trans ?_ (lintegral_liminf_le (fun k => measurable_one.indicator (hmeas _ _)))
                refine (measure_mono_ae (show {ω | AboveFrom (runMean (fun i j => X i j ω) 0) n0 b0} ≤ᵐ[P]
                  {ω | ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0} from main)).trans ?_
                rw [← lintegral_indicator_one hFm]
                refine lintegral_mono fun ω => ?_
                by_cases hω : ω ∈ {ω | ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0}
                · rw [Set.indicator_of_mem hω]
                  refine le_liminf_of_le (by isBoundedDefault) ?_
                  filter_upwards [hω] with k hk
                  rw [Set.indicator_of_mem (by exact hk)]
                · rw [Set.indicator_of_notMem hω]
                  exact zero_le
            refine ⟨thm3 σbar hσbar hvar hng, ?_⟩
            intro σ hσ hμ hvσ
            have hsdσ : ∀ i, sd i = σ := by
              intro i
              have h1 := hvσ i
              rw [hsd2 i] at h1
              exact (sq_eq_sq₀ (hsd i).le hσ.le).1 h1
            simp only [hsdσ] at slln zrm
            have hle : σ ≤ σbar := by
              have := hvar 0
              rw [hvσ 0] at this
              exact (sq_le_sq₀ hσ.le hσbar.le).1 this
            have hng' : Cn0 (γ / σ) n0 < ENNReal.ofReal ((n0 : ℝ) + ng) :=
              (C_anti _ _ (div_le_div_of_nonneg_left hγ.le hσ hle)).trans_lt hng
            obtain ⟨hex, hlow⟩ := thm3 σ hσ (fun i => (hvσ i).le) hng'
            refine ⟨hex, fun γ0 hγ0 hC => ?_⟩
            have hfin0 : Cn0 ((γ - γ0) / σ) n0 ≠ ⊤ := by rw [hC]; exact ENNReal.ofReal_ne_top
            obtain ⟨c, hcdef⟩ : ∃ c, c = (n0 : ℝ) + ng := ⟨_, rfl⟩
            rw [← hcdef] at hC ⊢
            have hcn : (n0 : ℝ) ≤ c := by
              have h1 := C_ge ((γ - γ0) / σ)
              rw [hC] at h1
              have h2 : (n0 : ℝ≥0∞) = ENNReal.ofReal (n0 : ℝ) := by simp
              rw [h2] at h1
              have hn0' : (0:ℝ) < n0 := by positivity
              exact (ENNReal.ofReal_le_ofReal_iff'.1 h1).resolve_right (by linarith)
            have hn0r : (1:ℝ) ≤ n0 := by exact_mod_cast hn0
            have hc0 : 0 ≤ c := by linarith
            obtain ⟨b0, hb0⟩ : ∃ b0, b0 = μ 0 - γ0 := ⟨_, rfl⟩
            rw [← hb0]
            have hthr : ∀ (δ : ℝ) i, 1 ≤ i → μ i + σ * ((γ - γ0) / σ + δ / σ) = b0 + δ := by
              intro δ i hi
              rw [hμ i hi, hb0]
              field_simp
              ring
            have ev : ∀ δ : ℝ, 0 < δ → ∀ᵐ ω ∂P, ∀ T, n0 ≤ T →
                runMean (fun i j => X i j ω) 0 T < b0 - δ →
                (∀ l, n0 ≤ l → l < T → b0 + δ < runMean (fun i j => X i j ω) 0 l) →
                ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) ≠ 0 := by
              intro δ hδ
              have hx1 : Cn0 ((γ - γ0) / σ) n0 < Cn0 ((γ - γ0) / σ + (-δ) / σ) n0 := by
                refine C_strict _ _ ?_ hfin0
                have : (-δ) / σ < 0 := div_neg_of_neg_of_pos (by linarith) hσ
                linarith
              have hx2 : Cn0 ((γ - γ0) / σ + δ / σ) n0 < Cn0 ((γ - γ0) / σ) n0 := by
                have : 0 < δ / σ := div_pos hδ hσ
                refine C_strict _ _ (by linarith) ?_
                exact ne_top_of_le_ne_top hfin0 (C_anti _ _ (by linarith))
              obtain ⟨M, hM⟩ := trunc _ _ hx1
              have hf1fin : ∫⁻ z, min ((crossTime ((γ - γ0) / σ + (-δ) / σ) n0 z : ℕ∞) : ℝ≥0∞) (M : ℝ≥0∞)
                  ∂stdNormalSeq ≠ ⊤ := by
                have h1 : ∫⁻ _z, (M : ℝ≥0∞) ∂stdNormalSeq = M := by simp
                refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z => min_le_right _ _)
                rw [h1]; exact ENNReal.natCast_ne_top M
              have hf2fin : ∫⁻ z, ((crossTime ((γ - γ0) / σ + δ / σ) n0 z : ℕ∞) : ℝ≥0∞)
                  ∂stdNormalSeq ≠ ⊤ := hx2.ne_top
              have hm1 : c < (∫⁻ z, min ((crossTime ((γ - γ0) / σ + (-δ) / σ) n0 z : ℕ∞) : ℝ≥0∞) (M : ℝ≥0∞)
                  ∂stdNormalSeq).toReal := by
                rw [hC] at hM
                exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 hf1fin).1 hM
              have hm2 : (∫⁻ z, ((crossTime ((γ - γ0) / σ + δ / σ) n0 z : ℕ∞) : ℝ≥0∞)
                  ∂stdNormalSeq).toReal < c := by
                rw [hC] at hx2
                exact ENNReal.toReal_lt_of_lt_ofReal hx2
              obtain ⟨A1, -⟩ := slln _ ((c_meas ((γ - γ0) / σ + (-δ) / σ)).min
                (measurable_const (a := (M : ℝ≥0∞)))) hf1fin
              obtain ⟨A2, A3⟩ := slln _ (c_meas ((γ - γ0) / σ + δ / σ)) hf2fin
              generalize hm1' : (∫⁻ z, min ((crossTime ((γ - γ0) / σ + (-δ) / σ) n0 z : ℕ∞) : ℝ≥0∞) (M : ℝ≥0∞)
                  ∂stdNormalSeq).toReal = m1 at hm1 A1
              generalize hm2' : (∫⁻ z, ((crossTime ((γ - γ0) / σ + δ / σ) n0 z : ℕ∞) : ℝ≥0∞)
                  ∂stdNormalSeq).toReal = m2 at hm2 A2
              filter_upwards [A1, A2, A3] with ω hω1 hω2 hω3 T hT hT1 hT2
              have e1 := hω1.eventually_const_lt (show (c + m1) / 2 < m1 by linarith)
              have e2 := hω2.eventually_lt_const (show m2 < (c + m2) / 2 by linarith)
              have e3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (c / ((m1 - c) / 2))
              have e4 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ((T + 1) / ((c - m2) / 2))
              have e5 := eventually_gt_atTop (0 : ℕ)
              have e := e1.and (e2.and (e3.and (e4.and e5)))
              have e' := (tendsto_sub_atTop_nat 1).eventually e
              filter_upwards [e', eventually_ge_atTop 1] with k hk hk1 hsel
              obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
              simp only [Nat.add_sub_cancel] at hk
              obtain ⟨h1, h2, h3, h4, h5⟩ := hk
              have hK : (0 : ℝ) < K := by exact_mod_cast h5
              rw [lt_div_iff₀ hK] at h1
              rw [div_lt_iff₀ hK] at h2
              rw [div_lt_iff₀ (by linarith)] at h3 h4
              have hB : n0 * (K + 1) ≤ ⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ := by
                apply Nat.le_floor
                push_cast
                exact mul_le_mul_of_nonneg_right hcn (by positivity)
              have hB1 : ((⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤ c * (K + 1) := by
                have := Nat.floor_le (show 0 ≤ c * ((K + 1 : ℕ) : ℝ) by positivity)
                push_cast at this ⊢
                exact this
              have hB2 : c * (K + 1) < ((⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) + 1 := by
                have := Nat.lt_floor_add_one (c * ((K + 1 : ℕ) : ℝ))
                push_cast at this ⊢
                exact this
              obtain ⟨s, hs, hcase⟩ := det (K + 1) _ _ (b0 - δ) (b0 + δ) T (by omega) hB hT hT1 hT2 hsel
              rw [Finset.sum_range_succ'] at hs
              have hs' : (∑ i ∈ Finset.range K, (s (i + 1) : ℝ)) + s 0 =
                  ((⌊c * ((K + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) := by
                rw [← hs]; push_cast; ring
              rcases hcase with hcase | ⟨hs0, hcase⟩
              · have hle1 : ∀ i ∈ Finset.range K, (min ((crossTime ((γ - γ0) / σ + (-δ) / σ) n0
                    (fun j => (X (i+1) j ω - μ (i+1)) / σ) : ℕ∞) : ℝ≥0∞) (M : ℝ≥0∞)).toReal ≤ s (i + 1) := by
                  intro i hi
                  obtain ⟨n, hn1, hn2, hn3⟩ := hcase (i + 1) (by have := Finset.mem_range.1 hi; omega)
                  have h6 := c_le ((γ - γ0) / σ + (-δ) / σ) (fun j => (X (i+1) j ω - μ (i+1)) / σ) n hn1 (by
                    rw [zrm (i+1) n ω (by omega), div_lt_iff₀ hσ]
                    have := hthr (-δ) (i+1) (by omega)
                    linarith)
                  have h7 : ((crossTime ((γ - γ0) / σ + (-δ) / σ) n0
                    (fun j => (X (i+1) j ω - μ (i+1)) / σ) : ℕ∞) : ℝ≥0∞) ≤ (s (i+1) : ℝ≥0∞) := by
                    have h8 := ENat.toENNReal_le.2 (h6.trans (by exact_mod_cast hn2 : (n : ℕ∞) ≤ (s (i+1) : ℕ∞)))
                    simpa using h8
                  have h9 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) ((min_le_left _ (M : ℝ≥0∞)).trans h7)
                  simpa using h9
                have h10 := Finset.sum_le_sum hle1
                have h11 : (0 : ℝ) ≤ s 0 := by positivity
                linarith only [h1, h10, hs', hB1, h3, h11]
              · have hle2 : ∀ i ∈ Finset.range K, (s (i + 1) : ℝ) ≤ ((crossTime ((γ - γ0) / σ + δ / σ) n0
                    (fun j => (X (i+1) j ω - μ (i+1)) / σ) : ℕ∞) : ℝ≥0∞).toReal := by
                  intro i hi
                  have h6 := c_ge ((γ - γ0) / σ + δ / σ) (fun j => (X (i+1) j ω - μ (i+1)) / σ) (s (i+1)) (by
                    intro n hn hn'
                    rw [zrm (i+1) n ω (by omega), le_div_iff₀ hσ]
                    have := hthr δ (i+1) (by omega)
                    have h7 := hcase (i+1) (by omega) n hn hn'
                    linarith)
                  have h8 := ENNReal.toReal_mono (hω3 (i+1)) (ENat.toENNReal_le.2 h6)
                  simpa using h8
                have h10 := Finset.sum_le_sum hle2
                have h11 : (s 0 : ℝ) < T := by exact_mod_cast hs0
                linarith only [h2, h10, hs', hB2, h4, h11, hc0]
            have hnull : ∀ᵐ ω ∂P, ∀ n, 1 ≤ n → runMean (fun i j => X i j ω) 0 n ≠ b0 := by
              rw [ae_all_iff]
              intro n
              by_cases hn : 1 ≤ n
              · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
                have hvn : (n : ℝ≥0) * v 0 ≠ 0 :=
                  mul_ne_zero (by exact_mod_cast (by omega : n ≠ 0)) (hv 0).ne'
                have hms2 : Measurable (∑ j ∈ Finset.range n, X 0 j) := by
                  have h3 : (∑ j ∈ Finset.range n, X 0 j) = fun ω => ∑ j ∈ Finset.range n, X 0 j ω := by
                    funext ω; rw [Finset.sum_apply]
                  rw [h3]
                  exact Finset.measurable_sum _ fun j _ => hX.meas 0 j
                have h1 : P ((∑ j ∈ Finset.range n, X 0 j) ⁻¹' {(n : ℝ) * b0}) = 0 := by
                  rw [← Measure.map_apply hms2 (measurableSet_singleton _), gs 0 n]
                  exact gaussianReal_absolutelyContinuous _ hvn (by simp)
                have h2 : ∀ᵐ ω ∂P, ω ∉ ((∑ j ∈ Finset.range n, X 0 j) ⁻¹' {(n : ℝ) * b0}) :=
                  measure_eq_zero_iff_ae_notMem.1 h1
                filter_upwards [h2] with ω hω _ hω2
                apply hω
                simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.sum_apply]
                unfold runMean at hω2
                rw [div_eq_iff hn'.ne'] at hω2
                linarith
              · exact Eventually.of_forall fun ω h => absurd h hn
            have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ T, n0 ≤ T →
                runMean (fun i j => X i j ω) 0 T < b0 - 1 / ((m : ℝ) + 1) →
                (∀ l, n0 ≤ l → l < T → b0 + 1 / ((m : ℝ) + 1) < runMean (fun i j => X i j ω) 0 l) →
                ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) ≠ 0 := by
              rw [ae_all_iff]
              exact fun m => ev _ (by positivity)
            have main : ∀ᵐ ω ∂P, ¬ AboveFrom (runMean (fun i j => X i j ω) 0) n0 b0 →
                ∀ᶠ k : ℕ in atTop, efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) ≠ 0 := by
              filter_upwards [hnull, hlim, hall] with ω h1 h2 h3 hnot
              by_cases hd : ∃ T, n0 ≤ T ∧ runMean (fun i j => X i j ω) 0 T < b0
              · classical
                obtain ⟨hT1, hT2⟩ := Nat.find_spec hd
                have hmin := fun l (hl : l < Nat.find hd) => Nat.find_min hd hl
                generalize Nat.find hd = T at hT1 hT2 hmin
                have hab : ∀ l, n0 ≤ l → l < T → b0 < runMean (fun i j => X i j ω) 0 l := by
                  intro l hl hl'
                  have h4 : b0 ≤ runMean (fun i j => X i j ω) 0 l := by
                    by_contra hcc
                    exact hmin l hl' ⟨hl, not_le.1 hcc⟩
                  exact lt_of_le_of_ne h4 (h1 l (by omega)).symm
                have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
                  tendsto_one_div_add_atTop_nhds_zero_nat
                have f1 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < b0 - runMean (fun i j => X i j ω) 0 T :=
                  h0.eventually_lt_const (by linarith)
                have f2 : ∀ᶠ m : ℕ in atTop, ∀ l ∈ Finset.range T, n0 ≤ l →
                    1 / ((m : ℝ) + 1) < runMean (fun i j => X i j ω) 0 l - b0 := by
                  rw [Filter.eventually_all_finset]
                  intro l hl
                  by_cases hl2 : n0 ≤ l
                  · have := hab l hl2 (Finset.mem_range.1 hl)
                    exact (h0.eventually_lt_const (by linarith)).mono fun m hm _ => hm
                  · exact Eventually.of_forall fun m h => absurd h hl2
                obtain ⟨m, hm1, hm2⟩ := (f1.and f2).exists
                exact h3 m T hT1 (by linarith) fun l hl hl' => by
                  have := hm2 l (Finset.mem_range.2 hl') hl
                  linarith
              · exfalso
                apply hnot
                push Not at hd
                have hgt : ∀ l, n0 ≤ l → b0 < runMean (fun i j => X i j ω) 0 l := fun l hl =>
                  lt_of_le_of_ne (hd l hl) (h1 l (by omega)).symm
                have hb : b0 < μ 0 := by rw [hb0]; linarith [hγ0.1]
                have g1 := h2.eventually_const_lt (show (b0 + μ 0) / 2 < μ 0 by linarith)
                obtain ⟨N, hN⟩ := eventually_atTop.1 g1
                obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image (Finset.range (N + 1))
                  (fun n => runMean (fun i j => X i j ω) 0 (n0 + n)) ⟨0, by simp⟩
                refine ⟨⟨b0, ?_⟩, ?_⟩
                · rintro _ ⟨n, rfl⟩
                  exact (hgt _ (by omega)).le
                · have hlt : b0 < min ((b0 + μ 0) / 2) (runMean (fun i j => X i j ω) 0 (n0 + j)) :=
                    lt_min (by linarith) (hgt _ (by omega))
                  refine hlt.trans_le (le_ciInf fun n => ?_)
                  by_cases hnN : n ≤ N
                  · exact (min_le_right _ _).trans (hjmin n (Finset.mem_range.2 (by omega)))
                  · exact (min_le_left _ _).trans (hN (n0 + n) (by omega)).le
            have hup : limsup (fun k : ℕ => pcs P X k n0 ⌊c * k⌋₊) atTop ≤
                P {ω | AboveFrom (runMean (fun i j => X i j ω) 0) n0 b0} := by
              have h1 : ∀ k : ℕ, pcs P X k n0 ⌊c * k⌋₊ = ∫⁻ ω,
                  ({ω | efgSelect k n0 ⌊c * k⌋₊ (fun i j => X i j ω) = 0}.indicator (1 : Ω → ℝ≥0∞)) ω ∂P := by
                intro k
                rw [lintegral_indicator_one (hmeas _ _)]
                rfl
              simp only [h1]
              refine (limsup_lintegral_le (1 : Ω → ℝ≥0∞) (fun k => measurable_one.indicator (hmeas _ _))
                (fun k => Eventually.of_forall fun ω => Set.indicator_le_self _ _ ω) (by simp)).trans ?_
              refine le_trans (lintegral_mono_ae ?_) (lintegral_indicator_one_le _)
              filter_upwards [main] with ω hω
              by_cases hE : AboveFrom (runMean (fun i j => X i j ω) 0) n0 b0
              · rw [Set.indicator_of_mem (by exact hE)]
                exact limsup_le_of_le (by isBoundedDefault)
                  (Eventually.of_forall fun k => Set.indicator_le_self _ _ ω)
              · refine le_trans (limsup_le_of_le (by isBoundedDefault) (a := 0) ?_) zero_le
                filter_upwards [hω hE] with k hk
                rw [Set.indicator_of_notMem (by exact hk)]
            have hlo := hlow γ0 hγ0 (by rw [hC, hcdef])
            rw [← hcdef, ← hb0] at hlo
            exact tendsto_of_le_liminf_of_limsup_le hlo hup
