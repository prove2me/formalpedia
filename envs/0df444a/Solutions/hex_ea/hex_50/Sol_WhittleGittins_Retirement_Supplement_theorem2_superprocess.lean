-- Prove2me | solution 1 for WhittleGittins.Retirement.Supplement.theorem2_superprocess
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:33.084797+00:00
-- url     : https://prove2.me/submissions/5afc1302-cac0-415d-83e5-473a243c7eb8

import Mathlib
import Definitions.hex_e5.hex_5d.Def_WhittleGittins_Retirement_BanditProcess
import Definitions.hex_fc.hex_79.Def_WhittleGittins_Retirement_Supplement_SuperBanditProcess

open WhittleGittins
open WhittleGittins.Retirement
open WhittleGittins.Retirement.Supplement

open MeasureTheory ProbabilityTheory

/-- Theorem 2 (p. 148): for a superprocess, with `F`, `φᵢ` and `Mᵢ` modified by `u`-optimization,
Theorem 1 still holds if, in the continuation regions of the one-project problems, the optimal
`u`-decisions are independent of `M`.

Finite horizon: if the control maps `hᵢ(xᵢ, n)` are optimal in every one-project continuation
region (for every `M`), and the value functions are measurable in the state, then `F = F̂` of (13),
every measurable index rule with the modified indices and controls `hᵢ` attains `F` (when the maps
`hᵢ(·, n)` are measurable), and no feasible measurable policy with a measurable control rule earns
more.

Infinite horizon: if `F` and `φᵢ` are the bounded measurable solutions of the `u`-optimized
equations and `hᵢ(xᵢ)` is optimal in every one-project continuation region, then
`F(x, M) = K − ∫_M^K ∏ᵢ ∂φᵢ(xᵢ, m)/∂m dm` (12), `F = L_{i,hᵢ(xᵢ)} F` if `Mᵢ = maxⱼ Mⱼ ≥ M`, and
`F = M` if `maxⱼ Mⱼ ≤ M`. -/
theorem solution {N : ℕ} {X : Fin N → Type*} [∀ i, MeasurableSpace (X i)]
    {U : Fin N → Type*} [∀ i, MeasurableSpace (U i)] (B : SuperBanditProcess N X U) :
    (∀ h : ∀ i, X i → ℕ → U i, IsMIndependentControlFin B h →
      (∀ i n M, Measurable (fun xi => phiU B i xi n M)) →
      (∀ s M, Measurable (fun x => FU B x s M)) →
      ∀ (x : ∀ j, X j) (s : Fin N → ℕ) (M : ℝ),
        FU B x s M = FhatU B x s M ∧
          ((∀ i n, Measurable (fun xi => h i xi n)) →
            ∀ σ : Policy N X, IsMeasurablePolicy σ → IsIndexRuleU B σ →
              polValueU B σ (indexControl h) x s M = FU B x s M) ∧
          (∀ (σ : Policy N X) (c : ControlRule N X U), IsFeasible σ → IsMeasurablePolicy σ →
            IsMeasurableControl c → polValueU B σ c x s M ≤ FU B x s M)) ∧
    (∀ [NeZero N] (F : (∀ j, X j) → ℝ → ℝ) (φ : ∀ i, X i → ℝ → ℝ) (h : ∀ i, X i → U i),
      IsMProcessValueU B F → (∀ i, IsOneProjectValueU B i (φ i)) →
      IsMIndependentControl B φ h →
      ∀ (x : ∀ j, X j) (M : ℝ),
        F x M = B.K - ∫ m in M..B.K, ∏ i, rderiv (φ i (x i)) m ∧
          (∀ i, (∀ j, indexInf (φ j) (x j) ≤ indexInf (φ i) (x i)) →
            M ≤ indexInf (φ i) (x i) → F x M = LopU B i (h i (x i)) (fun z => F z M) x) ∧
          ((∀ j, indexInf (φ j) (x j) ≤ M) → F x M = M)) := by
            classical
            open Set in
            have DER : ∀ ψ : ℝ → ℝ, ConvexOn ℝ univ ψ → Monotone ψ →
                (∀ m1 m2, m1 ≤ m2 → ψ m2 ≤ ψ m1 + (m2 - m1)) →
                (∀ m, 0 ≤ rderiv ψ m ∧ rderiv ψ m ≤ 1) ∧ Monotone (rderiv ψ) ∧
                (∀ a m, a ≤ m → (∀ y, a ≤ y → ψ y = y) → rderiv ψ m = 1) ∧
                (∀ a b, a ≤ b → ∫ m in a..b, rderiv ψ m = ψ b - ψ a) ∧ Continuous ψ := by
              intro ψ hc hm hl
              have hint : ∀ m, m ∈ interior (univ : Set ℝ) := fun m => by simp
              have hD : ∀ m, HasDerivWithinAt ψ (rderiv ψ m) (Ioi m) m := by
                intro m
                have := hc.hasDerivWithinAt_rightDeriv_of_mem_interior (hint m)
                unfold rderiv; rwa [derivWithin_Ioi_eq_Ici] at this
              have hcont : Continuous ψ := by
                refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => ?_)
                simp only [Real.dist_eq, NNReal.coe_one, one_mul]
                rcases le_total a b with h | h
                · have := hm h; have := hl a b h
                  rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
                · have := hm h; have := hl b a h
                  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
              refine ⟨fun m => ?_, ?_, ?_, ?_, hcont⟩
              · have ht := (hasDerivWithinAt_iff_tendsto_slope.mp (hD m))
                simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] at ht
                have hev : ∀ᶠ y in nhdsWithin m (Ioi m), 0 ≤ slope ψ m y ∧ slope ψ m y ≤ 1 := by
                  filter_upwards [self_mem_nhdsWithin] with y hy
                  have hy' : m < y := hy
                  rw [slope_def_field]
                  have h1 := hm hy'.le; have h2 := hl m y hy'.le
                  constructor
                  · exact div_nonneg (by linarith) (by linarith)
                  · rw [div_le_one (by linarith)]; linarith
                exact ⟨ge_of_tendsto ht (hev.mono fun y hy => hy.1), le_of_tendsto ht (hev.mono fun y hy => hy.2)⟩
              · intro a b hab
                have := hc.monotoneOn_rightDeriv (hint a) (hint b) hab
                simp only at this
                unfold rderiv; rwa [derivWithin_Ioi_eq_Ici, derivWithin_Ioi_eq_Ici] at this
              · intro a m ham hid
                have h1 : HasDerivWithinAt ψ 1 (Ici m) m :=
                  (hasDerivWithinAt_id m (Ici m)).congr (fun y hy => hid y (le_trans ham hy)) (hid m ham)
                exact h1.derivWithin (uniqueDiffWithinAt_Ici m)
              · intro a b hab
                refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont.continuousOn
                  (fun m _ => hD m) ?_
                have hmono : Monotone (rderiv ψ) := by
                  intro a b hab
                  have := hc.monotoneOn_rightDeriv (hint a) (hint b) hab
                  simp only at this
                  unfold rderiv; rwa [derivWithin_Ioi_eq_Ici, derivWithin_Ioi_eq_Ici] at this
                exact hmono.intervalIntegrable
            open Set in
            have REP : ∀ (Q ψ c : ℝ → ℝ) (M : ℝ), Monotone Q → (∀ m, 0 ≤ Q m ∧ Q m ≤ 1) →
                (∀ m, B.K ≤ m → Q m = 1) → ConvexOn ℝ univ ψ → Monotone ψ →
                (∀ m1 m2, m1 ≤ m2 → ψ m2 ≤ ψ m1 + (m2 - m1)) → (∀ m, m ≤ ψ m) → (∀ m, B.K ≤ m → ψ m = m) →
                (∀ t, c t = sInf {m | M ≤ m ∧ (t < Q m ∨ max M B.K ≤ m)}) →
                (Monotone c ∧ ∀ t, M ≤ c t ∧ c t ≤ max M B.K) ∧
                B.K - ∫ m in M..B.K, Q m * rderiv ψ m = ∫ t in Ico (0:ℝ) 1, ψ (c t) := by
              intro Q ψ c M hQm hQ01 hQK hcv hψm hψl hψge hψK hc
              obtain ⟨hg01, hgm, hg1, hFTC, hcont⟩ := DER ψ hcv hψm hψl
              set S : ℝ → Set ℝ := fun t => {m | M ≤ m ∧ (t < Q m ∨ max M B.K ≤ m)} with hS
              have hmem : ∀ t, max M B.K ∈ S t := fun t => ⟨le_max_left _ _, Or.inr le_rfl⟩
              have hbdd : ∀ t, BddBelow (S t) := fun t => ⟨M, fun m hm => hm.1⟩
              have hcb : ∀ t, M ≤ c t ∧ c t ≤ max M B.K := fun t => by
                rw [hc t]; exact ⟨le_csInf ⟨_, hmem t⟩ fun m hm => hm.1, csInf_le (hbdd t) (hmem t)⟩
              have hcmono : Monotone c := by
                intro t t' htt'
                rw [hc t, hc t']
                refine csInf_le_csInf (hbdd t) ⟨_, hmem t'⟩ fun m hm => ⟨hm.1, ?_⟩
                rcases hm.2 with h | h
                · exact Or.inl (lt_of_le_of_lt htt' h)
                · exact Or.inr h
              refine ⟨⟨hcmono, hcb⟩, ?_⟩
              have hψc_int : Integrable (fun t => ψ (c t)) (volume.restrict (Ico (0:ℝ) 1)) := by
                haveI : IsFiniteMeasure (volume.restrict (Ico (0:ℝ) 1)) :=
                  isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
                refine Integrable.of_bound (C := |M| + |max M B.K|)
                  (hcont.measurable.comp hcmono.measurable).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun t => ?_)
                have h1 := hψm (hcb t).1
                have h2 := hψm (hcb t).2
                have h3 := hψge M
                have h4 := hψK (max M B.K) (le_max_right _ _)
                rw [Real.norm_eq_abs, abs_le]
                constructor <;> linarith [abs_nonneg M, abs_nonneg (max M B.K), neg_abs_le M, le_abs_self (max M B.K)]
              have hvol1 : volume.real (Ico (0:ℝ) 1) = 1 := by simp [measureReal_def]
              rcases le_or_gt M B.K with hMK | hMK
              · -- main case
                have hQmeas : Measurable Q := hQm.measurable
                have hgmeas : Measurable (rderiv ψ) := hgm.measurable
                set f : ℝ → ℝ → ℝ := fun m t => if t < Q m then rderiv ψ m else 0 with hf
                have ha : ∀ m, Q m * rderiv ψ m = ∫ t in Ico (0:ℝ) 1, f m t := by
                  intro m
                  have : (fun t => f m t) = (Iio (Q m)).indicator (fun _ => rderiv ψ m) := by
                    funext t; simp only [hf, indicator, mem_Iio]
                  rw [this, setIntegral_indicator measurableSet_Iio, setIntegral_const]
                  have hset : Ico (0:ℝ) 1 ∩ Iio (Q m) = Ico 0 (Q m) := by
                    ext t; simp only [mem_inter_iff, mem_Ico, mem_Iio]
                    constructor
                    · rintro ⟨⟨h0, _⟩, h2⟩; exact ⟨h0, h2⟩
                    · rintro ⟨h0, h2⟩; exact ⟨⟨h0, lt_of_lt_of_le h2 (hQ01 m).2⟩, h2⟩
                  rw [hset, measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [(hQ01 m).1]),
                    smul_eq_mul, sub_zero]
                have hfm : Measurable (Function.uncurry f) := by
                  refine Measurable.ite ?_ (hgmeas.comp measurable_fst) measurable_const
                  exact measurableSet_lt measurable_snd (hQmeas.comp measurable_fst)
                haveI : IsFiniteMeasure (volume.restrict (Ico (0:ℝ) 1)) :=
                  isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
                haveI : IsFiniteMeasure (volume.restrict (Ioc M B.K)) :=
                  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
                have hfi : Integrable (Function.uncurry f)
                    ((volume.restrict (Ioc M B.K)).prod (volume.restrict (Ico (0:ℝ) 1))) := by
                  refine Integrable.of_bound (C := 1) hfm.aestronglyMeasurable
                    (Filter.Eventually.of_forall fun p => ?_)
                  simp only [Function.uncurry, hf]
                  split_ifs
                  · rw [Real.norm_eq_abs, abs_of_nonneg (hg01 _).1]; exact (hg01 _).2
                  · simp
                have hc_in : ∀ t ∈ Ico (0:ℝ) 1, ∫ m in Ioc M B.K, f m t = B.K - ψ (c t) := by
                  intro t ht
                  have hctK : c t ≤ B.K := by have := (hcb t).2; rwa [max_eq_right hMK] at this
                  have : (fun m => f m t) = {m | t < Q m}.indicator (rderiv ψ) := by
                    funext m; simp only [hf, indicator, mem_setOf_eq]
                  rw [this, setIntegral_indicator (measurableSet_lt measurable_const hQmeas)]
                  have hsub1 : Ioc (c t) B.K ⊆ Ioc M B.K ∩ {m | t < Q m} := by
                    intro m ⟨h1, h2⟩
                    refine ⟨⟨lt_of_le_of_lt (hcb t).1 h1, h2⟩, ?_⟩
                    have hlt : sInf (S t) < m := by rw [← hc t]; exact h1
                    obtain ⟨m', hm'S, hm'lt⟩ := exists_lt_of_csInf_lt ⟨_, hmem t⟩ hlt
                    rcases hm'S.2 with h | h
                    · exact lt_of_lt_of_le h (hQm hm'lt.le)
                    · show t < Q m
                      rw [hQK m (le_trans (le_max_right M B.K) (le_trans h hm'lt.le))]; exact ht.2
                  have hsub2 : Ioc M B.K ∩ {m | t < Q m} ⊆ Icc (c t) B.K := by
                    intro m ⟨⟨h1, h2⟩, h3⟩
                    refine ⟨?_, h2⟩
                    rw [hc t]; exact csInf_le (hbdd t) ⟨h1.le, Or.inl h3⟩
                  have hae : (Ioc M B.K ∩ {m | t < Q m} : Set ℝ) =ᵐ[volume] Ioc (c t) B.K := by
                    refine Filter.EventuallyLE.antisymm ?_ hsub1.eventuallyLE
                    exact hsub2.eventuallyLE.trans Ioc_ae_eq_Icc.symm.le
                  rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hctK, hFTC _ _ hctK,
                    hψK B.K le_rfl]
                rw [intervalIntegral.integral_of_le hMK]
                simp_rw [ha]
                rw [integral_integral_swap hfi, setIntegral_congr_fun measurableSet_Ico hc_in,
                  integral_sub (integrable_const _) hψc_int, setIntegral_const, hvol1]
                simp
              · have hcM : ∀ t, c t = M := fun t => by
                  have := hcb t; rw [max_eq_left hMK.le] at this; linarith [this.1, this.2]
                simp_rw [hcM]
                rw [setIntegral_const, hvol1, one_smul, hψK M hMK.le, intervalIntegral.integral_symm,
                  intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun m hm => by
                    rw [uIcc_of_le hMK.le] at hm
                    simp only [hQK m hm.1, hg1 B.K m hm.1 (fun y hy => hψK y hy), one_mul])]
                simp
            open Set in
            have CORE : ∀ (i0 : Fin N) (μ : Measure (X i0)) [IsProbabilityMeasure μ]
                (r M A : ℝ) (Q ψ0 c : ℝ → ℝ) (Ψ : (X i0) → ℝ → ℝ), Monotone Q → (∀ m, 0 ≤ Q m ∧ Q m ≤ 1) →
                (∀ m, B.K ≤ m → Q m = 1) →
                (ConvexOn ℝ univ ψ0 ∧ Monotone ψ0 ∧ (∀ m1 m2, m1 ≤ m2 → ψ0 m2 ≤ ψ0 m1 + (m2 - m1)) ∧
                  (∀ m, m ≤ ψ0 m) ∧ (∀ m, B.K ≤ m → ψ0 m = m)) →
                (∀ y, ConvexOn ℝ univ (Ψ y) ∧ Monotone (Ψ y) ∧
                  (∀ m1 m2, m1 ≤ m2 → Ψ y m2 ≤ Ψ y m1 + (m2 - m1)) ∧
                  (∀ m, m ≤ Ψ y m) ∧ (∀ m, B.K ≤ m → Ψ y m = m)) →
                (∀ m, Measurable (fun y => Ψ y m)) →
                (∀ t, c t = sInf {m | M ≤ m ∧ (t < Q m ∨ max M B.K ≤ m)}) →
                Measurable (fun y => B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m) ∧
                (∀ y, M ≤ B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m ∧
                  B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m ≤ max M B.K) ∧
                (M ≤ B.K - ∫ m in M..B.K, Q m * rderiv ψ0 m ∧
                  B.K - ∫ m in M..B.K, Q m * rderiv ψ0 m ≤ max M B.K) ∧
                ((∀ m, M ≤ m → r + B.β * ∫ y, Ψ y m ∂μ ≤ ψ0 m) →
                  r + B.β * ∫ y, (B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m) ∂μ ≤
                    B.K - ∫ m in M..B.K, Q m * rderiv ψ0 m) ∧
                ((∀ m, A ≤ m → Q m = 1) → (∀ m, M ≤ m → m ≤ max M A → r + B.β * ∫ y, Ψ y m ∂μ = ψ0 m) →
                  r + B.β * ∫ y, (B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m) ∂μ =
                    B.K - ∫ m in M..B.K, Q m * rderiv ψ0 m) := by
              intro i0 μ _ r M A Q ψ0 c Ψ hQm hQ01 hQK h0 hΨ hΨm hc
              obtain ⟨h0c, h0m, h0l, h0ge, h0K⟩ := h0
              obtain ⟨⟨hcmono, hcb⟩, hrep0⟩ := REP Q ψ0 c M hQm hQ01 hQK h0c h0m h0l h0ge h0K hc
              have hrepY : ∀ y, B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m = ∫ t in Ico (0:ℝ) 1, Ψ y (c t) :=
                fun y => (REP Q (Ψ y) c M hQm hQ01 hQK (hΨ y).1 (hΨ y).2.1 (hΨ y).2.2.1 (hΨ y).2.2.2.1
                  (hΨ y).2.2.2.2 hc).2
              have hvol1 : volume.real (Ico (0:ℝ) 1) = 1 := by simp [measureReal_def]
              haveI : IsFiniteMeasure (volume.restrict (Ico (0:ℝ) 1)) :=
                isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne
              haveI : IsProbabilityMeasure (volume.restrict (Ico (0:ℝ) 1)) :=
                ⟨by simp⟩
              -- bounds of a good function along `c`
              have hbd : ∀ ψ : ℝ → ℝ, Monotone ψ → (∀ m, m ≤ ψ m) → (∀ m, B.K ≤ m → ψ m = m) →
                  ∀ t, M ≤ ψ (c t) ∧ ψ (c t) ≤ max M B.K := by
                intro ψ hm hge hK t
                refine ⟨le_trans (hcb t).1 (hge _), ?_⟩
                have := hm (hcb t).2; rwa [hK _ (le_max_right _ _)] at this
              have hjoint : Measurable (Function.uncurry fun (m : ℝ) (y : (X i0)) => Ψ y m) :=
                measurable_uncurry_of_continuous_of_measurable
                  (fun y => (DER (Ψ y) (hΨ y).1 (hΨ y).2.1 (hΨ y).2.2.1).2.2.2.2) hΨm
              have hj2 : Measurable (fun p : (X i0) × ℝ => Ψ p.1 (c p.2)) :=
                hjoint.comp ((hcmono.measurable.comp measurable_snd).prodMk measurable_fst)
              have hj3 : Measurable (fun p : ℝ × (X i0) => Ψ p.2 (c p.1)) :=
                hjoint.comp ((hcmono.measurable.comp measurable_fst).prodMk measurable_snd)
              have hbnd : ∀ y t, ‖Ψ y (c t)‖ ≤ |M| + |max M B.K| := by
                intro y t
                obtain ⟨h1, h2⟩ := hbd (Ψ y) (hΨ y).2.1 (hΨ y).2.2.2.1 (hΨ y).2.2.2.2 t
                rw [Real.norm_eq_abs, abs_le]
                constructor <;> linarith [abs_nonneg M, abs_nonneg (max M B.K), neg_abs_le M, le_abs_self (max M B.K)]
              have hFYm : Measurable (fun y => B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m) := by
                simp_rw [hrepY]
                exact (hj2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) 1))).measurable
              have hGm : Measurable (fun t => ∫ y, Ψ y (c t) ∂μ) :=
                (hj3.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
              have hGb : ∀ t, |∫ y, Ψ y (c t) ∂μ| ≤ |M| + |max M B.K| := by
                intro t
                have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun y => hbnd y t)
                simpa [Real.norm_eq_abs] using this
              have hGi : Integrable (fun t => r + B.β * ∫ y, Ψ y (c t) ∂μ) (volume.restrict (Ico (0:ℝ) 1)) :=
                (integrable_const r).add ((Integrable.of_bound (C := |M| + |max M B.K|) hGm.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hGb t)).const_mul _)
              have hψ0i : Integrable (fun t => ψ0 (c t)) (volume.restrict (Ico (0:ℝ) 1)) := by
                refine Integrable.of_bound (C := |M| + |max M B.K|)
                  ((DER ψ0 h0c h0m h0l).2.2.2.2.measurable.comp hcmono.measurable).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun t => ?_)
                obtain ⟨h1, h2⟩ := hbd ψ0 h0m h0ge h0K t
                rw [Real.norm_eq_abs, abs_le]
                constructor <;> linarith [abs_nonneg M, abs_nonneg (max M B.K), neg_abs_le M, le_abs_self (max M B.K)]
              have hC3 : r + B.β * ∫ y, (B.K - ∫ m in M..B.K, Q m * rderiv (Ψ y) m) ∂μ =
                  ∫ t in Ico (0:ℝ) 1, (r + B.β * ∫ y, Ψ y (c t) ∂μ) := by
                simp_rw [hrepY]
                have hint : Integrable (Function.uncurry fun (y : (X i0)) (t : ℝ) => Ψ y (c t))
                    (μ.prod (volume.restrict (Ico (0:ℝ) 1))) :=
                  Integrable.of_bound (C := |M| + |max M B.K|) hj2.aestronglyMeasurable
                    (Filter.Eventually.of_forall fun p => hbnd p.1 p.2)
                rw [integral_integral_swap hint, integral_add (integrable_const r)
                  ((Integrable.of_bound (C := |M| + |max M B.K|) hGm.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hGb t)).const_mul _),
                  integral_const_mul, setIntegral_const, hvol1, one_smul]
              have hbF : ∀ ψ : ℝ → ℝ, ConvexOn ℝ univ ψ → Monotone ψ →
                  (∀ m1 m2, m1 ≤ m2 → ψ m2 ≤ ψ m1 + (m2 - m1)) → (∀ m, m ≤ ψ m) → (∀ m, B.K ≤ m → ψ m = m) →
                  M ≤ B.K - ∫ m in M..B.K, Q m * rderiv ψ m ∧ B.K - ∫ m in M..B.K, Q m * rderiv ψ m ≤ max M B.K := by
                intro ψ hcv hm hl hge hK
                rw [(REP Q ψ c M hQm hQ01 hQK hcv hm hl hge hK hc).2]
                have hi : Integrable (fun t => ψ (c t)) (volume.restrict (Ico (0:ℝ) 1)) := by
                  refine Integrable.of_bound (C := |M| + |max M B.K|)
                    ((DER ψ hcv hm hl).2.2.2.2.measurable.comp hcmono.measurable).aestronglyMeasurable
                    (Filter.Eventually.of_forall fun t => ?_)
                  obtain ⟨h1, h2⟩ := hbd ψ hm hge hK t
                  rw [Real.norm_eq_abs, abs_le]
                  constructor <;> linarith [abs_nonneg M, abs_nonneg (max M B.K), neg_abs_le M, le_abs_self (max M B.K)]
                constructor
                · have := integral_mono (integrable_const M) hi fun t => (hbd ψ hm hge hK t).1
                  simpa [hvol1] using this
                · have := integral_mono hi (integrable_const (max M B.K)) fun t => (hbd ψ hm hge hK t).2
                  simpa [hvol1] using this
              refine ⟨hFYm, fun y => hbF (Ψ y) (hΨ y).1 (hΨ y).2.1 (hΨ y).2.2.1 (hΨ y).2.2.2.1 (hΨ y).2.2.2.2,
                hbF ψ0 h0c h0m h0l h0ge h0K, ?_, ?_⟩
              · intro hle
                rw [hC3, hrep0]
                exact integral_mono hGi hψ0i fun t => hle _ (hcb t).1
              · intro hQA heq
                rw [hC3, hrep0]
                refine setIntegral_congr_fun measurableSet_Ico fun t ht => heq _ (hcb t).1 ?_
                rw [hc t]
                exact csInf_le ⟨M, fun m hm => hm.1⟩ ⟨le_max_left _ _, Or.inl (by
                  rw [hQA _ (le_max_right _ _)]; exact ht.2)⟩
            open Set in
            have QPROP : ∀ (ψ : Fin N → ℝ → ℝ) (i : Fin N), (∀ j, ConvexOn ℝ univ (ψ j) ∧ Monotone (ψ j) ∧
                  (∀ m1 m2, m1 ≤ m2 → ψ j m2 ≤ ψ j m1 + (m2 - m1)) ∧
                  (∀ m, m ≤ ψ j m) ∧ (∀ m, B.K ≤ m → ψ j m = m)) →
                Monotone (fun m => ∏ j ∈ Finset.univ.erase i, rderiv (ψ j) m) ∧
                (∀ m, 0 ≤ ∏ j ∈ Finset.univ.erase i, rderiv (ψ j) m ∧
                  ∏ j ∈ Finset.univ.erase i, rderiv (ψ j) m ≤ 1) ∧
                (∀ A, (∀ j, j ≠ i → ∀ y, A ≤ y → ψ j y = y) → ∀ m, A ≤ m →
                  ∏ j ∈ Finset.univ.erase i, rderiv (ψ j) m = 1) := by
              intro ψ i hψ
              have hD := fun j => DER (ψ j) (hψ j).1 (hψ j).2.1 (hψ j).2.2.1
              refine ⟨fun a b hab => ?_, fun m => ⟨Finset.prod_nonneg fun j _ => ((hD j).1 m).1,
                Finset.prod_le_one (fun j _ => ((hD j).1 m).1) fun j _ => ((hD j).1 m).2⟩, ?_⟩
              · exact Finset.prod_le_prod (fun j _ => ((hD j).1 a).1) fun j _ => (hD j).2.1 hab
              · intro A hA m hm
                exact Finset.prod_eq_one fun j hj =>
                  (hD j).2.2.1 A m hm (hA j (Finset.ne_of_mem_erase hj))
            open Set in
            have FHM : ∀ (ψ : Fin N → ℝ → ℝ) (M : ℝ), (∀ j, ConvexOn ℝ univ (ψ j) ∧ Monotone (ψ j) ∧
                  (∀ m1 m2, m1 ≤ m2 → ψ j m2 ≤ ψ j m1 + (m2 - m1)) ∧
                  (∀ m, m ≤ ψ j m) ∧ (∀ m, B.K ≤ m → ψ j m = m)) → (∀ j y, M ≤ y → ψ j y = y) →
                B.K - ∫ m in M..B.K, ∏ j, rderiv (ψ j) m = M := by
              intro ψ M hψ hM
              have hD := fun j => DER (ψ j) (hψ j).1 (hψ j).2.1 (hψ j).2.2.1
              rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun m hm => by
                have hm' : min M B.K ≤ m := (Set.mem_uIcc.mp hm).elim (fun h => le_trans (min_le_left _ _) h.1)
                  (fun h => le_trans (min_le_right _ _) h.1)
                exact Finset.prod_eq_one fun j _ => (hD j).2.2.1 (min M B.K) m hm' fun y hy => by
                  rcases le_total M B.K with h | h
                  · rw [min_eq_left h] at hy; exact hM j y hy
                  · rw [min_eq_right h] at hy; exact (hψ j).2.2.2.2 y hy)]
              simp
            refine ⟨?_, ?_⟩
            · intro h hh hphi hF x s M
              -- a uniform bound
              set C : ℝ := |M| + |B.k| + |B.K| with hC
              have hCnn : 0 ≤ C := by positivity
              have hRb : ∀ i (xi : X i) (u : U i), |B.R i xi u| + B.β * C ≤ C := by
                intro i xi u
                obtain ⟨h1, h2⟩ := B.bound i xi u
                have hb0 := B.β_nonneg
                have hb1 := B.β_lt_one
                have e1 : |B.R i xi u| ≤ (|B.k| + |B.K|) * (1 - B.β) := by
                  rw [abs_le]; constructor
                  · nlinarith [neg_abs_le B.k, abs_nonneg B.K]
                  · nlinarith [le_abs_self B.K, abs_nonneg B.k]
                nlinarith [abs_nonneg M]
              have hint : ∀ {Y : Type _} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
                  (f : Y → ℝ), (∀ y, |f y| ≤ C) → |∫ y, f y ∂μ| ≤ C := by
                intro Y _ μ _ f hf
                have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
                  (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hf y))
                simpa [Real.norm_eq_abs] using this
              have hstep : ∀ i (xi : X i) (u : U i) (f : X i → ℝ), (∀ y, |f y| ≤ C) →
                  |B.R i xi u + B.β * ∫ y, f y ∂(B.P i (xi, u))| ≤ C := by
                intro i xi u f hf
                have := B.P_markov i
                have h1 := hint (B.P i (xi, u)) f hf
                have := hRb i xi u
                calc |B.R i xi u + B.β * ∫ y, f y ∂(B.P i (xi, u))|
                    ≤ |B.R i xi u| + |B.β * ∫ y, f y ∂(B.P i (xi, u))| := abs_add_le _ _
                  _ = |B.R i xi u| + B.β * |∫ y, f y ∂(B.P i (xi, u))| := by
                      rw [abs_mul, abs_of_nonneg B.β_nonneg]
                  _ ≤ |B.R i xi u| + B.β * C := by gcongr; exact B.β_nonneg
                  _ ≤ C := this
              have hsupabs : ∀ i (g : U i → ℝ), (∀ u, |g u| ≤ C) → |⨆ u, g u| ≤ C := by
                intro i g hg
                have := B.U_nonempty i
                have hbdd : BddAbove (Set.range g) := ⟨C, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hg u)).2⟩
                obtain ⟨u0⟩ := B.U_nonempty i
                rw [abs_le]; constructor
                · exact le_trans (abs_le.mp (hg u0)).1 (le_ciSup hbdd u0)
                · exact ciSup_le fun u => (abs_le.mp (hg u)).2
              have hMC : |M| ≤ C := by rw [hC]; linarith [abs_nonneg B.k, abs_nonneg B.K]
              have hbell : ∀ s' (g : Fin N → ℝ), (∀ i, |g i| ≤ C) → |bellmanMax s' M g| ≤ C := by
                intro s' g hg
                unfold bellmanMax
                split_ifs with hne
                · rw [abs_le]; constructor
                  · exact le_trans (abs_le.mp hMC).1 (le_max_left _ _)
                  · exact max_le (abs_le.mp hMC).2 (Finset.sup'_le _ _ fun i _ => (abs_le.mp (hg i)).2)
                · exact hMC
              have hFb : ∀ n x' s', |FuelU B n x' s' M| ≤ C := by
                intro n
                induction n with
                | zero => intro x' s'; simpa [FuelU] using hMC
                | succ n ih =>
                  intro x' s'
                  simp only [FuelU]
                  exact hbell _ _ fun i => hsupabs i _ fun u => hstep i _ u _ fun y => ih _ _
              have hbellM : ∀ s' (g : Fin N → ℝ), M ≤ bellmanMax s' M g := by
                intro s' g; unfold bellmanMax; split_ifs
                · exact le_max_left _ _
                · exact le_refl _
              have hsumdecr : ∀ (s' : Fin N → ℕ) i, 0 < s' i → ∑ j, decr s' i j + 1 = ∑ j, s' j := by
                intro s' i hi
                unfold decr
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                rw [Function.update_self]
                have : ∑ j ∈ Finset.univ.erase i, Function.update s' i (s' i - 1) j = ∑ j ∈ Finset.univ.erase i, s' j :=
                  Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
                rw [this]; omega
              have hupper : ∀ (σ : Policy N X) (c : ControlRule N X U), IsFeasible σ → IsMeasurablePolicy σ →
                  IsMeasurableControl c → polValueU B σ c x s M ≤ FU B x s M := by
                intro σ c hfeas hσm hcm
                -- measurability of the policy value
                have hpb : ∀ n x' s', |polValueUFuel B σ c n x' s' M| ≤ C := by
                  intro n
                  induction n with
                  | zero => intro x' s'; simpa [polValueUFuel] using hMC
                  | succ n ih =>
                    intro x' s'
                    simp only [polValueUFuel]
                    rcases σ x' s' M with _ | i
                    · exact hMC
                    · dsimp only
                      split_ifs
                      · exact hstep i _ _ _ fun y => ih _ _
                      · exact hMC
                have hpm : ∀ n s', Measurable (fun x' => polValueUFuel B σ c n x' s' M) := by
                  intro n
                  induction n with
                  | zero => intro s'; simp only [polValueUFuel]; exact measurable_const
                  | succ n ih =>
                    intro s'
                    let f : Fin N → (∀ j, X j) → ℝ := fun i x' =>
                      if 0 < s' i then
                        B.R i (x' i) (c i x' s' M) + B.β * ∫ y, polValueUFuel B σ c n (Function.update x' i y)
                          (decr s' i) M ∂(B.P i (x' i, c i x' s' M))
                      else M
                    have hfm : ∀ i, Measurable (f i) := by
                      intro i
                      simp only [f]
                      split_ifs
                      · have hg : Measurable (fun x' : (∀ j, X j) => (x' i, c i x' s' M)) :=
                          (measurable_pi_apply i).prodMk (hcm i s' M)
                        have h1 : Measurable (fun x' : (∀ j, X j) => B.R i (x' i) (c i x' s' M)) :=
                          (B.R_meas i).comp hg
                        have := B.P_markov i
                        have h2 : Measurable (fun x' : (∀ j, X j) => ∫ y, polValueUFuel B σ c n
                            (Function.update x' i y) (decr s' i) M ∂((B.P i).comap _ hg x')) :=
                          (StronglyMeasurable.integral_kernel_prod_right'
                            (f := fun p : (∀ j, X j) × X i =>
                              polValueUFuel B σ c n (Function.update p.1 i p.2) (decr s' i) M)
                            ((ih (decr s' i)).comp measurable_update').stronglyMeasurable).measurable
                        simp only [Kernel.comap_apply] at h2
                        exact h1.add (h2.const_mul _)
                      · exact measurable_const
                    have heq : (fun x' => polValueUFuel B σ c (n + 1) x' s' M) = fun x' =>
                        match σ x' s' M with
                        | none => M
                        | some i => f i x' := by
                      funext x'; simp only [polValueUFuel, f]; rcases σ x' s' M with _ | i <;> rfl
                    rw [heq]
                    intro S hS
                    have hset : (fun x' => match σ x' s' M with
                        | none => M
                        | some i => f i x') ⁻¹' S =
                        ({x' | σ x' s' M = none} ∩ (fun _ => M) ⁻¹' S) ∪
                          ⋃ i, ({x' | σ x' s' M = some i} ∩ f i ⁻¹' S) := by
                      ext x'
                      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
                        Set.mem_iUnion]
                      rcases σ x' s' M with _ | i
                      · simp
                      · simp
                    rw [hset]
                    have hnone : MeasurableSet {x' | σ x' s' M = none} := by
                      have : {x' | σ x' s' M = none} = (⋃ i, {x' | σ x' s' M = some i})ᶜ := by
                        ext x'; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
                        rcases σ x' s' M with _ | i <;> simp
                      rw [this]
                      exact (MeasurableSet.iUnion fun i => hσm s' M i).compl
                    exact (hnone.inter (measurable_const hS)).union
                      (MeasurableSet.iUnion fun i => (hσm s' M i).inter (hfm i hS))
                have key : ∀ n x' s', ∑ j, s' j = n →
                    polValueUFuel B σ c n x' s' M ≤ FuelU B n x' s' M := by
                  intro n
                  induction n with
                  | zero => intro x' s' _; simp [polValueUFuel, FuelU]
                  | succ n ih =>
                    intro x' s' hs
                    simp only [polValueUFuel, FuelU]
                    rcases hσ : σ x' s' M with _ | i
                    · exact hbellM _ _
                    · have hi : 0 < s' i := hfeas x' s' M i hσ
                      dsimp only
                      rw [if_pos hi]
                      have hsd : ∑ j, decr s' i j = n := by have := hsumdecr s' i hi; omega
                      have := B.P_markov i
                      have hmeasF : Measurable (fun y => FuelU B n (Function.update x' i y) (decr s' i) M) := by
                        have := (hF (decr s' i) M).comp (measurable_update x' (a := i))
                        simpa [FU, hsd, Function.comp_def] using this
                      have hmeasP : Measurable (fun y => polValueUFuel B σ c n (Function.update x' i y) (decr s' i) M) :=
                        (hpm n (decr s' i)).comp (measurable_update x' (a := i))
                      have hintF : ∀ u, Integrable (fun y => FuelU B n (Function.update x' i y) (decr s' i) M)
                          (B.P i (x' i, u)) := fun u =>
                        Integrable.of_bound (C := C) hmeasF.aestronglyMeasurable
                          (Filter.Eventually.of_forall fun y => by
                            simpa [Real.norm_eq_abs] using hFb n (Function.update x' i y) (decr s' i))
                      have hintP : ∀ u, Integrable (fun y => polValueUFuel B σ c n (Function.update x' i y) (decr s' i) M)
                          (B.P i (x' i, u)) := fun u =>
                        Integrable.of_bound (C := C) hmeasP.aestronglyMeasurable
                          (Filter.Eventually.of_forall fun y => by
                            simpa [Real.norm_eq_abs] using hpb n (Function.update x' i y) (decr s' i))
                      have hbdd : BddAbove (Set.range fun u : U i => B.R i (x' i) u + B.β *
                          ∫ y, FuelU B n (Function.update x' i y) (decr s' i) M ∂(B.P i (x' i, u))) :=
                        ⟨C, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hstep i _ u _ fun y => hFb _ _ _)).2⟩
                      have hact : i ∈ active s' := by simp [active, hi]
                      unfold bellmanMax
                      rw [dif_pos ⟨i, hact⟩]
                      refine le_trans ?_ (le_max_right _ _)
                      refine le_trans ?_ (Finset.le_sup' _ hact)
                      refine le_trans ?_ (le_ciSup hbdd (c i x' s' M))
                      gcongr
                      all_goals first | exact B.β_nonneg | exact hintP _ | exact hintF _ | exact fun y => ih _ _ hsd
                exact key _ x s rfl
              -- ===== properties of the one-project values `phiU` in `M` (Lemma 1 for superprocesses) =====
              have gsup : ∀ i (g : U i → ℝ) (D : ℝ), (∀ u, |g u| ≤ D) → |⨆ u, g u| ≤ D := by
                intro i g D hg
                have hbdd : BddAbove (Set.range g) := ⟨D, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (hg u)).2⟩
                obtain ⟨u0⟩ := B.U_nonempty i
                haveI := B.U_nonempty i
                rw [abs_le]; constructor
                · exact le_trans (abs_le.mp (hg u0)).1 (le_ciSup hbdd u0)
                · exact ciSup_le fun u => (abs_le.mp (hg u)).2
              have gstep : ∀ i (xi : X i) (u : U i) (f : X i → ℝ) (D : ℝ), |B.k| + |B.K| ≤ D →
                  (∀ y, |f y| ≤ D) → |B.R i xi u + B.β * ∫ y, f y ∂(B.P i (xi, u))| ≤ D := by
                intro i xi u f D hD hf
                haveI := B.P_markov i
                have hb0 := B.β_nonneg
                have hb1 := B.β_lt_one
                obtain ⟨h1, h2⟩ := B.bound i xi u
                have e1 : |B.R i xi u| ≤ (|B.k| + |B.K|) * (1 - B.β) := by
                  rw [abs_le]; constructor
                  · nlinarith [neg_abs_le B.k, abs_nonneg B.K]
                  · nlinarith [le_abs_self B.K, abs_nonneg B.k]
                have hI : |∫ y, f y ∂(B.P i (xi, u))| ≤ D := by
                  have := norm_integral_le_of_norm_le_const (μ := B.P i (xi, u)) (f := f) (C := D)
                    (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hf y))
                  simpa [Real.norm_eq_abs] using this
                calc |B.R i xi u + B.β * ∫ y, f y ∂(B.P i (xi, u))|
                    ≤ |B.R i xi u| + |B.β * ∫ y, f y ∂(B.P i (xi, u))| := abs_add_le _ _
                  _ = |B.R i xi u| + B.β * |∫ y, f y ∂(B.P i (xi, u))| := by
                      rw [abs_mul, abs_of_nonneg B.β_nonneg]
                  _ ≤ (|B.k| + |B.K|) * (1 - B.β) + B.β * D := by gcongr
                  _ ≤ D := by nlinarith
              have pbd : ∀ i n (M' : ℝ) (xi : X i), |phiU B i xi n M'| ≤ |M'| + |B.k| + |B.K| := by
                intro i n
                induction n with
                | zero => intro M' xi; simp only [phiU]; linarith [abs_nonneg B.k, abs_nonneg B.K]
                | succ n ih =>
                  intro M' xi
                  simp only [phiU]
                  have h1 := gsup i _ _ fun u => gstep i xi u _ (|M'| + |B.k| + |B.K|)
                    (by linarith [abs_nonneg M']) fun y => ih M' y
                  have h2 : |M'| ≤ |M'| + |B.k| + |B.K| := by linarith [abs_nonneg B.k, abs_nonneg B.K]
                  rw [abs_le] at h1 h2 ⊢
                  constructor
                  · exact le_trans h2.1 (le_max_left _ _)
                  · exact max_le (le_trans (le_abs_self M') (by linarith [abs_nonneg B.k, abs_nonneg B.K]))
                      h1.2
              have pint : ∀ i n (M' : ℝ) (xi : X i) (u : U i),
                  Integrable (fun y => phiU B i y n M') (B.P i (xi, u)) := by
                intro i n M' xi u
                haveI := B.P_markov i
                exact Integrable.of_bound (C := |M'| + |B.k| + |B.K|) (hphi i n M').aestronglyMeasurable
                  (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using pbd i n M' y)
              have pbdd : ∀ i n (M' : ℝ) (xi : X i), BddAbove (Set.range fun u : U i =>
                  B.R i xi u + B.β * ∫ y, phiU B i y n M' ∂(B.P i (xi, u))) := by
                intro i n M' xi
                exact ⟨|M'| + |B.k| + |B.K|, by
                  rintro _ ⟨u, rfl⟩
                  exact (abs_le.mp (gstep i xi u _ _ (by linarith [abs_nonneg M']) fun y => pbd i n M' y)).2⟩
              have pge : ∀ i n (M' : ℝ) (xi : X i), M' ≤ phiU B i xi n M' := by
                intro i n M' xi
                cases n with
                | zero => simp [phiU]
                | succ n => simp only [phiU]; exact le_max_left _ _
              have pmono : ∀ i n (M1 M2 : ℝ) (xi : X i), M1 ≤ M2 → phiU B i xi n M1 ≤ phiU B i xi n M2 := by
                intro i n
                induction n with
                | zero => intro M1 M2 xi h12; simpa [phiU] using h12
                | succ n ih =>
                  intro M1 M2 xi h12
                  simp only [phiU]
                  haveI := B.U_nonempty i
                  refine max_le_max h12 (ciSup_mono (pbdd i n M2 xi) fun u => ?_)
                  exact add_le_add_right (mul_le_mul_of_nonneg_left
                    (integral_mono (pint i n M1 xi u) (pint i n M2 xi u) fun y => ih M1 M2 y h12) B.β_nonneg) _
              have plip : ∀ i n (M1 M2 : ℝ) (xi : X i), M1 ≤ M2 →
                  phiU B i xi n M2 ≤ phiU B i xi n M1 + (M2 - M1) := by
                intro i n
                induction n with
                | zero => intro M1 M2 xi h12; simp [phiU]
                | succ n ih =>
                  intro M1 M2 xi h12
                  simp only [phiU]
                  haveI := B.U_nonempty i
                  haveI := B.P_markov i
                  refine max_le (by linarith [le_max_left M1 (⨆ u : U i, (B.R i xi u + B.β *
                    ∫ y, phiU B i y n M1 ∂(B.P i (xi, u))))]) (ciSup_le fun u => ?_)
                  have hI : ∫ y, phiU B i y n M2 ∂(B.P i (xi, u)) ≤
                      ∫ y, phiU B i y n M1 ∂(B.P i (xi, u)) + (M2 - M1) := by
                    have := integral_mono (g := fun y => phiU B i y n M1 + (M2 - M1)) (pint i n M2 xi u)
                      ((pint i n M1 xi u).add (integrable_const (M2 - M1))) fun y => ih M1 M2 y h12
                    rw [integral_add (f := fun y => phiU B i y n M1) (g := fun _ => M2 - M1)
                      (pint i n M1 xi u) (integrable_const _)] at this
                    simpa using this
                  have hs := le_ciSup (pbdd i n M1 xi) u
                  have hm := le_max_right M1 (⨆ u : U i, (B.R i xi u + B.β *
                    ∫ y, phiU B i y n M1 ∂(B.P i (xi, u))))
                  have hb0 := B.β_nonneg
                  have hb1 := B.β_lt_one
                  nlinarith
              have pK : ∀ i n (M' : ℝ) (xi : X i), B.K ≤ M' → phiU B i xi n M' = M' := by
                intro i n
                induction n with
                | zero => intro M' xi _; simp [phiU]
                | succ n ih =>
                  intro M' xi hK
                  simp only [phiU]
                  haveI := B.U_nonempty i
                  haveI := B.P_markov i
                  refine max_eq_left (ciSup_le fun u => ?_)
                  have : (fun y => phiU B i y n M') = fun _ => M' := funext fun y => ih M' y hK
                  rw [this]
                  simp only [integral_const, probReal_univ, one_smul]
                  have := (B.bound i xi u).2
                  nlinarith [B.β_nonneg, B.β_lt_one]
              have pk : ∀ i n (M' : ℝ) (xi : X i), M' < B.k → M' < phiU B i xi (n + 1) M' := by
                intro i n M' xi hk
                simp only [phiU]
                haveI := B.P_markov i
                obtain ⟨u0⟩ := B.U_nonempty i
                haveI := B.U_nonempty i
                refine lt_of_lt_of_le ?_ (le_trans (le_ciSup (pbdd i n M' xi) u0) (le_max_right _ _))
                have hI : M' ≤ ∫ y, phiU B i y n M' ∂(B.P i (xi, u0)) := by
                  have := integral_mono (integrable_const M') (pint i n M' xi u0) fun y => pge i n M' y
                  simpa using this
                have := (B.bound i xi u0).1
                have hb0 := B.β_nonneg
                have hb1 := B.β_lt_one
                nlinarith
              -- the fixed-point set of `phiU` is `[indexU, ∞)` for positive budgets
              have pidx : ∀ i n (xi : X i) (M' : ℝ), phiU B i xi (n + 1) M' = M' ↔ indexU B i xi (n + 1) ≤ M' := by
                intro i n xi M'
                have hne : ({m : ℝ | phiU B i xi (n + 1) m = m}).Nonempty :=
                  ⟨|B.K|, pK i _ _ xi (le_abs_self _)⟩
                have hbb : BddBelow {m : ℝ | phiU B i xi (n + 1) m = m} := ⟨B.k, fun m hm => by
                  by_contra hlt
                  have := pk i n m xi (lt_of_not_ge hlt)
                  simp only [Set.mem_setOf_eq] at hm
                  linarith⟩
                constructor
                · intro hfix; exact csInf_le hbb hfix
                · intro hle
                  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (pge i _ M' xi)
                  obtain ⟨M'', hM''S, hM''lt⟩ := exists_lt_of_csInf_lt hne
                    (lt_of_le_of_lt hle (lt_add_of_pos_right M' hε))
                  simp only [Set.mem_setOf_eq] at hM''S
                  rcases le_total M'' M' with h' | h'
                  · have := plip i (n + 1) M'' M' xi h'; linarith
                  · have := pmono i (n + 1) M' M'' xi h'; linarith
              have pconv : ∀ i n (xi : X i) (a b M1 M2 : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
                  phiU B i xi n (a * M1 + b * M2) ≤ a * phiU B i xi n M1 + b * phiU B i xi n M2 := by
                intro i n
                induction n with
                | zero => intro xi a b M1 M2 _ _ _; simp [phiU]
                | succ n ih =>
                  intro xi a b M1 M2 ha hb hab
                  simp only [phiU]
                  haveI := B.U_nonempty i
                  haveI := B.P_markov i
                  set S1 := ⨆ u : U i, (B.R i xi u + B.β * ∫ y, phiU B i y n M1 ∂(B.P i (xi, u)))
                  set S2 := ⨆ u : U i, (B.R i xi u + B.β * ∫ y, phiU B i y n M2 ∂(B.P i (xi, u)))
                  have e1 := le_max_left M1 S1
                  have e2 := le_max_left M2 S2
                  have e3 := le_max_right M1 S1
                  have e4 := le_max_right M2 S2
                  refine max_le (by nlinarith) (ciSup_le fun u => ?_)
                  have hs1 : B.R i xi u + B.β * ∫ y, phiU B i y n M1 ∂(B.P i (xi, u)) ≤ S1 :=
                    le_ciSup (pbdd i n M1 xi) u
                  have hs2 : B.R i xi u + B.β * ∫ y, phiU B i y n M2 ∂(B.P i (xi, u)) ≤ S2 :=
                    le_ciSup (pbdd i n M2 xi) u
                  have hI : ∫ y, phiU B i y n (a * M1 + b * M2) ∂(B.P i (xi, u)) ≤
                      a * ∫ y, phiU B i y n M1 ∂(B.P i (xi, u)) + b * ∫ y, phiU B i y n M2 ∂(B.P i (xi, u)) := by
                    have := integral_mono (g := fun y => a * phiU B i y n M1 + b * phiU B i y n M2)
                      (pint i n _ xi u) (((pint i n M1 xi u).const_mul a).add ((pint i n M2 xi u).const_mul b))
                      fun y => ih y a b M1 M2 ha hb hab
                    rw [integral_add (f := fun y => a * phiU B i y n M1) (g := fun y => b * phiU B i y n M2)
                      ((pint i n M1 xi u).const_mul a) ((pint i n M2 xi u).const_mul b),
                      integral_const_mul, integral_const_mul] at this
                    exact this
                  have hb0 := B.β_nonneg
                  have : B.R i xi u = a * B.R i xi u + b * B.R i xi u := by rw [← add_mul, hab, one_mul]
                  nlinarith [mul_le_mul_of_nonneg_left hI hb0, mul_le_mul_of_nonneg_left hs1 ha,
                    mul_le_mul_of_nonneg_left hs2 hb, mul_le_mul_of_nonneg_left e3 ha,
                    mul_le_mul_of_nonneg_left e4 hb]
              have pconvOn : ∀ i n (xi : X i), ConvexOn ℝ Set.univ (fun m => phiU B i xi n m) := by
                intro i n xi
                refine ⟨convex_univ, fun M1 _ M2 _ a b ha hb hab => ?_⟩
                simpa [smul_eq_mul] using pconv i n xi a b M1 M2 ha hb hab
              have hgoodF : ∀ i (z : X i) n, ConvexOn ℝ Set.univ (fun m => phiU B i z n m) ∧
                  Monotone (fun m => phiU B i z n m) ∧
                  (∀ m1 m2, m1 ≤ m2 → phiU B i z n m2 ≤ phiU B i z n m1 + (m2 - m1)) ∧
                  (∀ m, m ≤ phiU B i z n m) ∧ (∀ m, B.K ≤ m → phiU B i z n m = m) := fun i z n =>
                ⟨pconvOn i n z, fun a b hab => pmono i n a b z hab, fun m1 m2 h => plip i n m1 m2 z h,
                  fun m => pge i n m z, fun m hm => pK i n m z hm⟩
              have hfixF : ∀ j (z : X j) n m, (n = 0 ∨ indexU B j z n ≤ m) → phiU B j z n m = m := by
                intro j z n m hn
                rcases hn with hn | hn
                · subst hn; simp [phiU]
                · rcases n with _ | k
                  · simp [phiU]
                  · exact (pidx j k z m).mpr hn
              have hLhF : ∀ i (z : X i) n m, m ≤ indexU B i z (n + 1) →
                  B.R i z (h i z (n + 1)) + B.β * ∫ y, phiU B i y n m ∂(B.P i (z, h i z (n + 1))) =
                    phiU B i z (n + 1) m := by
                intro i z n m hm
                haveI := B.U_nonempty i
                refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε => ?_)
                · simp only [phiU]
                  exact le_trans (le_ciSup (pbdd i n m z) _) (le_max_right _ _)
                have hm' : m - ε < indexU B i z (n + 1) := by linarith
                have hlt : m - ε < phiU B i z (n + 1) (m - ε) := by
                  rcases lt_or_eq_of_le (pge i (n + 1) (m - ε) z) with h1 | h1
                  · exact h1
                  · exfalso; have := (pidx i n z (m - ε)).mp h1.symm; linarith
                have hopt := hh i z n (m - ε) hlt
                have hphi : phiU B i z (n + 1) (m - ε) = ⨆ u : U i, (B.R i z u + B.β *
                    ∫ y, phiU B i y n (m - ε) ∂(B.P i (z, u))) := by
                  have e : phiU B i z (n + 1) (m - ε) = max (m - ε) (⨆ u : U i, (B.R i z u + B.β *
                    ∫ y, phiU B i y n (m - ε) ∂(B.P i (z, u)))) := by simp only [phiU]
                  rw [e] at hlt ⊢
                  exact max_eq_right (le_of_lt (lt_of_not_ge fun hc => by
                    rw [max_eq_left hc] at hlt; exact lt_irrefl _ hlt))
                have hmonoL : B.R i z (h i z (n + 1)) + B.β * ∫ y, phiU B i y n (m - ε) ∂(B.P i (z, h i z (n + 1))) ≤
                    B.R i z (h i z (n + 1)) + B.β * ∫ y, phiU B i y n m ∂(B.P i (z, h i z (n + 1))) :=
                  add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono
                    (pint i n (m - ε) z _) (pint i n m z _)
                    fun y => pmono i n (m - ε) m y (by linarith)) B.β_nonneg) _
                have hl := plip i (n + 1) (m - ε) m z (by linarith)
                linarith
              have KEYF : ∀ (z : ∀ j, X j) (s' : Fin N → ℕ) (i : Fin N),
                  (M ≤ FhatU B z s' M ∧ FhatU B z s' M ≤ max M B.K) ∧
                  Measurable (fun y => FhatU B (Function.update z i y) (decr s' i) M) ∧
                  (0 < s' i → ∀ u, B.R i (z i) u + B.β * ∫ y, FhatU B (Function.update z i y) (decr s' i) M
                    ∂(B.P i (z i, u)) ≤ FhatU B z s' M) ∧
                  (0 < s' i → (∀ j, 0 < s' j → indexU B j (z j) (s' j) ≤ indexU B i (z i) (s' i)) →
                    M ≤ indexU B i (z i) (s' i) →
                    B.R i (z i) (h i (z i) (s' i)) + B.β * ∫ y, FhatU B (Function.update z i y) (decr s' i) M
                      ∂(B.P i (z i, h i (z i) (s' i))) = FhatU B z s' M) := by
                intro z s' i
                haveI := B.P_markov i
                obtain ⟨hQm, hQ01, hQA⟩ := QPROP (fun j m => phiU B j (z j) (s' j) m) i
                  (fun j => hgoodF j (z j) (s' j))
                set Q : ℝ → ℝ := fun m => ∏ j ∈ Finset.univ.erase i,
                  rderiv (fun m' => phiU B j (z j) (s' j) m') m with hQ
                have hQK : ∀ m, B.K ≤ m → Q m = 1 := hQA B.K (fun j _ y hy => pK j _ y (z j) hy)
                have hFz : FhatU B z s' M = B.K - ∫ m in M..B.K, Q m *
                    rderiv (fun m' => phiU B i (z i) (s' i) m') m := by
                  simp only [FhatU, hQ]
                  congr 1; refine intervalIntegral.integral_congr fun m _ => ?_
                  exact (Finset.prod_erase_mul _ (fun j => rderiv (fun m' => phiU B j (z j) (s' j) m') m)
                    (Finset.mem_univ i)).symm
                have hFu : ∀ y, FhatU B (Function.update z i y) (decr s' i) M = B.K - ∫ m in M..B.K, Q m *
                    rderiv (fun m' => phiU B i y (s' i - 1) m') m := by
                  intro y
                  simp only [FhatU, hQ]
                  congr 1; refine intervalIntegral.integral_congr fun m _ => ?_
                  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
                  simp only [decr, Function.update_self]
                  congr 1
                  exact Finset.prod_congr rfl fun j hj => by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
                      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = sInf {m | M ≤ m ∧ (t < Q m ∨ max M B.K ≤ m)} :=
                  ⟨_, fun t => rfl⟩
                have CU := fun u : U i => CORE i (B.P i (z i, u)) (B.R i (z i) u) M
                  (indexU B i (z i) (s' i)) Q (fun m => phiU B i (z i) (s' i) m) c
                  (fun y m => phiU B i y (s' i - 1) m) hQm hQ01 hQK (hgoodF i (z i) (s' i))
                  (fun y => hgoodF i y (s' i - 1)) (fun m => hphi i (s' i - 1) m) hc
                obtain ⟨u0⟩ := B.U_nonempty i
                refine ⟨?_, ?_, ?_, ?_⟩
                · rw [hFz]; exact (CU u0).2.2.1
                · simp_rw [hFu]; exact (CU u0).1
                · intro hpos u
                  obtain ⟨n, hn⟩ : ∃ n, s' i = n + 1 := ⟨s' i - 1, by omega⟩
                  simp_rw [hFu]; rw [hFz]
                  refine (CU u).2.2.2.1 fun m _ => ?_
                  simp only [hn, Nat.add_sub_cancel, phiU]
                  haveI := B.U_nonempty i
                  exact le_trans (le_ciSup (pbdd i n m (z i)) u) (le_max_right _ _)
                · intro hpos hmax hMi
                  obtain ⟨n, hn⟩ : ∃ n, s' i = n + 1 := ⟨s' i - 1, by omega⟩
                  simp_rw [hFu]; rw [hFz]
                  refine (CU (h i (z i) (s' i))).2.2.2.2 (hQA _ fun j _ y hy => ?_) fun m _ hm2 => ?_
                  · rcases Nat.eq_zero_or_pos (s' j) with h0 | h0
                    · exact hfixF j (z j) (s' j) y (Or.inl h0)
                    · exact hfixF j (z j) (s' j) y (Or.inr (le_trans (hmax j h0) hy))
                  · rw [max_eq_right hMi] at hm2
                    simp only [hn, Nat.add_sub_cancel]
                    rw [hn] at hm2
                    exact hLhF i (z i) n m hm2
              have FBND : ∀ z s', M ≤ FhatU B z s' M := by
                intro z s'
                rcases isEmpty_or_nonempty (Fin N) with hN | hN
                · have := FHM (fun j m => phiU B j (z j) (s' j) m) M (fun j => hgoodF j (z j) (s' j))
                    (fun j => (IsEmpty.false j).elim)
                  exact le_of_eq this.symm
                · exact (KEYF z s' (Classical.arbitrary _)).1.1
              have FRET : ∀ z s', (∀ j, 0 < s' j → indexU B j (z j) (s' j) ≤ M) → FhatU B z s' M = M := by
                intro z s' hall
                exact FHM (fun j m => phiU B j (z j) (s' j) m) M (fun j => hgoodF j (z j) (s' j))
                  fun j y hy => by
                    rcases Nat.eq_zero_or_pos (s' j) with h0 | h0
                    · exact hfixF j (z j) (s' j) y (Or.inl h0)
                    · exact hfixF j (z j) (s' j) y (Or.inr (le_trans (hall j h0) hy))
              have hG1 : ∀ n (z : ∀ j, X j) s', ∑ j, s' j = n → FuelU B n z s' M = FhatU B z s' M := by
                intro n
                induction n with
                | zero =>
                  intro z s' hs
                  have h0 : ∀ j, s' j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hs) j (Finset.mem_univ j)
                  rw [FRET z s' fun j hj => absurd (h0 j) (by omega)]
                  simp [FuelU]
                | succ n ih =>
                  intro z s' hs
                  simp only [FuelU]
                  unfold bellmanMax
                  split_ifs with hne
                  · have hcong : ∀ i ∈ active s', (⨆ u : U i, (B.R i (z i) u + B.β * ∫ y, FuelU B n
                        (Function.update z i y) (decr s' i) M ∂(B.P i (z i, u)))) =
                        ⨆ u : U i, (B.R i (z i) u + B.β * ∫ y, FhatU B
                        (Function.update z i y) (decr s' i) M ∂(B.P i (z i, u))) := by
                      intro i hi
                      have hi' : 0 < s' i := by simpa [active] using hi
                      have hsd : ∑ j, decr s' i j = n := by have := hsumdecr s' i hi'; omega
                      congr 1; funext u
                      congr 2
                      exact integral_congr_ae (Filter.Eventually.of_forall fun y => ih _ _ hsd)
                    rw [Finset.sup'_congr hne rfl hcong]
                    obtain ⟨i, hiA, hi⟩ := Finset.exists_max_image (active s')
                      (fun j => indexU B j (z j) (s' j)) hne
                    have hi' : 0 < s' i := by simpa [active] using hiA
                    haveI := B.U_nonempty i
                    have hbdd : ∀ i, 0 < s' i → BddAbove (Set.range fun u : U i => B.R i (z i) u + B.β *
                        ∫ y, FhatU B (Function.update z i y) (decr s' i) M ∂(B.P i (z i, u))) :=
                      fun i hi => ⟨FhatU B z s' M, by rintro _ ⟨u, rfl⟩; exact (KEYF z s' i).2.2.1 hi u⟩
                    refine le_antisymm (max_le ?_ (Finset.sup'_le _ _ fun j hj => ?_)) ?_
                    · exact FBND z s'
                    · have hj' : 0 < s' j := by simpa [active] using hj
                      haveI := B.U_nonempty j
                      exact ciSup_le fun u => (KEYF z s' j).2.2.1 hj' u
                    · by_cases hMi : M ≤ indexU B i (z i) (s' i)
                      · rw [← (KEYF z s' i).2.2.2 hi' (fun j hj => hi j (by simp [active, hj])) hMi]
                        refine le_trans ?_ (le_max_right _ _)
                        refine le_trans (le_ciSup (hbdd i hi') (h i (z i) (s' i))) ?_
                        exact Finset.le_sup' (fun i => ⨆ u : U i, (B.R i (z i) u + B.β * ∫ y, FhatU B
                          (Function.update z i y) (decr s' i) M ∂(B.P i (z i, u)))) hiA
                      · push_neg at hMi
                        rw [FRET z s' fun j hj => le_trans (hi j (by simp [active, hj])) hMi.le]
                        exact le_max_left _ _
                  · rw [FRET z s' fun j hj => absurd ⟨j, by simp [active, hj]⟩ hne]
              have hFFh : ∀ z s', FU B z s' M = FhatU B z s' M := fun z s' => hG1 _ z s' rfl
              refine ⟨hFFh x s, ?_, hupper⟩
              intro _ σ _ hrule
              have hG2 : ∀ n (z : ∀ j, X j) s', ∑ j, s' j = n →
                  polValueUFuel B σ (indexControl h) n z s' M = FhatU B z s' M := by
                intro n
                induction n with
                | zero =>
                  intro z s' hs
                  have h0 : ∀ j, s' j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hs) j (Finset.mem_univ j)
                  rw [FRET z s' fun j hj => absurd (h0 j) (by omega)]
                  simp [polValueUFuel]
                | succ n ih =>
                  intro z s' hs
                  obtain ⟨hsome, hnone⟩ := hrule z s' M
                  simp only [polValueUFuel]
                  rcases hσ : σ z s' M with _ | i
                  · exact (FRET z s' (hnone hσ)).symm
                  · obtain ⟨hi', hmax, hMi⟩ := hsome i hσ
                    dsimp only
                    rw [if_pos hi']
                    have hsd : ∑ j, decr s' i j = n := by have := hsumdecr s' i hi'; omega
                    have e1 : (fun y => polValueUFuel B σ (indexControl h) n (Function.update z i y)
                        (decr s' i) M) = fun y => FhatU B (Function.update z i y) (decr s' i) M :=
                      funext fun y => ih _ _ hsd
                    simp only [indexControl]
                    rw [e1]
                    exact (KEYF z s' i).2.2.2 hi' hmax hMi.le
              rw [hFFh x s]
              exact hG2 _ x s rfl
            · intro _ F φ h hF hφ hh x M
              -- abstract contraction principle
              have contr : ∀ {Y : Type _} (f g : Y → ℝ), (∃ C, ∀ z, |f z| ≤ C) → (∃ C, ∀ z, |g z| ≤ C) →
                  (∀ d : ℝ, 0 ≤ d → (∀ z, f z ≤ g z + d) → ∀ z, f z ≤ g z + B.β * d) → ∀ z, f z ≤ g z := by
                intro Y f g ⟨Cf, hCf⟩ ⟨Cg, hCg⟩ hT z0
                have hbdd : BddAbove (Set.range fun z => f z - g z) :=
                  ⟨Cf + Cg, by rintro _ ⟨z, rfl⟩; linarith [(abs_le.mp (hCf z)).2, (abs_le.mp (hCg z)).1]⟩
                haveI : Nonempty Y := ⟨z0⟩
                set d := max 0 (⨆ z, f z - g z) with hd
                have hd0 : 0 ≤ d := le_max_left _ _
                have h1 : ∀ z, f z ≤ g z + d := fun z => by
                  have := le_ciSup hbdd z; have := le_max_right 0 (⨆ z, f z - g z); linarith
                have h2 := hT d hd0 h1
                have h3 : (⨆ z, f z - g z) ≤ B.β * d := ciSup_le fun z => by linarith [h2 z]
                have h4 : d ≤ B.β * d := max_le (by have := B.β_nonneg; positivity) h3
                have h5 : d ≤ 0 := by nlinarith [B.β_lt_one]
                linarith [h1 z0]
              -- integrability helper
              have hintg : ∀ {Y : Type _} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
                  (f : Y → ℝ), Measurable f → (∃ C, ∀ z, |f z| ≤ C) → Integrable f μ := by
                intro Y _ μ _ f hf ⟨C, hC⟩
                exact Integrable.of_bound (C := C) hf.aestronglyMeasurable
                  (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
              -- one-project comparison
              have cmp1 : ∀ i (M' : ℝ) (ψ : X i → ℝ), Measurable ψ → (∃ C, ∀ z, |ψ z| ≤ C) →
                  (∀ z, M' ≤ ψ z) → (∀ z u, Lop1U B i u ψ z ≤ ψ z) → ∀ z, φ i z M' ≤ ψ z := by
                intro i M' ψ hψm hψb hψM hψL
                obtain ⟨hm, hb, he⟩ := hφ i M'
                refine contr (fun z => φ i z M') ψ hb hψb ?_
                intro d hd hle z
                rw [he z]
                haveI := B.U_nonempty i
                haveI := B.P_markov i
                refine max_le (by linarith [hψM z, mul_nonneg B.β_nonneg hd]) (ciSup_le fun u => ?_)
                have hi1 := hintg (B.P i (z, u)) _ hm hb
                have hi2 := hintg (B.P i (z, u)) _ hψm hψb
                have : ∫ y, φ i y M' ∂(B.P i (z, u)) ≤ ∫ y, ψ y ∂(B.P i (z, u)) + d := by
                  have := integral_mono hi1 (hi2.add (integrable_const d)) hle
                  simpa [integral_add hi2 (integrable_const d)] using this
                have hL := hψL z u
                unfold Lop1U at hL ⊢
                nlinarith [B.β_nonneg]
              have hge : ∀ i z M', M' ≤ φ i z M' := fun i z M' => by
                rw [(hφ i M').2.2 z]; exact le_max_left _ _
              have hLle : ∀ i M' z u, Lop1U B i u (fun z => φ i z M') z ≤ φ i z M' := by
                intro i M' z u
                obtain ⟨hm, ⟨C, hC⟩, he⟩ := hφ i M'
                haveI := B.P_markov i
                have hbdd : BddAbove (Set.range fun u => Lop1U B i u (fun z => φ i z M') z) := by
                  refine ⟨B.K * (1 - B.β) + B.β * C, ?_⟩
                  rintro _ ⟨u, rfl⟩
                  have h1 : ∫ y, φ i y M' ∂(B.P i (z, u)) ≤ C := by
                    have := integral_mono (hintg (B.P i (z, u)) _ hm ⟨C, hC⟩) (integrable_const C)
                      (fun y => (abs_le.mp (hC y)).2)
                    simpa using this
                  have := (B.bound i z u).2
                  unfold Lop1U
                  nlinarith [B.β_nonneg]
                rw [he z]
                exact le_trans (le_ciSup hbdd u) (le_max_right _ _)
              have hmono : ∀ i z M1 M2, M1 ≤ M2 → φ i z M1 ≤ φ i z M2 := by
                intro i z M1 M2 h12
                exact cmp1 i M1 (fun z => φ i z M2) (hφ i M2).1 (hφ i M2).2.1
                  (fun z => le_trans h12 (hge i z M2)) (fun z u => hLle i M2 z u) z
              have hlip : ∀ i z M1 M2, M1 ≤ M2 → φ i z M2 - M2 ≤ φ i z M1 - M1 := by
                intro i z M1 M2 h12
                obtain ⟨hm, ⟨C, hC⟩, he⟩ := hφ i M1
                haveI := B.P_markov i
                have := cmp1 i M2 (fun z => φ i z M1 + (M2 - M1)) (hm.add_const _)
                  ⟨C + |M2 - M1|, fun z => by
                    have := abs_add_le (φ i z M1) (M2 - M1); linarith [hC z]⟩
                  (fun z => by linarith [hge i z M1])
                  (fun z u => by
                    have hL := hLle i M1 z u
                    have hi := hintg (B.P i (z, u)) _ hm ⟨C, hC⟩
                    unfold Lop1U at hL ⊢
                    rw [integral_add hi (integrable_const _)]
                    simp only [integral_const, probReal_univ, one_smul]
                    nlinarith [B.β_nonneg, B.β_lt_one]) z
                linarith
              have hS : ∀ i z, ∃ M0, φ i z M0 = M0 := by
                intro i z
                refine ⟨|B.K|, le_antisymm ?_ (hge i z _)⟩
                haveI := B.P_markov i
                exact cmp1 i |B.K| (fun _ => |B.K|) measurable_const ⟨|B.K|, fun _ => by simp⟩
                  (fun _ => le_rfl) (fun z u => by
                    unfold Lop1U
                    simp only [integral_const, probReal_univ, one_smul]
                    have := (B.bound i z u).2
                    have := le_abs_self B.K
                    nlinarith [B.β_nonneg, B.β_lt_one]) z
              have hFphi : ∀ i (M' : ℝ) z, φ i (z i) M' ≤ F z M' := by
                intro i M'
                obtain ⟨hFm', hFb', hFe'⟩ := hF M'
                obtain ⟨hm, hb, he⟩ := hφ i M'
                refine contr (fun z => φ i (z i) M') (fun z => F z M')
                  (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun z => hC _⟩) hFb' ?_
                intro d hd hle z
                rw [he (z i)]
                haveI := B.U_nonempty i
                haveI := B.P_markov i
                have hFz := hFe' z
                refine max_le (by rw [hFz]; linarith [le_max_left M' (Finset.univ.sup' Finset.univ_nonempty
                  (fun i => ⨆ u : U i, LopU B i u (fun z => F z M') z)), mul_nonneg B.β_nonneg hd]) (ciSup_le fun u => ?_)
                have hm1 : Measurable fun y => F (Function.update z i y) M' := hFm'.comp (measurable_update z)
                have hi1 := hintg (B.P i (z i, u)) _ hm1
                  (by obtain ⟨C, hC⟩ := hFb'; exact ⟨C, fun y => hC _⟩)
                have hi2 := hintg (B.P i (z i, u)) _ hm hb
                have hI : ∫ y, φ i y M' ∂(B.P i (z i, u)) ≤ ∫ y, F (Function.update z i y) M' ∂(B.P i (z i, u)) + d := by
                  have := integral_mono (g := fun y => F (Function.update z i y) M' + d) hi2 (hi1.add (integrable_const d))
                    (fun y => by have := hle (Function.update z i y); simpa using this)
                  rw [integral_add (f := fun y => F (Function.update z i y) M') (g := fun _ => d) hi1
                    (integrable_const _)] at this
                  simpa using this
                have hbddF : BddAbove (Set.range fun u : U i => LopU B i u (fun z => F z M') z) := by
                  obtain ⟨C, hC⟩ := hFb'
                  refine ⟨B.K * (1 - B.β) + B.β * C, ?_⟩
                  rintro _ ⟨u, rfl⟩
                  have h1 : ∫ y, F (Function.update z i y) M' ∂(B.P i (z i, u)) ≤ C := by
                    have := integral_mono (hintg (B.P i (z i, u)) _ hm1 ⟨C, fun y => hC _⟩) (integrable_const C)
                      (fun y => (abs_le.mp (hC _)).2)
                    simpa using this
                  have := (B.bound i (z i) u).2
                  unfold LopU
                  nlinarith [B.β_nonneg]
                have hFge : LopU B i u (fun z => F z M') z ≤ F z M' := by
                  rw [hFz]
                  refine le_trans (le_ciSup hbddF u) (le_trans ?_ (le_max_right _ _))
                  exact Finset.le_sup' (f := fun i => ⨆ u : U i, LopU B i u (fun z => F z M') z) (Finset.mem_univ i)
                unfold LopU at hFge
                unfold Lop1U
                nlinarith [B.β_nonneg]
              have hret' : ∀ (x : ∀ j, X j) (M : ℝ), (∀ j, indexInf (φ j) (x j) ≤ M) → ∀ j, φ j (x j) M = M := by
                intro x M hidx
                have hretire : ∀ j, φ j (x j) M = M := by
                  intro j
                  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hge j _ M)
                  obtain ⟨M0, hM0⟩ := hS j (x j)
                  obtain ⟨M', hM'S, hM'lt⟩ := exists_lt_of_csInf_lt (s := {M : ℝ | φ j (x j) M = M})
                    ⟨M0, hM0⟩ (lt_of_le_of_lt (hidx j) (lt_add_of_pos_right M hε))
                  simp only [Set.mem_setOf_eq] at hM'S
                  rcases le_total M' M with h | h
                  · have := hlip j (x j) M' M h; linarith
                  · have := hmono j (x j) M M' h; linarith
                exact hretire
              have hFG' : ∀ (M : ℝ) (z : ∀ j, X j), F z M ≤ M + ∑ i, (φ i (z i) M - M) := by
                intro M
                obtain ⟨G, hGdef⟩ : ∃ G : (∀ j, X j) → ℝ, ∀ z, G z = M + ∑ i, (φ i (z i) M - M) := ⟨_, fun _ => rfl⟩
                have hGge : ∀ z i, φ i (z i) M ≤ G z := by
                  intro z i
                  have := Finset.single_le_sum (f := fun i => φ i (z i) M - M)
                    (fun j _ => by linarith [hge j (z j) M]) (Finset.mem_univ i)
                  rw [hGdef]; linarith
                have hGupd : ∀ z i (y : X i), G (Function.update z i y) = φ i y M + (G z - φ i (z i) M) := by
                  intro z i y
                  rw [hGdef, hGdef]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                  rw [Function.update_self]
                  have : ∑ j ∈ Finset.univ.erase i, (φ j (Function.update z i y j) M - M) =
                      ∑ j ∈ Finset.univ.erase i, (φ j (z j) M - M) :=
                    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                  rw [this]; ring
                have hGb : ∃ C, ∀ z, |G z| ≤ C := by
                  choose C hC using fun i => (hφ i M).2.1
                  refine ⟨|M| + ∑ i, (C i + |M|), fun z => ?_⟩
                  rw [hGdef]
                  have h1 := abs_add_le M (∑ i, (φ i (z i) M - M))
                  have h2 := Finset.abs_sum_le_sum_abs (fun i => φ i (z i) M - M) Finset.univ
                  have h3 : ∑ i, |φ i (z i) M - M| ≤ ∑ i, (C i + |M|) :=
                    Finset.sum_le_sum fun i _ => le_trans (abs_sub _ _) (add_le_add (hC i _) le_rfl)
                  linarith
                obtain ⟨hFm, hFb, hFe⟩ := hF M
                have hFG : ∀ z, F z M ≤ G z := by
                  refine contr (fun z => F z M) G hFb hGb ?_
                  intro d hd hle z
                  rw [hFe z]
                  refine max_le ?_ (Finset.sup'_le _ _ fun i _ => ?_)
                  · have := hGge z ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
                    have := hge _ (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) M
                    nlinarith [B.β_nonneg]
                  haveI := B.U_nonempty i
                  haveI := B.P_markov i
                  refine ciSup_le fun u => ?_
                  have hm1 : Measurable fun y => F (Function.update z i y) M := hFm.comp (measurable_update z)
                  have hi1 := hintg (B.P i (z i, u)) _ hm1
                    (by obtain ⟨C, hC⟩ := hFb; exact ⟨C, fun y => hC _⟩)
                  have hi2 := hintg (B.P i (z i, u)) _ (hφ i M).1 (hφ i M).2.1
                  have hint : ∫ y, F (Function.update z i y) M ∂(B.P i (z i, u)) ≤
                      ∫ y, φ i y M ∂(B.P i (z i, u)) + (G z - φ i (z i) M) + d := by
                    have := integral_mono (g := fun y => φ i y M + (G z - φ i (z i) M) + d) hi1
                      ((hi2.add (integrable_const (G z - φ i (z i) M))).add
                      (integrable_const d)) (fun y => by have := hle (Function.update z i y); rw [hGupd] at this; simpa using this)
                    rw [integral_add (f := fun y => φ i y M + (G z - φ i (z i) M)) (g := fun _ => d)
                        (hi2.add (integrable_const _)) (integrable_const _),
                      integral_add (f := fun y => φ i y M) (g := fun _ => (G z - φ i (z i) M)) hi2 (integrable_const _)] at this
                    simpa using this
                  have hL := hLle i M (z i) u
                  have hr := hGge z i
                  unfold LopU
                  unfold Lop1U at hL
                  nlinarith [B.β_nonneg, B.β_lt_one]
                intro z; rw [← hGdef z]; exact hFG z
              have hKfix : ∀ i z m, B.K ≤ m → φ i z m = m := by
                intro i z m hK
                refine le_antisymm ?_ (hge i z m)
                haveI := B.P_markov i
                exact cmp1 i m (fun _ => m) measurable_const ⟨|m|, fun _ => le_rfl⟩ (fun _ => le_rfl)
                  (fun z u => by
                    unfold Lop1U
                    simp only [integral_const, probReal_univ, one_smul]
                    have := (B.bound i z u).2
                    nlinarith [B.β_nonneg, B.β_lt_one]) z
              have hconv : ∀ i z, ConvexOn ℝ Set.univ (φ i z) := by
                intro i z
                refine ⟨convex_univ, fun M1 _ M2 _ a b ha hb hab => ?_⟩
                simp only [smul_eq_mul]
                obtain ⟨hm1, ⟨C1, hC1⟩, _⟩ := hφ i M1
                obtain ⟨hm2, ⟨C2, hC2⟩, _⟩ := hφ i M2
                haveI := B.P_markov i
                refine cmp1 i (a * M1 + b * M2) (fun z => a * φ i z M1 + b * φ i z M2)
                  ((hm1.const_mul a).add (hm2.const_mul b))
                  ⟨a * C1 + b * C2, fun z => by
                    calc |a * φ i z M1 + b * φ i z M2| ≤ |a * φ i z M1| + |b * φ i z M2| := abs_add_le _ _
                      _ = a * |φ i z M1| + b * |φ i z M2| := by
                          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
                      _ ≤ a * C1 + b * C2 := add_le_add (mul_le_mul_of_nonneg_left (hC1 z) ha)
                          (mul_le_mul_of_nonneg_left (hC2 z) hb)⟩
                  (fun z => by nlinarith [hge i z M1, hge i z M2])
                  (fun z u => ?_) z
                have h1 := hLle i M1 z u
                have h2 := hLle i M2 z u
                have hi1 := hintg (B.P i (z, u)) _ hm1 ⟨C1, hC1⟩
                have hi2 := hintg (B.P i (z, u)) _ hm2 ⟨C2, hC2⟩
                unfold Lop1U at h1 h2 ⊢
                rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul, integral_const_mul]
                have : B.R i z u = a * B.R i z u + b * B.R i z u := by rw [← add_mul, hab, one_mul]
                nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
              have hgood : ∀ i z, ConvexOn ℝ Set.univ (φ i z) ∧ Monotone (φ i z) ∧
                  (∀ m1 m2, m1 ≤ m2 → φ i z m2 ≤ φ i z m1 + (m2 - m1)) ∧ (∀ m, m ≤ φ i z m) ∧
                  (∀ m, B.K ≤ m → φ i z m = m) := fun i z =>
                ⟨hconv i z, fun a b hab => hmono i z a b hab, fun m1 m2 h => by linarith [hlip i z m1 m2 h],
                  fun m => hge i z m, fun m hm => hKfix i z m hm⟩
              have hidxfix : ∀ j z m, indexInf (φ j) z ≤ m → φ j z m = m := by
                intro j z m hidx
                refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hge j _ m)
                obtain ⟨M0, hM0⟩ := hS j z
                obtain ⟨M', hM'S, hM'lt⟩ := exists_lt_of_csInf_lt (s := {M : ℝ | φ j z M = M})
                  ⟨M0, hM0⟩ (lt_of_le_of_lt hidx (lt_add_of_pos_right m hε))
                simp only [Set.mem_setOf_eq] at hM'S
                rcases le_total M' m with h | h
                · have := hlip j z M' m h; linarith
                · have := hmono j z m M' h; linarith
              have hbbS : ∀ i z, BddBelow {m : ℝ | φ i z m = m} := fun i z => ⟨B.k, fun m hm => by
                by_contra hlt'
                push_neg at hlt'
                simp only [Set.mem_setOf_eq] at hm
                obtain ⟨u0⟩ := B.U_nonempty i
                haveI := B.U_nonempty i
                haveI := B.P_markov i
                obtain ⟨hm1, hb1, he1⟩ := hφ i m
                have hbd : BddAbove (Set.range fun u => Lop1U B i u (fun z => φ i z m) z) :=
                  ⟨φ i z m, by rintro _ ⟨u, rfl⟩; exact hLle i m z u⟩
                have h1 : Lop1U B i u0 (fun z => φ i z m) z ≤ φ i z m := by
                  rw [he1 z]; exact le_trans (le_ciSup hbd u0) (le_max_right _ _)
                have h2 : m ≤ ∫ y, φ i y m ∂(B.P i (z, u0)) := by
                  have := integral_mono (integrable_const m) (hintg (B.P i (z, u0)) _ hm1 hb1)
                    fun y => hge i y m
                  simpa using this
                have := (B.bound i z u0).1
                unfold Lop1U at h1
                nlinarith [B.β_nonneg, B.β_lt_one]⟩
              have hbelow : ∀ i z m, m < indexInf (φ i) z → m < φ i z m := by
                intro i z m hm
                rcases lt_or_eq_of_le (hge i z m) with h1 | h1
                · exact h1
                · exfalso; have := csInf_le (hbbS i z) h1.symm; exact absurd this (not_le.mpr hm)
              have hLh : ∀ i z m, m ≤ indexInf (φ i) z →
                  Lop1U B i (h i z) (fun y => φ i y m) z = φ i z m := by
                intro i z m hm
                refine le_antisymm (hLle i m z _) (le_of_forall_pos_le_add fun ε hε => ?_)
                have hm' : m - ε < indexInf (φ i) z := by linarith
                have hlt := hbelow i z (m - ε) hm'
                have hopt := hh i z (m - ε) hlt
                have hphi : φ i z (m - ε) = ⨆ u : U i, Lop1U B i u (fun y => φ i y (m - ε)) z := by
                  have := (hφ i (m - ε)).2.2 z
                  rw [this] at hlt ⊢
                  exact max_eq_right (le_of_lt (lt_of_not_ge fun hc => by
                    rw [max_eq_left hc] at hlt; exact lt_irrefl _ hlt))
                have hmonoL : Lop1U B i (h i z) (fun y => φ i y (m - ε)) z ≤
                    Lop1U B i (h i z) (fun y => φ i y m) z := by
                  haveI := B.P_markov i
                  unfold Lop1U
                  refine add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono
                    (hintg _ _ (hφ i (m - ε)).1 (hφ i (m - ε)).2.1) (hintg _ _ (hφ i m).1 (hφ i m).2.1)
                    fun y => hmono i y (m - ε) m (by linarith)) B.β_nonneg) _
                have hl := hlip i z (m - ε) m (by linarith)
                linarith
              set Fh : (∀ j, X j) → ℝ := fun z => B.K - ∫ m in M..B.K, ∏ j, rderiv (φ j (z j)) m with hFh
              have KEY : ∀ (z : ∀ j, X j) (i : Fin N) (u : U i),
                  Measurable (fun y => Fh (Function.update z i y)) ∧ (M ≤ Fh z ∧ Fh z ≤ max M B.K) ∧
                  LopU B i u Fh z ≤ Fh z ∧
                  ((∀ j, indexInf (φ j) (z j) ≤ indexInf (φ i) (z i)) → M ≤ indexInf (φ i) (z i) →
                    LopU B i (h i (z i)) Fh z = Fh z) := by
                intro z i u
                haveI := B.P_markov i
                obtain ⟨hQm, hQ01, hQA⟩ := QPROP (fun j => φ j (z j)) i (fun j => hgood j (z j))
                set Q : ℝ → ℝ := fun m => ∏ j ∈ Finset.univ.erase i, rderiv (φ j (z j)) m with hQ
                have hQK : ∀ m, B.K ≤ m → Q m = 1 := hQA B.K (fun j _ y hy => hKfix j (z j) y hy)
                have hFz : Fh z = B.K - ∫ m in M..B.K, Q m * rderiv (φ i (z i)) m := by
                  simp only [hFh, hQ]
                  congr 1; refine intervalIntegral.integral_congr fun m _ => ?_
                  exact (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
                have hFu : ∀ y, Fh (Function.update z i y) = B.K - ∫ m in M..B.K, Q m * rderiv (φ i y) m := by
                  intro y
                  simp only [hFh, hQ]
                  congr 1; refine intervalIntegral.integral_congr fun m _ => ?_
                  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
                  congr 1
                  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = sInf {m | M ≤ m ∧ (t < Q m ∨ max M B.K ≤ m)} :=
                  ⟨_, fun t => rfl⟩
                have CU := fun u : U i => CORE i (B.P i (z i, u)) (B.R i (z i) u) M (indexInf (φ i) (z i)) Q
                  (φ i (z i)) c (φ i) hQm hQ01 hQK (hgood i (z i)) (fun y => hgood i y) (fun m => (hφ i m).1) hc
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp_rw [hFu]; exact (CU u).1
                · rw [hFz]; exact (CU u).2.2.1
                · unfold LopU; simp_rw [hFu]; rw [hFz]
                  exact (CU u).2.2.2.1 fun m _ => hLle i m (z i) u
                · intro hmax hMi
                  unfold LopU; simp_rw [hFu]; rw [hFz]
                  refine (CU (h i (z i))).2.2.2.2
                    (hQA _ fun j _ y hy => hidxfix j (z j) y (le_trans (hmax j) hy)) fun m _ hm2 => ?_
                  rw [max_eq_right hMi] at hm2
                  exact hLh i (z i) m hm2
              obtain ⟨hFm, hFb, hFe⟩ := hF M
              have i0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
              have hFhb : ∃ C, ∀ z, |Fh z| ≤ C := ⟨|M| + |max M B.K|, fun z => by
                obtain ⟨_, ⟨h1, h2⟩, _⟩ := KEY z i0 (B.U_nonempty i0).some
                rw [abs_le]; constructor <;>
                  linarith [abs_nonneg M, abs_nonneg (max M B.K), neg_abs_le M, le_abs_self (max M B.K)]⟩
              have hint1 : ∀ z i u, Integrable (fun y => F (Function.update z i y) M) (B.P i (z i, u)) := by
                intro z i u
                haveI := B.P_markov i
                exact hintg _ _ (hFm.comp (measurable_update z))
                  (by obtain ⟨C, hC⟩ := hFb; exact ⟨C, fun y => hC _⟩)
              have hint2 : ∀ z i u, Integrable (fun y => Fh (Function.update z i y)) (B.P i (z i, u)) := by
                intro z i u
                haveI := B.P_markov i
                exact hintg _ _ (KEY z i u).1 (by obtain ⟨C, hC⟩ := hFhb; exact ⟨C, fun y => hC _⟩)
              have hLF : ∀ z i u, LopU B i u (fun z => F z M) z ≤ F z M := by
                intro z i u
                haveI := B.U_nonempty i
                haveI := B.P_markov i
                have hbddF : BddAbove (Set.range fun u : U i => LopU B i u (fun z => F z M) z) := by
                  obtain ⟨C, hC⟩ := hFb
                  refine ⟨B.K * (1 - B.β) + B.β * C, ?_⟩
                  rintro _ ⟨u, rfl⟩
                  have h1 : ∫ y, F (Function.update z i y) M ∂(B.P i (z i, u)) ≤ C := by
                    have := integral_mono (hint1 z i u) (integrable_const C) (fun y => (abs_le.mp (hC _)).2)
                    simpa using this
                  have := (B.bound i (z i) u).2
                  unfold LopU
                  nlinarith [B.β_nonneg]
                rw [hFe z]
                refine le_trans (le_ciSup hbddF u) (le_trans ?_ (le_max_right _ _))
                exact Finset.le_sup' (f := fun i => ⨆ u : U i, LopU B i u (fun z => F z M) z) (Finset.mem_univ i)
              have hFle : ∀ z, F z M ≤ Fh z := by
                refine contr (fun z => F z M) Fh hFb hFhb fun d hd hle z => ?_
                rw [hFe z]
                refine max_le (by linarith [(KEY z i0 (B.U_nonempty i0).some).2.1.1, mul_nonneg B.β_nonneg hd])
                  (Finset.sup'_le _ _ fun i _ => ?_)
                haveI := B.U_nonempty i
                haveI := B.P_markov i
                refine ciSup_le fun u => ?_
                have hk := (KEY z i u).2.2.1
                have hI : ∫ y, F (Function.update z i y) M ∂(B.P i (z i, u)) ≤
                    ∫ y, Fh (Function.update z i y) ∂(B.P i (z i, u)) + d := by
                  have := integral_mono (g := fun y => Fh (Function.update z i y) + d) (hint1 z i u) ((hint2 z i u).add (integrable_const d))
                    fun y => hle (Function.update z i y)
                  rw [integral_add (hint2 z i u) (integrable_const d)] at this
                  simpa using this
                unfold LopU at hk ⊢
                nlinarith [B.β_nonneg]
              have hFge : ∀ z, Fh z ≤ F z M := by
                refine contr Fh (fun z => F z M) hFhb hFb fun d hd hle z => ?_
                obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => indexInf (φ j) (z j))
                  Finset.univ_nonempty
                by_cases hMi : M ≤ indexInf (φ i) (z i)
                · rw [← (KEY z i (h i (z i))).2.2.2 (fun j => hi j (Finset.mem_univ j)) hMi]
                  have hk := hLF z i (h i (z i))
                  haveI := B.P_markov i
                  have hI : ∫ y, Fh (Function.update z i y) ∂(B.P i (z i, h i (z i))) ≤
                      ∫ y, F (Function.update z i y) M ∂(B.P i (z i, h i (z i))) + d := by
                    have := integral_mono (g := fun y => F (Function.update z i y) M + d) (hint2 z i (h i (z i))) ((hint1 z i (h i (z i))).add (integrable_const d))
                      fun y => hle (Function.update z i y)
                    rw [integral_add (hint1 z i (h i (z i))) (integrable_const d)] at this
                    simpa using this
                  unfold LopU at hk ⊢
                  nlinarith [B.β_nonneg]
                · push_neg at hMi
                  have hFhM : Fh z = M := FHM (fun j => φ j (z j)) M (fun j => hgood j (z j))
                    (fun j y hy => hidxfix j (z j) y (by linarith [hi j (Finset.mem_univ j)]))
                  rw [hFhM]
                  have := hFe z ▸ le_max_left M (Finset.univ.sup' Finset.univ_nonempty
                    (fun i => ⨆ u : U i, LopU B i u (fun z => F z M) z))
                  nlinarith [B.β_nonneg]
              have hFeq : ∀ z, F z M = Fh z := fun z => le_antisymm (hFle z) (hFge z)
              refine ⟨hFeq x, ?_, ?_⟩
              · intro i himax hMi
                have hfun : (fun z => F z M) = Fh := funext hFeq
                rw [hfun, hFeq x]
                exact ((KEY x i (h i (x i))).2.2.2 himax hMi).symm
              · intro hidx
                have := hFG' M x
                rw [Finset.sum_eq_zero (fun j _ => by rw [hret' x M hidx j, sub_self])] at this
                exact le_antisymm (by linarith) (by rw [(hF M).2.2 x]; exact le_max_left _ _)
