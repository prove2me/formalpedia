-- Prove2me | solution 1 for DynChoiceJEO.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:06:30.179336+00:00
-- url     : https://prove2.me/submissions/03dfefd5-1666-4b39-98ea-c66a58307a5d

import Mathlib
import Definitions.hex_39.hex_fc.Def_DynChoiceJEO_epsCirc
import Definitions.hex_52.hex_eb.Def_DynChoiceJEO_epsBullet

open Filter Topology

namespace DynChoiceJEO.Supplement

/-- **Theorem 2: the data errors vanish.**
Ho-Nguyen & Kılınç-Karzan, *Dynamic Data-Driven Estimation of Non-Parametric Choice Models*,
arXiv:1702.05702v5, Theorem 2, pp.11–12: "Suppose that Assumption 1 holds, and that {θ_t}_{t≥1} is chosen
so that θ_t ≥ 0 for all t ≥ 1, Θ_T = ∑_{t∈[T]} θ_t → ∞. Then, whenever p_t → p for any fixed p,
lim sup_{T→∞} [ϵ◦({x_t;p_t,θ_t}_{t∈[T]};p) + ϵ•({y_t;p_t,θ_t}_{t∈[T]};p)]
≤ lim_{T→∞} (2L_Ψ/Θ_T) ∑_{t∈[T]} θ_t‖p_t − p‖ = 0."
Assumption 1, p.11: "Fix a norm ‖·‖ on the data vectors p. There exists a constant L_Ψ < ∞ such
that for any (x,y) ∈ X × Y and data p,p′, we have |Ψ(x,y;p) − Ψ(x,y;p′)| ≤ L_Ψ‖p − p′‖."

**Formalization Note** The data vectors live in a real normed space `P`, and `D` is the parameter
space. The sequences are indexed by `t ≥ 1` (index `0` unused) and do not depend on `T`; the
published `epsCirc`, `epsBullet` are applied to their restrictions, `i : Fin T` standing for
`t = i + 1`. The conclusion has two clauses: the bounding sequence tends to `0`, and the limit
superior (in `EReal`) of `ε° + ε•` is at most that limit `0`. No boundedness hypothesis on the
suprema is needed, since Assumption 1 bounds both images. The standing convexity and compactness
assumptions of §3 are not used and are omitted. -/
theorem theorem_2_p2o_stage3 {N k : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (D : Set P) (X : Set (Fin N → ℝ)) (Y : Set (Fin k → ℝ))
    (Ψ : (Fin N → ℝ) → (Fin k → ℝ) → P → ℝ) (LΨ : ℝ)
    (hLip : ∀ x ∈ X, ∀ y ∈ Y, ∀ q ∈ D, ∀ q' ∈ D, |Ψ x y q - Ψ x y q'| ≤ LΨ * ‖q - q'‖)
    (x : ℕ → Fin N → ℝ) (y : ℕ → Fin k → ℝ)
    (hx : ∀ t, 1 ≤ t → x t ∈ X) (hy : ∀ t, 1 ≤ t → y t ∈ Y)
    (θ : ℕ → ℝ) (hθ : ∀ t, 1 ≤ t → 0 ≤ θ t)
    (hΘ : Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc 1 T, θ t) atTop atTop)
    (pt : ℕ → P) (p : P) (hpt : ∀ t, 1 ≤ t → pt t ∈ D) (hp : p ∈ D)
    (hconv : Tendsto pt atTop (𝓝 p)) :
    Tendsto
        (fun T : ℕ => 2 * LΨ / (∑ t ∈ Finset.Icc 1 T, θ t) *
          ∑ t ∈ Finset.Icc 1 T, θ t * ‖pt t - p‖)
        atTop (𝓝 0) ∧
      limsup
        (fun T : ℕ =>
          ((DynChoiceJEO.epsCirc Ψ Y (fun i : Fin T => x (i + 1)) (fun i => pt (i + 1))
              (fun i => θ (i + 1)) p
            + DynChoiceJEO.epsBullet Ψ X (fun i : Fin T => y (i + 1)) (fun i => pt (i + 1))
              (fun i => θ (i + 1)) p : ℝ) : EReal))
        atTop ≤ 0 := by
          have hIcc : ∀ n : ℕ, Finset.Icc 1 n = Finset.Ioc 0 n := by
            intro n; ext t; simp; omega
          have hratio : Tendsto (fun T : ℕ => (∑ t ∈ Finset.Icc 1 T, θ t * ‖pt t - p‖) /
              (∑ t ∈ Finset.Icc 1 T, θ t)) atTop (𝓝 0) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hconv (ε / 2) (by linarith)
            set C := ∑ t ∈ Finset.Ioc 0 M, θ t * ‖pt t - p‖ with hC
            have hC0 : 0 ≤ C := Finset.sum_nonneg (fun t ht => by
              simp at ht; exact mul_nonneg (hθ t (by omega)) (norm_nonneg _))
            obtain ⟨N1, hN1⟩ := (tendsto_atTop.mp hΘ) (2 * C / ε + 1) |> eventually_atTop.mp
            refine ⟨max N1 M, fun n hn => ?_⟩
            have hn1 : N1 ≤ n := le_of_max_le_left hn
            have hnM : M ≤ n := le_of_max_le_right hn
            have hΘn := hN1 n hn1
            have h2C : 0 ≤ 2 * C / ε := by positivity
            have hpos : 0 < ∑ t ∈ Finset.Icc 1 n, θ t := by linarith
            rw [hIcc] at hΘn hpos ⊢
            have hsplit := Finset.sum_Ioc_consecutive (fun t => θ t * ‖pt t - p‖) (Nat.zero_le M) hnM
            have htail : ∑ t ∈ Finset.Ioc M n, θ t * ‖pt t - p‖ ≤ ε / 2 * ∑ t ∈ Finset.Ioc 0 n, θ t := by
              rw [Finset.mul_sum]
              calc ∑ t ∈ Finset.Ioc M n, θ t * ‖pt t - p‖ ≤ ∑ t ∈ Finset.Ioc M n, ε / 2 * θ t := by
                    apply Finset.sum_le_sum
                    intro t ht
                    simp at ht
                    have := hM t (by omega)
                    rw [dist_eq_norm] at this
                    have := hθ t (by omega)
                    nlinarith
                _ ≤ ∑ t ∈ Finset.Ioc 0 n, ε / 2 * θ t := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg
                    · intro t ht; simp at ht ⊢; omega
                    · intro t ht _; simp at ht; have := hθ t (by omega); positivity
            have hS0 : 0 ≤ ∑ t ∈ Finset.Ioc 0 n, θ t * ‖pt t - p‖ := Finset.sum_nonneg (fun t ht => by
              simp at ht; exact mul_nonneg (hθ t (by omega)) (norm_nonneg _))
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hS0 hpos.le), div_lt_iff₀ hpos]
            have : 2 * C / ε * ε = 2 * C := by field_simp
            nlinarith
          have hc : Tendsto
                (fun T : ℕ => 2 * LΨ / (∑ t ∈ Finset.Icc 1 T, θ t) *
                  ∑ t ∈ Finset.Icc 1 T, θ t * ‖pt t - p‖)
                atTop (𝓝 0) := by
            have := hratio.const_mul (2 * LΨ)
            rw [mul_zero] at this
            refine this.congr (fun T => ?_)
            ring
          refine ⟨hc, ?_⟩
          have hsum : ∀ (f : ℕ → ℝ) (T : ℕ), ∑ i : Fin T, f (↑i + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
            intro f T
            rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) T]
            induction T with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
          set c := fun T : ℕ => 2 * LΨ / (∑ t ∈ Finset.Icc 1 T, θ t) *
                  ∑ t ∈ Finset.Icc 1 T, θ t * ‖pt t - p‖ with hcdef
          have hbound : ∀ T : ℕ, DynChoiceJEO.epsCirc Ψ Y (fun i : Fin T => x (i + 1)) (fun i => pt (i + 1))
                      (fun i => θ (i + 1)) p
                    + DynChoiceJEO.epsBullet Ψ X (fun i : Fin T => y (i + 1)) (fun i => pt (i + 1))
                      (fun i => θ (i + 1)) p ≤ 2 * max (c T / 2) 0 := by
            intro T
            have hB : (∑ i : Fin T, θ (↑i + 1))⁻¹ * ∑ i : Fin T, θ (↑i + 1) * (LΨ * ‖pt (↑i + 1) - p‖)
                = c T / 2 := by
              rw [hsum θ T, show (∑ i : Fin T, θ (↑i + 1) * (LΨ * ‖pt (↑i + 1) - p‖))
                  = ∑ t ∈ Finset.Icc 1 T, θ t * (LΨ * ‖pt t - p‖) from
                  hsum (fun t => θ t * (LΨ * ‖pt t - p‖)) T]
              simp only [hcdef]
              rw [show ∑ t ∈ Finset.Icc 1 T, θ t * (LΨ * ‖pt t - p‖)
                  = LΨ * ∑ t ∈ Finset.Icc 1 T, θ t * ‖pt t - p‖ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)]
              ring
            have hinv : 0 ≤ (∑ i : Fin T, θ (↑i + 1))⁻¹ :=
              inv_nonneg.mpr (Finset.sum_nonneg (fun i _ => hθ _ (by omega)))
            have h1 : DynChoiceJEO.epsCirc Ψ Y (fun i : Fin T => x (i + 1)) (fun i => pt (i + 1))
                      (fun i => θ (i + 1)) p ≤ max (c T / 2) 0 := by
              unfold DynChoiceJEO.epsCirc
              apply Real.sSup_le _ (le_max_right _ _)
              rintro _ ⟨y', hy', rfl⟩
              refine le_trans ?_ (le_trans (le_of_eq hB) (le_max_left _ _))
              apply mul_le_mul_of_nonneg_left _ hinv
              apply Finset.sum_le_sum
              intro i _
              apply mul_le_mul_of_nonneg_left _ (hθ _ (by omega))
              have := hLip (x (↑i + 1)) (hx _ (by omega)) y' hy' p hp (pt (↑i+1)) (hpt _ (by omega))
              rw [norm_sub_rev] at this
              exact le_trans (le_abs_self _) this
            have h2 : DynChoiceJEO.epsBullet Ψ X (fun i : Fin T => y (i + 1)) (fun i => pt (i + 1))
                      (fun i => θ (i + 1)) p ≤ max (c T / 2) 0 := by
              unfold DynChoiceJEO.epsBullet
              apply Real.sSup_le _ (le_max_right _ _)
              rintro _ ⟨x', hx', rfl⟩
              refine le_trans ?_ (le_trans (le_of_eq hB) (le_max_left _ _))
              apply mul_le_mul_of_nonneg_left _ hinv
              apply Finset.sum_le_sum
              intro i _
              apply mul_le_mul_of_nonneg_left _ (hθ _ (by omega))
              have := hLip x' hx' (y (↑i + 1)) (hy _ (by omega)) (pt (↑i+1)) (hpt _ (by omega)) p hp
              exact le_trans (le_abs_self _) this
            linarith
          have hu : Tendsto (fun T : ℕ => 2 * max (c T / 2) 0) atTop (𝓝 0) := by
            have := ((hc.div_const 2).max (tendsto_const_nhds (x := (0:ℝ)))).const_mul 2
            simpa using this
          have huE : Tendsto (fun T : ℕ => ((2 * max (c T / 2) 0 : ℝ) : EReal)) atTop (𝓝 0) := by
            rw [← EReal.coe_zero]
            exact (continuous_coe_real_ereal.tendsto 0).comp hu
          calc _ ≤ limsup (fun T : ℕ => ((2 * max (c T / 2) 0 : ℝ) : EReal)) atTop := by
                exact Filter.limsup_le_limsup (Eventually.of_forall (fun T => EReal.coe_le_coe_iff.mpr (hbound T)))
            _ = 0 := huE.limsup_eq

end DynChoiceJEO.Supplement

theorem solution : type_of% @DynChoiceJEO.Supplement.theorem_2_p2o_stage3 := @DynChoiceJEO.Supplement.theorem_2_p2o_stage3
