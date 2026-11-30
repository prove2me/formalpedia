-- Prove2me | solution 1 for MonoIncExtrap.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T10:23:17.895628+00:00
-- url     : https://prove2.me/submissions/11106ad3-e5b6-4b3d-92c3-213d818a47af

import Definitions.hex_64.hex_db.Def_MonoIncExtrap_Algorithm2
import Theorems.hex_6b.hex_c2.Thm_MonoIncExtrap_lemma_8
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem rho_pos {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {z : E n}
    (h : Alg2.Standing B I z) (k : ℕ) : 0 < I.rho k :=
  mul_pos (by linarith [h.ρ0_ge]) (pow_pos (by linarith [h.ζ_gt]) _)

private theorem point_bounds {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v z w : E n}
    (h : Alg2.Standing B I v) {k : ℕ} (hw : IsResolventPoint (I.rho k) (sumOp I.F B) z w) :
    ‖w-v‖ ≤ ‖z-v‖ ∧ ‖z-w‖ ≤ ‖z-v‖ := by
  obtain ⟨b,hb,he⟩ := hw
  obtain ⟨d,hd,_⟩ := h.solution
  have hm := h.assumption.strong w ⟨b,hb⟩ v ⟨d,hd⟩ ((I.rho k)⁻¹ • (z-w)) ⟨b,hb,he⟩ 0 h.solution
  simp only [zero_mul, sub_zero, real_inner_smul_left] at hm
  have hi := nonneg_of_mul_nonneg_right hm (inv_pos.mpr (rho_pos h k))
  have he := norm_add_sq_real (z-w) (w-v)
  rw [sub_add_sub_cancel] at he
  constructor <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    nlinarith [sq_nonneg ‖z-w‖, sq_nonneg ‖w-v‖]

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg2.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg2.Standing B I xstar)
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℕ → ℕ} {s : ℕ}
    (hz : Alg2.IsPrefix I z c s) :
    (∀ p ≤ s, ‖z p - xstar‖ ≤ ‖z 0 - xstar‖ + ∑ k ∈ Finset.range p, I.rho k * I.tau k) ∧
    (∀ p < s, ‖z (p + 1) - z p‖ ≤
      ‖z 0 - xstar‖ + ∑ k ∈ Finset.range (p + 1), I.rho k * I.tau k) := by
  have bound (p : ℕ) (hp : p ≤ s) :
      ‖z p-xstar‖ ≤ ‖z 0-xstar‖ + ∑ k ∈ Finset.range p, I.rho k * I.tau k := by
    induction p with
    | zero => simp
    | succ p ih =>
      obtain ⟨⟨w,hw⟩,hclose⟩ := MonoIncExtrap.lemma_8 hI hz (by omega : p < s)
      have ht := norm_sub_le_norm_sub_add_norm_sub (z (p+1)) w xstar
      rw [Finset.sum_range_succ]
      linarith [hclose w hw,(point_bounds hI hw).1,ih (by omega)]
  refine ⟨bound,?_⟩
  intro p hp
  obtain ⟨⟨w,hw⟩,hclose⟩ := MonoIncExtrap.lemma_8 hI hz hp
  have ht := norm_sub_le_norm_sub_add_norm_sub (z (p+1)) w (z p)
  rw [norm_sub_rev w (z p)] at ht
  rw [Finset.sum_range_succ]
  linarith [hclose w hw,(point_bounds hI hw).2,bound p hp.le]
