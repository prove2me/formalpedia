-- Prove2me | solution 1 for IncProx.Cyclic.eq37
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:29:58.335018+00:00
-- url     : https://prove2.me/submissions/383c1473-a807-4e41-8972-3b32fbd0743a

import Mathlib
import Definitions.hex_5c.hex_fa.Def_IncProx_Cyclic_Basic

open IncProx.Cyclic

/-- Variational inequality of the projection: if `p` is a nearest point of the convex set `X`
to `u`, then `⟪u - p, y - p⟫ ≤ 0` for every `y ∈ X`. -/
private theorem incprox_eq37_proj_inner_le {n : ℕ} {X : Set (Vec n)} (hX : Convex ℝ X)
    {u p : Vec n} (hp : IsProj X u p) : ∀ y ∈ X, inner ℝ (u - p) (y - p) ≤ 0 := by
  obtain ⟨hpX, hmin⟩ := hp
  have hne : Nonempty X := ⟨⟨p, hpX⟩⟩
  -- `‖u - p‖` is the infimum of the distances from `u` to the points of `X`
  have hinf : ‖u - p‖ = ⨅ w : X, ‖u - w‖ := by
    apply le_antisymm
    · exact le_ciInf (fun w => hmin w w.2)
    · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨p, hpX⟩ : X)
  exact (norm_eq_iInf_iff_real_inner_le_zero hX hpX).1 hinf

theorem solution {n m : ℕ} (P : Problem n m) (hP : P.Standing)
    (i : Fin m) (a c : ℝ) (ha : 0 < a) (x z gF gH x' : Vec n)
    (hstep : Step P .a21 i a x z gF gH x') (hgH : ‖gH‖ ≤ c) :
    ∀ y ∈ P.X, ‖x' - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - 2 * a * (P.Fi i x - P.Fi i y) + a ^ 2 * c ^ 2 + 2 * a * (P.f i x - P.f i x') := by
  obtain ⟨hsubH, hz, hsubF, hproj⟩ := hstep
  intro y hy
  -- Step 1: the variational inequality of the projection at `y`, split along
  -- `(z - a • gF) - x' = (z - x') - a • gF`
  have hvi : inner ℝ (z - a • gF - x') (y - x') ≤ 0 :=
    incprox_eq37_proj_inner_le hP.X_convex hproj y hy
  have hsplit : inner ℝ (z - a • gF - x') (y - x') =
      inner ℝ (z - x') (y - x') - a * inner ℝ gF (y - x') := by
    have e : z - a • gF - x' = (z - x') - a • gF := by abel
    rw [e, inner_sub_left, real_inner_smul_left]
  have h1 : inner ℝ (z - x') (y - x') ≤ a * inner ℝ gF (y - x') := by linarith
  -- Step 2: the two subgradient inequalities at `y`
  have hF : inner ℝ gF (y - x') ≤ P.f i y - P.f i x' := by linarith [hsubF y]
  have hH : inner ℝ gH (y - x) ≤ P.h i y - P.h i x := by linarith [hsubH y]
  -- Step 3: from `x'` back to `z`
  have hexp1 : ‖z - y‖ ^ 2 =
      ‖z - x'‖ ^ 2 - 2 * inner ℝ (z - x') (y - x') + ‖x' - y‖ ^ 2 := by
    have e : z - y = (z - x') - (y - x') := by abel
    rw [e, norm_sub_sq_real (z - x') (y - x'), norm_sub_rev y x']
  have h3 : ‖x' - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 + 2 * a * (P.f i y - P.f i x') := by
    have hsq : 0 ≤ ‖z - x'‖ ^ 2 := sq_nonneg _
    have hmul : a * inner ℝ gF (y - x') ≤ a * (P.f i y - P.f i x') :=
      mul_le_mul_of_nonneg_left hF ha.le
    linarith
  -- Step 4: from `z` back to `x`
  have hexp2 : ‖z - y‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * a * inner ℝ gH (x - y) + a ^ 2 * ‖gH‖ ^ 2 := by
    have e : z - y = (x - y) - a • gH := by rw [hz]; abel
    rw [e, norm_sub_sq_real (x - y) (a • gH), real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, real_inner_comm gH (x - y)]
    ring
  have h4 : ‖z - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + 2 * a * (P.h i y - P.h i x) + a ^ 2 * c ^ 2 := by
    have hneg : inner ℝ gH (y - x) = -inner ℝ gH (x - y) := by
      rw [← neg_sub x y, inner_neg_right]
    have hmul : a * -inner ℝ gH (x - y) ≤ a * (P.h i y - P.h i x) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    have hsq : ‖gH‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg gH) hgH 2
    have hmul2 : a ^ 2 * ‖gH‖ ^ 2 ≤ a ^ 2 * c ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
    linarith
  -- Step 5: combine Steps 3 and 4 and regroup with `F_i = f_i + h_i`
  have hFi : ∀ w, P.Fi i w = P.f i w + P.h i w := fun _ => rfl
  rw [hFi x, hFi y]
  linarith
