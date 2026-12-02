-- Prove2me | solution 1 for UnitaryProducts.norm_proj_comp_proj_le_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:06.455787+00:00
-- url     : https://prove2.me/submissions/a831f745-1569-48ad-ba27-9f53cb12418d

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_86.hex_2a.Thm_UnitaryProducts_norm_proj_le
public import Theorems.hex_2c.hex_e9.Thm_UnitaryProducts_proj_proj
public import Theorems.hex_79.hex_38.Thm_UnitaryProducts_shift_proj
public import Theorems.hex_7c.hex_86.Thm_UnitaryProducts_norm_shift_proj_le
public import Theorems.hex_55.hex_11.Thm_UnitaryProducts_le_norm_shift_proj

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
set_option maxHeartbeats 800000
open Classical
namespace UnitaryProducts
theorem _root_.solution
    {b b' : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))} {ev ev' : Fin d → ℝ}
    {T T' : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
    (hT : IsDiag b ev T) (hT' : IsDiag b' ev' T') {S S' : Set ℝ}
    {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hS : ∀ i, ev i ∈ S → |ev i - m| ≤ c) (hS' : ∀ i, ev' i ∈ S' → c + δ ≤ |ev' i - m|)
    (y : (EuclideanSpace ℂ (Fin d))) :
    ‖proj b' ev' S' (proj b ev S y)‖
      ≤ ‖(proj b' ev' S').comp ((T' - T).comp (proj b ev S))‖ / δ * ‖y‖ := by
  set P := proj b ev S
  set Q := proj b' ev' S'
  set Sh := T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))
  set Sh' := T' - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))
  set K := ‖Q.comp P‖
  set R := ‖Q.comp ((T' - T).comp P)‖ with hRdef
  have hR0 : 0 ≤ R := norm_nonneg _
  -- Step 1: with `K = ‖QP‖` and `R = ‖Q(T' - T)P‖`, `(c + δ) ‖QPz‖ ≤ (cK + R) ‖z‖` for every `z`.
  have hstep : ∀ z : (EuclideanSpace ℂ (Fin d)), (c + δ) * ‖Q (P z)‖ ≤ (c * K + R) * ‖z‖ := by
    intro z
    -- The eigenvalues of `T'` selected by `Q` lie at least `c + δ` from `m`.
    have h1 := le_norm_shift_proj b' ev' (m := m) (by linarith) hT' hS' (P z)
    -- `T' - m` commutes with `Q`, and `(T' - m)P = (T - m)P + (T' - T)P`.
    have hcomm : Sh' (Q (P z)) = Q (Sh' (P z)) := shift_proj b' ev' hT' S' (P z)
    have hsplit : Sh' (P z) = Sh (P z) + (T' - T) (P z) := by
      simp only [Sh, Sh', ContinuousLinearMap.sub_apply]; abel
    have hPw : P (Sh (P z)) = Sh (P z) := by
      rw [← shift_proj b ev hT S (P z), proj_proj]
    -- The eigenvalues of `T` selected by `P` lie within `c` of `m`.
    have hw : ‖Q (Sh (P z))‖ ≤ K * (c * ‖z‖) := by
      calc ‖Q (Sh (P z))‖ = ‖Q.comp P (Sh (P z))‖ := by
            rw [ContinuousLinearMap.comp_apply, hPw]
        _ ≤ K * ‖Sh (P z)‖ := (Q.comp P).le_opNorm _
        _ ≤ K * (c * ‖P z‖) := by
            gcongr
            exact norm_shift_proj_le b ev hc hT hS z
        _ ≤ K * (c * ‖z‖) := by
            gcongr
            exact norm_proj_le b ev S z
    have hu : ‖Q ((T' - T) (P z))‖ ≤ R * ‖z‖ := by
      have h := (Q.comp ((T' - T).comp P)).le_opNorm z
      rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
    calc (c + δ) * ‖Q (P z)‖ ≤ ‖Sh' (Q (P z))‖ := h1
      _ = ‖Q (Sh (P z)) + Q ((T' - T) (P z))‖ := by rw [hcomm, hsplit, map_add]
      _ ≤ K * (c * ‖z‖) + R * ‖z‖ := (norm_add_le _ _).trans (add_le_add hw hu)
      _ = (c * K + R) * ‖z‖ := by ring
  -- Step 2: so `(c + δ) K ≤ cK + R`, that is `δ K ≤ R`.
  have hK : K ≤ (c * K + R) / (c + δ) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
      rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith [hstep z]
  have hK' : K ≤ R / δ := by
    rw [le_div_iff₀ (by linarith)] at hK
    rw [le_div_iff₀ hδ]
    have hexp : K * (c + δ) = c * K + K * δ := by ring
    linarith
  -- Step 3: `‖QPy‖ ≤ K ‖y‖ ≤ (R/δ) ‖y‖`.
  calc ‖Q (P y)‖ = ‖Q.comp P y‖ := rfl
    _ ≤ K * ‖y‖ := (Q.comp P).le_opNorm y
    _ ≤ _ := by gcongr
end UnitaryProducts
