-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.proj_eigen_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:49:39.664845+00:00
-- url     : https://prove2.me/submissions/7357e78b-ab1f-4b1e-a712-a804e3200015

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
import Theorems.hex_78.hex_bd.Thm_PositivityTheory_HtPt_Rb_inv_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (h0 : (Fintype.card Fˣ : C) ≠ 0) (χ : MulChar F R) (e : N → C)
    (he : ∀ (a : F) x, e (a • x) = algebraMap R C (χ a) * e x) : proj χ e = e := by
  funext x
  simp only [proj, he]
  have hterm : ∀ a : Fˣ, algebraMap R C (χ⁻¹ (a : F)) * (algebraMap R C (χ (a : F)) * e x) = e x :=
    fun a => by rw [← mul_assoc, ← map_mul, inv_mul_apply, map_one, one_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
end PositivityTheory.HtPt.Rb
