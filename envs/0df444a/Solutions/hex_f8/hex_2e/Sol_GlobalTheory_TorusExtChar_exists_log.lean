-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.exists_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:58.229805+00:00
-- url     : https://prove2.me/submissions/9949a8d0-49f5-4449-bc13-c83728a62cec

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
namespace GlobalTheory.TorusExtChar
theorem _root_.solution {X : Type} [AddCommGroup X] [Module.Free ℤ X] (v : X → ℂ) (h₀ : ∀ x, v x ≠ 0)
    (h : ∀ x y, v (x + y) = v x * v y) : ∃ lam : X →+ ℂ, ∀ x, v x = eTwoPi (lam x) := by
  let w : X →+ Additive ℂˣ := AddMonoidHom.mk' (fun x => Additive.ofMul (Units.mk0 _ (h₀ x)))
    fun x y => congrArg Additive.ofMul (Units.ext (h x y))
  let e : ℂ →+ Additive ℂˣ := AddMonoidHom.mk' (fun x => Additive.ofMul (Units.mk0 (eTwoPi x) (Complex.exp_ne_zero _)))
    fun x y => congrArg Additive.ofMul (Units.ext (by simp [eTwoPi, mul_add, Complex.exp_add]))
  have he : Function.Surjective e.toIntLinearMap := fun a =>
    ⟨Complex.log a.toMul.val / (2 * Real.pi * Complex.I), congrArg Additive.ofMul (Units.ext (by
      show Complex.exp _ = _
      rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log a.toMul.ne_zero]
      rfl))⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property e.toIntLinearMap w.toIntLinearMap he
  exact ⟨l.toAddMonoidHom, fun x => (congrArg (fun q => (Additive.toMul (q x)).val) hl).symm⟩
end GlobalTheory.TorusExtChar
