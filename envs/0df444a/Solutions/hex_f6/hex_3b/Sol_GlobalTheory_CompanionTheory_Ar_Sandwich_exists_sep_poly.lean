-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sandwich.exists_sep_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:59:24.990832+00:00
-- url     : https://prove2.me/submissions/0e5b116d-c83e-4b82-968f-415f4968524b

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_97.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmoothStatement
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open Polynomial
namespace GlobalTheory.CompanionTheory.Ar.Sandwich
theorem _root_.solution {E : Type} [Field E] [NumberField E] (w : 𝓞 E) :
    ∃ f : ℤ[X], f.Monic ∧ aeval w f = 0 ∧ aeval w (derivative f) ≠ 0 := by
  have hw : IsIntegral ℤ (w : E) := RingOfIntegers.isIntegral_coe w
  have e : ∀ p : ℤ[X], aeval (w : E) p = algebraMap (𝓞 E) E (aeval w p) :=
    fun p => aeval_algebraMap_apply E w p
  refine ⟨minpoly ℤ (w : E), minpoly.monic hw, ?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    have := e (minpoly ℤ (w : E))
    rw [minpoly.aeval ℤ (w : E)] at this
    simpa using this.symm
  · intro h0
    have hsep : (minpoly ℚ (w : E)).Separable := Algebra.IsSeparable.isSeparable ℚ (w : E)
    have hq : minpoly ℚ (w : E) = (minpoly ℤ (w : E)).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hw
    apply hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ (w : E))
    rw [hq, derivative_map, aeval_map_algebraMap, e, h0, map_zero]
end GlobalTheory.CompanionTheory.Ar.Sandwich
