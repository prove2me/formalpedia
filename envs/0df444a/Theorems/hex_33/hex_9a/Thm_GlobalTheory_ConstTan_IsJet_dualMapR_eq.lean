-- Prove2me | Theorems.hex_33.hex_9a.Thm_GlobalTheory_ConstTan_IsJet_dualMapR_eq
-- name    : GlobalTheory.ConstTan.IsJet.dualMapR_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:06.711598+00:00
-- url     : https://prove2.me/theorems/339ae25f-ce28-56a3-b3d7-2e716162fc6d
-- title:
--   Is Jet: dual Map R eq
-- statement:
--   The Is Jet construction uses the dual Map R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsAdicCompleteIdealEps.lean#L150-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IsAdicCompleteIdealEps.lean#L150-L172

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory GlobalTheory.ConstTan
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {z : V}

theorem GlobalTheory.ConstTan.IsJet.dualMapR_eq {x : V → ℂ⟦X⟧} {y : DualNumber ℂ⟦X⟧} (h : IsJet x z y) (m : ℤ) (f : V → ℂ⸨X⸩)
    (hf : ∀ v, algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (x v) = HahnSeries.single m (1 : ℂ) * f v) (F : ℂ⸨X⸩)
    (hF : ∀ n, F.coeff n = fderiv ℂ (fun v => (f v).coeff n) 0 z) :
    dualMapR (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) y = TrivSqZeroExt.inl (HahnSeries.single m (1 : ℂ)) *
      (TrivSqZeroExt.inl (f 0) + TrivSqZeroExt.inr F) := by sorry
