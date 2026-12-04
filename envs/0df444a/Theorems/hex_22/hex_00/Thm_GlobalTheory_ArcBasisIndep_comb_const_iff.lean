-- Prove2me | Theorems.hex_22.hex_00.Thm_GlobalTheory_ArcBasisIndep_comb_const_iff
-- name    : GlobalTheory.ArcBasisIndep.comb_const_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:23:43.835316+00:00
-- url     : https://prove2.me/theorems/2200a1dd-c572-57c0-8fa5-3c192201dd56
-- title:
--   Arc Basis Indep: comb const iff
-- statement:
--   The Arc Basis Indep construction uses the comb const iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean#L237-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean#L237-L241

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open Matrix
variable {A : Type} [CommRing A] {g m : ℕ}

theorem GlobalTheory.ArcBasisIndep.comb_const_iff (U : Fin m → Fin g → A) (cf : Fin m → A) (z : Fin g → A) :
    ((fun j => PowerSeries.C (R := A) (z j)) =
      ∑ k, PowerSeries.C (R := A) (cf k) • fun j => PowerSeries.C (R := A) (U k j)) ↔ z = ∑ k, cf k • U k := by sorry
