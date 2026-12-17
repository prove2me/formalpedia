-- Prove2me | Theorems.hex_42.hex_ff.Thm_PositivityTheory_HtPt_Kftwo_exists_pat_of_isFibreOf
-- name    : PositivityTheory.HtPt.Kftwo.exists_pat_of_isFibreOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:45:07.671478+00:00
-- url     : https://prove2.me/theorems/42ff3e19-7b97-5ef1-aff9-ddf4d2bdf33c
-- title:
--   Kftwo: exists pat of is Fibre Of
-- statement:
--   The Kftwo construction uses the exists pat of is Fibre Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoFrame.lean#L132-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoFrame.lean#L132-L157

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_67.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsOfCmTriplePullback
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_bb.hex_1e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoFrame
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels GlobalTheory.KeyUnitModels GlobalTheory.KeyCancel IsLocalRing
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem PositivityTheory.HtPt.Kftwo.exists_pat_of_isFibreOf {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {t : SAB H (Sp R)}
    {t' : SAB H (Sp R')} (m : SABMap t' t (spMap f)) {θ : t.PP.L.Sec} {n : ℕ} {v : Fin n → (epsR R ⟶ t.G)}
    {x : KeyIn R'} (hx : IsFibreOf x t.G t.PP.L t.PP.rig θ v f) : ∃ T : GlobalTheory.CM.PAT H (Sp R'), T.t = t' ∧ T.g = x.P.g := by sorry
