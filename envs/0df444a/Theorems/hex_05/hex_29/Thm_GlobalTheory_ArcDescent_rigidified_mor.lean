-- Prove2me | Theorems.hex_05.hex_29.Thm_GlobalTheory_ArcDescent_rigidified_mor
-- name    : GlobalTheory.ArcDescent.rigidified_mor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:22:18.282861+00:00
-- url     : https://prove2.me/theorems/05296554-7a27-5760-969c-e895ef03f3b2
-- title:
--   Arc Descent: rigidified mor
-- statement:
--   The Arc Descent construction uses the rigidified mor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDataDescendsPrincipalIdealSubring.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDataDescendsPrincipalIdealSubring.lean#L89-L96

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PsiUnitOnNearOfTauCan
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_6e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiRelationDescendsFieldExtension
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_2b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibres
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.PsiRelationDescent
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] {i : R →+* K} {D : DegPre R} {D' : DegPre K}
  (hD : IsPullDeg i D D') {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X]

theorem GlobalTheory.ArcDescent.rigidified_mor (oa : D.OAct O) (w : O) :
    Rigidified D.P.A (LB.LinComb D.P.L (mor oa w) ![1, -2, -1, 2]) := by sorry
