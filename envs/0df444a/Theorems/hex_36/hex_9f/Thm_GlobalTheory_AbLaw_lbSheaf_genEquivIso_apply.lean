-- Prove2me | Theorems.hex_36.hex_9f.Thm_GlobalTheory_AbLaw_lbSheaf_genEquivIso_apply
-- name    : GlobalTheory.AbLaw.lbSheaf.genEquivIso_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:14:08.773682+00:00
-- url     : https://prove2.me/theorems/369f9df5-3a6c-5160-83bf-00bac5528c86
-- title:
--   lb Sheaf: gen Equiv Iso apply
-- statement:
--   The lb Sheaf construction uses the gen Equiv Iso apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsIsLocallyFreeDataUnique.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsIsLocallyFreeDataUnique.lean#L51-L53

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open GlobalTheory.AbLaw.lbSheaf
variable {M M' : LB X} {V W : X.Opens}

theorem GlobalTheory.AbLaw.lbSheaf.genEquivIso_apply (hM : M.IsLB) (hM' : M'.IsLB)
    (w : {w : LB.Gen (LB.div M' M) // w.IsGen}) :
    genEquivIso hM hM' w = isoOfGen hM hM' w.1 w.2 := by sorry

attribute [defeq] GlobalTheory.AbLaw.lbSheaf.genEquivIso_apply
