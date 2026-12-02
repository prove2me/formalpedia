-- Prove2me | Theorems.hex_06.hex_41.Thm_GlobalTheory_Pass_LocDirect_main
-- name    : GlobalTheory.Pass.LocDirect.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:11:23.140219+00:00
-- url     : https://prove2.me/theorems/06415fc4-8081-5c95-b4d1-6c4c3d97c472
-- title:
--   Loc Direct: main
-- statement:
--   The Loc Direct construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountDirectLiftingProof.lean#L20-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountDirectLiftingProof.lean#L20-L76

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModSpanSUnionLeOfDirectedStatement
import Definitions.hex_c2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenModMonoLeftStatement
import Definitions.hex_ec.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMergedModulePushoutsContainBothStatement
import Definitions.hex_99.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorLocalFieldIsCrystallineOverFamilyFieldStatement
import Definitions.hex_76.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeRankBoundStatement
import Definitions.hex_c1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTateDualLocalGaloisRepAtPlaceStatement
import Definitions.hex_ce.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllOfBlochKatoLiftingFamilyAtPlaceStatement
import Definitions.hex_b1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushoutsStatement
import Definitions.hex_b8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDirectLiftingProof
import Theorems.hex_11.hex_d6.Thm_GlobalTheory_Pass_FinDesc_main
import Theorems.hex_60.hex_5e.Thm_GlobalTheory_Pass_LocCrysU_main
import Theorems.hex_c9.hex_dd.Thm_GlobalTheory_Pass_LocPush_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDirect
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem GlobalTheory.Pass.LocDirect.main : StepLocDirect := by sorry
