-- Prove2me | Theorems.hex_08.hex_3d.Thm_GlobalTheory_Pass_LocDual_main
-- name    : GlobalTheory.Pass.LocDual.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:20:04.021996+00:00
-- url     : https://prove2.me/theorems/083d6bea-31b2-5c2b-87d0-2488fe4c87a2
-- title:
--   Loc Dual: main
-- statement:
--   The Loc Dual construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountDualLiftingProof.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalCountDualLiftingProof.lean#L30-L55

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinsetStatement
import Definitions.hex_76.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllSubSumsOfLiftFamilyMatrixFamilyStatement
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesMemSpanPushoutSummandLatticeStatement
import Definitions.hex_78.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestrictionStatement
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePotentialFamilyStatement
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDualLiftingProof
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_DeRhamSplit_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_c5.hex_3c.Thm_GlobalTheory_NondegenerateFinrank_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_11.hex_d6.Thm_GlobalTheory_Pass_FinDesc_main
import Theorems.hex_71.hex_15.Thm_GlobalTheory_Pass_LocDualU_main
import Theorems.hex_f0.hex_2e.Thm_GlobalTheory_Pass_LocDual_OneX_PushEq_main
import Theorems.hex_40.hex_61.Thm_GlobalTheory_Pass_LocDual_OneX_main
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_PcRes_main
import Theorems.hex_16.hex_27.Thm_GlobalTheory_SummandDualDR_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.Pass.LocDual.main : StepLocDual := by sorry
