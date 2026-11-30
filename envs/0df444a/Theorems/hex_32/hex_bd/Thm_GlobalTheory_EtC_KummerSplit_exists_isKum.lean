-- Prove2me | Theorems.hex_32.hex_bd.Thm_GlobalTheory_EtC_KummerSplit_exists_isKum
-- name    : GlobalTheory.EtC.KummerSplit.exists_isKum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:29:23.617131+00:00
-- url     : https://prove2.me/theorems/32bd2f14-e4bf-47a3-8806-25265f9f9f6a
-- title:
--   Kummer Split: exists is Kum
-- statement:
--   The Kummer Split construction uses the exists is Kum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsKummerTorsorSplittingKummerTorsorSplitting.lean#L35-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsKummerTorsorSplittingKummerTorsorSplitting.lean#L35-L72

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_0b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSections
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafSectionLocallyFiniteCombinationStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_6c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerRelationBoundaryKernelGeneratorSumZeroStatement
import Definitions.hex_f1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSplit

theorem GlobalTheory.EtC.KummerSplit.exists_isKum (q : ℕ) [NeZero q] : ∃ t, IsKum q t := by sorry
