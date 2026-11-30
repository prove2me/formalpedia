-- Prove2me | Theorems.hex_37.hex_06.Thm_GlobalTheory_Hk_isZeroAt_zero_fun
-- name    : GlobalTheory.Hk.isZeroAt_zero_fun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:27.906644+00:00
-- url     : https://prove2.me/theorems/3706c000-aada-41aa-8cb9-01e749fa4542
-- title:
--   Hk: is Zero At zero fun
-- statement:
--   The Hk construction uses the is Zero At zero fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsZeroAtFinsetSum.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsZeroAtFinsetSum.lean#L12-L13

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAtStatement
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableHeckeOperatorsExplicitStatement
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitSlashInvariantGamma1InterGStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitEqSumSlashStatement
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsZeroAtFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.isZeroAt_zero_fun (c : OnePoint ℝ) (k : ℤ) : c.IsZeroAt (0 : ℍ → ℂ) k := by sorry
