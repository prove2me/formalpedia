-- Prove2me | Theorems.hex_3d.hex_5d.Thm_P2M_GlobalTheory_LevelOneLocal_tendsto_E__a85f90872b27
-- name    : P2M_GlobalTheory_LevelOneLocal_tendsto_E__a85f90872b27
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:23.401367+00:00
-- url     : https://prove2.me/theorems/3d5d9e6e-f118-4059-bc7d-d8cae0ecb339
-- title:
--   P2 M Global Theory Level One Local tendsto E  a85f90872b27: P2 M Global Theory Level One Local tendsto E  a85f90872b27
-- statement:
--   The P2 M Global Theory Level One Local tendsto E  a85f90872b27 construction uses the P2 M Global Theory Level One Local tendsto E  a85f90872b27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOneSimpleZeroFormAtPoint.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelOneSimpleZeroFormAtPoint.lean#L26-L26

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZeroStatement
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2OrbitStatement
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EllipticPointsStabilizerStatement
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneSimpleZeroFormAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.LevelOneLocal

theorem P2M_GlobalTheory_LevelOneLocal_tendsto_E__a85f90872b27 : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := by sorry

alias «GlobalTheory».«LevelOneLocal».«tendsto_E₄» := P2M_GlobalTheory_LevelOneLocal_tendsto_E__a85f90872b27
