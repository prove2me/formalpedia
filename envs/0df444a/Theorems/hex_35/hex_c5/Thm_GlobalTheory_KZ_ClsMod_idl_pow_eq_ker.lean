-- Prove2me | Theorems.hex_35.hex_c5.Thm_GlobalTheory_KZ_ClsMod_idl_pow_eq_ker
-- name    : GlobalTheory.KZ.ClsMod.idl_pow_eq_ker
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:27.48923+00:00
-- url     : https://prove2.me/theorems/35c51cc7-5b66-4082-87e3-3f9b0c61b9ac
-- title:
--   Cls Mod: idl pow eq ker
-- statement:
--   The Cls Mod construction uses the idl pow eq ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerUnitClassModPrimePowProperties.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerUnitClassModPrimePowProperties.lean#L16-L17

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ClsMod
variable {l : ℕ} [Fact l.Prime] {G : Type} [AddCommGroup G]

theorem GlobalTheory.KZ.ClsMod.idl_pow_eq_ker (n : ℕ) : (idl l) ^ n = RingHom.ker (PadicInt.toZModPow (p := l) n) := by sorry
