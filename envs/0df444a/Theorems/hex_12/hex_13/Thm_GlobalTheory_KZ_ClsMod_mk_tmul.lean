-- Prove2me | Theorems.hex_12.hex_13.Thm_GlobalTheory_KZ_ClsMod_mk_tmul
-- name    : GlobalTheory.KZ.ClsMod.mk_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:13.648709+00:00
-- url     : https://prove2.me/theorems/1213b5f0-ec8f-50ff-8a66-eb662018b5da
-- title:
--   Cls Mod: mk tmul
-- statement:
--   The Cls Mod construction uses the mk tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerUnitClassModPrimePowProperties.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerUnitClassModPrimePowProperties.lean#L25-L35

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

theorem GlobalTheory.KZ.ClsMod.mk_tmul (n : ℕ) (c : ℤ_[l]) (g : G) :
    (Submodule.Quotient.mk (c ⊗ₜ[ℤ] g) : Q l n G) =
      Submodule.Quotient.mk ((1 : ℤ_[l]) ⊗ₜ[ℤ] (((PadicInt.toZModPow n c).val : ℕ) • g)) := by sorry
