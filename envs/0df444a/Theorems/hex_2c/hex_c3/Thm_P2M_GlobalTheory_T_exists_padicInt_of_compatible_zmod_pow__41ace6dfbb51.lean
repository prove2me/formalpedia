-- Prove2me | Theorems.hex_2c.hex_c3.Thm_P2M_GlobalTheory_T_exists_padicInt_of_compatible_zmod_pow__41ace6dfbb51
-- name    : P2M_GlobalTheory_T_exists_padicInt_of_compatible_zmod_pow__41ace6dfbb51
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:33:52.340603+00:00
-- url     : https://prove2.me/theorems/2cc35ec2-d3b2-4aab-854e-98f7a9be20df
-- title:
--   P2 M Global Theory T exists padic Int of compatible zmod pow  41ace6dfbb51: P2 M Global Theory T exists padic Int of compatible zmod pow  41ace6dfbb51
-- statement:
--   The P2 M Global Theory T exists padic Int of compatible zmod pow  41ace6dfbb51 construction uses the P2 M Global Theory T exists padic Int of compatible zmod pow  41ace6dfbb51 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntOfCompatibleZmodPowStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPadicIntOfCompatibleZmodPowStatement.lean#L5-L6

import Mathlib
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntOfCompatibleZmodPow
import Mathlib
import Definitions.hex_d4.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntOfCompatibleZmodPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_padicInt_of_compatible_zmod_pow__41ace6dfbb51 : ∀ (p : ℕ) [Fact p.Prime] (c : ∀ n : ℕ, ZMod (p ^ n)), (∀ n₁ n₂ (h : n₁ ≤ n₂), ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n₁)) (c n₂) = c n₁) → ∃ z : ℤ_[p], ∀ n, PadicInt.toZModPow n z = c n := by sorry

alias «GlobalTheory».«T».«exists_padicInt_of_compatible_zmod_pow'» := P2M_GlobalTheory_T_exists_padicInt_of_compatible_zmod_pow__41ace6dfbb51
