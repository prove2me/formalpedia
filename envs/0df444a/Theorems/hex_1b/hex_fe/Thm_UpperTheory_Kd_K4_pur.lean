-- Prove2me | Theorems.hex_1b.hex_fe.Thm_UpperTheory_Kd_K4_pur
-- name    : UpperTheory.Kd.K4.pur
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:49:40.535604+00:00
-- url     : https://prove2.me/theorems/1bfe3ddd-a607-5759-89f0-2f89e0fb231d
-- title:
--   K4: pur
-- statement:
--   The K4 construction uses the pur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/MemAOfPow.lean#L73-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/MemAOfPow.lean#L73-L127

import Mathlib
import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_39.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosurePropertiesStatement
import Definitions.hex_50.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitEvalEqKummerClassStatement
import Definitions.hex_09.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowPropertiesStatement
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCompletionNoPrimeTorsionStatement
import Definitions.hex_1f.hex_94.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_MemAOfPow
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups

theorem UpperTheory.Kd.K4.pur :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (l : ℕ) [Fact l.Prime] (N w : ℕ), ∃ c : ℕ, ∀ (n : ℕ), ∀ b ∈ X.B N l w, CgF X l n b 0 → ∃ b' ∈ X.B N l w, ((l : ℤ_[l]) ^ c) • b = ((l : ℤ_[l]) ^ n) • b' := by sorry
