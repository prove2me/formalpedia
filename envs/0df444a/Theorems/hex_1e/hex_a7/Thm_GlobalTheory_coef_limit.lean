-- Prove2me | Theorems.hex_1e.hex_a7.Thm_GlobalTheory_coef_limit
-- name    : GlobalTheory.coef_limit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:56:33.194642+00:00
-- url     : https://prove2.me/theorems/1ea75962-aaee-52eb-8aa0-f48aebd8e86a
-- title:
--   Global Theory: coef limit
-- statement:
--   The Global Theory construction uses the coef limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L43-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L43-L81

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.coef_limit (l : ℕ) [Fact l.Prime] (c : Coef l) (a : ℕ → Qbar l)
    (ha : ∀ r, a r ∈ c.O) (hstep : ∀ r, ‖a (r + 1) - a r‖ ≤ ‖((l : ℕ) : Qbar l) ^ r‖) :
    ∃ b ∈ c.O, ∀ r, ‖b - a r‖ ≤ ‖((l : ℕ) : Qbar l) ^ r‖ := by sorry
