-- Prove2me | Theorems.hex_00.hex_62.Thm_KStar_Ram_resDeg_zpowers
-- name    : KStar.Ram.resDeg_zpowers
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:41:28.530847+00:00
-- url     : https://prove2.me/theorems/00622488-afb5-5855-b625-c28fc40a10cd
-- title:
--   Ram: res Deg zpowers
-- statement:
--   The Ram construction uses the res Deg zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ResDeg.lean#L96-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ResDeg.lean#L96-L109

import Definitions.hex_70.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Decomp
import Definitions.hex_01.hex_b0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Average
import Definitions.hex_05.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ResDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]

theorem KStar.Ram.resDeg_zpowers (χ : DirichletCharacter ℂ N) (hχ : ¬ l ∣ χ.conductor) :
    resDeg l (Subgroup.zpowers χ) = orderOf (χ.primitiveCharacter (l : ZMod χ.conductor)) := by sorry
