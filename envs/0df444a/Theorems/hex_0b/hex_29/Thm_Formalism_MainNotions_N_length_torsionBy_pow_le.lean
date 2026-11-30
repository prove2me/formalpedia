-- Prove2me | Theorems.hex_0b.hex_29.Thm_Formalism_MainNotions_N_length_torsionBy_pow_le
-- name    : Formalism.MainNotions.N.length_torsionBy_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:13.275607+00:00
-- url     : https://prove2.me/theorems/0b299c15-63ce-5ab9-903a-f155d888d9dd
-- title:
--   N: length torsion By pow le
-- statement:
--   The N construction uses the length torsion By pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L66-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLen.lean#L66-L119

import Mathlib
import Definitions.hex_32.hex_a7.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.N.length_torsionBy_pow_le {M : Type} [AddCommGroup M] [Module O M] (a : O) (c : ℕ) :
    Module.length O ↥(Submodule.torsionBy O M (a ^ c)) ≤ (c : ℕ∞) * Module.length O ↥(Submodule.torsionBy O M a) := by sorry
