-- Prove2me | Theorems.hex_00.hex_04.Thm_Formalism_MainNotions_N_blockHom_charpoly
-- name    : Formalism.MainNotions.N.blockHom_charpoly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:34:47.090139+00:00
-- url     : https://prove2.me/theorems/00045a8d-21d5-5fdc-831e-c252230f7f9f
-- title:
--   N: block Hom charpoly
-- statement:
--   The N construction uses the block Hom charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L68-L70

import Mathlib
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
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
open Matrix
variable {Γ k : Type} [Group Γ] [Field k] {a b : ℕ}

theorem Formalism.MainNotions.N.blockHom_charpoly (A : Matrix (Fin a) (Fin a) k) (B : Matrix (Fin b) (Fin b) k) :
    (blockHom k a b (A, B)).charpoly = A.charpoly * B.charpoly := by sorry
