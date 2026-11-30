-- Prove2me | Theorems.hex_47.hex_d3.Thm_Formalism_MainNotions_N_blockHom_mulVec
-- name    : Formalism.MainNotions.N.blockHom_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:01.441967+00:00
-- url     : https://prove2.me/theorems/47d33075-680f-4fdd-b4e1-1cca2d23c5dd
-- title:
--   N: block Hom mul Vec
-- statement:
--   The N construction uses the block Hom mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L38-L49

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

theorem Formalism.MainNotions.N.blockHom_mulVec (A : Matrix (Fin a) (Fin a) k) (B : Matrix (Fin b) (Fin b) k) (u : Fin (a + b) → k) :
    splitRT k a b ((blockHom k a b (A, B)).mulVec u) =
      (A.mulVec (splitRT k a b u).1, B.mulVec (splitRT k a b u).2) := by sorry
