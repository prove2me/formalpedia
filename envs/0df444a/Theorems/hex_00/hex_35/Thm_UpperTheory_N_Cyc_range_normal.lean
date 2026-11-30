-- Prove2me | Theorems.hex_00.hex_35.Thm_UpperTheory_N_Cyc_range_normal
-- name    : UpperTheory.N.Cyc.range_normal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:19.963143+00:00
-- url     : https://prove2.me/theorems/0035cb6b-be39-4a95-b44e-ea722dd9f64b
-- title:
--   Cyc: range normal
-- statement:
--   The Cyc construction uses the range normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/FiniteRoots.lean#L112-L115

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.N UpperTheory.N.Cyc
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.N.Cyc.range_normal {M : ℕ} (hM : 0 < M) (K : FinExt l) (hle : GK (Kc l M hM) ≤ GK K) :
    (Subgroup.inclusion hle).range.Normal := by sorry
