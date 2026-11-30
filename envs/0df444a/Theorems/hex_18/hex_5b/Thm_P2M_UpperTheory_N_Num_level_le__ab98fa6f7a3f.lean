-- Prove2me | Theorems.hex_18.hex_5b.Thm_P2M_UpperTheory_N_Num_level_le__ab98fa6f7a3f
-- name    : P2M_UpperTheory_N_Num_level_le__ab98fa6f7a3f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:41:48.252801+00:00
-- url     : https://prove2.me/theorems/185bf7d1-697c-5c77-aed2-2b381e9096a9
-- title:
--   P2 M Upper Theory N Num level le  ab98fa6f7a3f: P2 M Upper Theory N Num level le  ab98fa6f7a3f
-- statement:
--   The P2 M Upper Theory N Num level le  ab98fa6f7a3f construction uses the P2 M Upper Theory N Num level le  ab98fa6f7a3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumCost.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumCost.lean#L22-L43

import Mathlib
import Definitions.hex_2e.hex_ba.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumParameters
import Definitions.hex_d5.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumBounds
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism Formalism.BasicNotions
open UpperTheory UpperTheory.N UpperTheory.N.Num
variable {D : D7}

theorem P2M_UpperTheory_N_Num_level_le__ab98fa6f7a3f (D : D7) {l : ℕ} (hl : l.Prime)
    (hfac : D.host.condN.factorization l = D.host.QS.factorization l) {x C : ℝ} (hx : 1 ≤ Real.log x) (hx0 : 0 < x) (hC : 1 ≤ C)
    (hn : (D.R.n : ℝ) ≤ x ^ C) : ((max 1 (D.host.condN.factorization l) : ℕ) : ℝ) ≤ 3 * C * Real.log x := by sorry

alias «UpperTheory».«N».«Num».«level_le'» := P2M_UpperTheory_N_Num_level_le__ab98fa6f7a3f
