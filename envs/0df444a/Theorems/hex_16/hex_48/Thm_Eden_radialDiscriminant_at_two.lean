-- Prove2me | Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
-- name    : Eden.radialDiscriminant_at_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:01:39.363609+00:00
-- url     : https://prove2.me/theorems/164849c8-ae7a-522e-91f9-3fdd9240953c
-- title:
--   Eden: radial Discriminant at two
-- statement:
--   The Eden construction uses the radial Discriminant at two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ScalarFlow.lean#L114-L116
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/ScalarFlow.lean#L114-L116

import Definitions.hex_64.hex_40.Def_Eden_Algebra
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Definitions.hex_4d.hex_4b.Def_Eden_ScalarFlow
set_option autoImplicit true
noncomputable section
open Eden

theorem Eden.radialDiscriminant_at_two (t : ℝ) : radialDiscriminant t 2 = 1 := by sorry
