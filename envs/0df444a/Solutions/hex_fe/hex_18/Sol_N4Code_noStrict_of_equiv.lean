-- Prove2me | solution 1 for N4Code.noStrict_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:40.776431+00:00
-- url     : https://prove2.me/submissions/467e83df-877a-4d6d-a4ea-24afe78d8e9a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_13.hex_68.Thm_N4Code_lambda_equiv


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} {C Ct : Code n}
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False)
    (hEq : Equivalent C Ct) : ∀ D : Code n, UniversalStrictBetter D Ct → False := by
  intro D hD
  apply hnoStrict D
  intro ε hε0 hε1
  have hl : lambda Ct ε = lambda C ε := lambda_equiv C Ct hEq ε
  rw [← hl]
  exact hD ε hε0 hε1
end N4Code
