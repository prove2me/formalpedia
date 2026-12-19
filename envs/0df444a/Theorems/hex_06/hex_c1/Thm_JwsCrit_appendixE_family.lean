-- Prove2me | Theorems.hex_06.hex_c1.Thm_JwsCrit_appendixE_family
-- name    : JwsCrit.appendixE_family
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:33:58.051235+00:00
-- url     : https://prove2.me/theorems/06c10199-818d-541c-b92c-ba6fc23596b0
-- title:
--   The Appendix E rejection holds for any unregistered unsupported name
-- statement:
--   For every string $n$ that is not one of the eleven registered names and every list $S$ with $n\notin S$: the header with parameter names `alg`, `crit`, $n$ and "crit" value $[n]$ is well-formed and is not processable by $S$. This is the statement of RFC 7515 Appendix E that any similar input, with any other unsupported Header Parameter name substituted, must be rejected. Source: RFC 7515 Appendix E (https://www.rfc-editor.org/rfc/rfc7515.html#appendix-E).
-- source:
--   RFC 7515 Appendix E (https://www.rfc-editor.org/rfc/rfc7515.html#appendix-E)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- For every name `n` that is not a registered JWS name and every recipient that does not support
`n`, the header with parameters `alg`, `crit`, `n` and "crit" value `[n]` is well-formed and is not
processable. -/
theorem appendixE_family (n : String) (hn : n ∉ registered) (sup : List String) (hs : n ∉ sup) :
    wellFormed ⟨["alg", "crit", n], [n]⟩ ∧ ¬ processable sup ⟨["alg", "crit", n], [n]⟩ := by sorry

end JwsCrit
