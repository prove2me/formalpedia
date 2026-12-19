-- Prove2me | Theorems.hex_3b.hex_4e.Thm_JwsCrit_appendixE
-- name    : JwsCrit.appendixE
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:34:12.812866+00:00
-- url     : https://prove2.me/theorems/3b4e864d-ea72-552a-9fe2-0df7be284c10
-- title:
--   The RFC 7515 Appendix E header is well-formed, rejected by a bare recipient and accepted by one supporting its extension
-- statement:
--   The header of RFC 7515 Appendix E has parameter names `alg`, `crit`, `http://example.invalid/UNDEFINED` and "crit" value consisting of that one name. It is well-formed, it is not processable by the empty list of supported names, and it is processable by the one-element list containing that name. Source: RFC 7515 Appendix E (https://www.rfc-editor.org/rfc/rfc7515.html#appendix-E). The compact JWS printed in that appendix decodes to a header that uses `http://example.com/UNDEFINED`; the prose of the appendix says `example.invalid`. The statement follows the prose; the shape is identical.
-- source:
--   RFC 7515 Appendix E (https://www.rfc-editor.org/rfc/rfc7515.html#appendix-E)

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

/-- The header of RFC 7515 Appendix E, with "crit" value `["http://example.invalid/UNDEFINED"]`,
is well-formed, is not processable by a recipient that supports no extension, and is processable
by one that supports that name. -/
theorem appendixE :
    wellFormed ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
      ["http://example.invalid/UNDEFINED"]⟩ ∧
    ¬ processable [] ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
      ["http://example.invalid/UNDEFINED"]⟩ ∧
    processable ["http://example.invalid/UNDEFINED"]
      ⟨["alg", "crit", "http://example.invalid/UNDEFINED"],
        ["http://example.invalid/UNDEFINED"]⟩ := by sorry

end JwsCrit
