-- Prove2me | Theorems.hex_2c.hex_d0.Thm_PvsNP_isolated_signature_candidate_of_patch
-- name    : PvsNP.isolated_signature_candidate_of_patch
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:25:12.142277+00:00
-- url     : https://prove2.me/theorems/2cd06e50-107a-4ef9-ad32-23cde3f67659
-- title:
--   A local patch cannot match an isolated competing row signature
-- statement:
--   A patched table differs from a reference by at most e input bits, and its row signatures differ from a candidate signature on at most h rows. If a foreign candidate is more than e+h signature rows from the reference, the matching candidate must be the reference.
-- source:
--   Local certificate rigidity in the one-pass movement lower bound for joint high moments and row fingerprints.

import Mathlib

theorem PvsNP.isolated_signature_candidate_of_patch {Row Col Bit Code : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Bit] [DecidableEq Code]
    (signature : Row → (Col → Bit) → Code)
    (reference patched candidate : Row → Col → Bit) (edits tolerance : ℕ)
    (rawDistance : (∑ r : Row, hammingDist (reference r) (patched r)) ≤ edits)
    (withinTolerance : hammingDist (fun r => signature r (patched r))
      (fun r => signature r (candidate r)) ≤ tolerance)
    (isolated : candidate ≠ reference → edits + tolerance <
      hammingDist (fun r => signature r (reference r)) (fun r => signature r (candidate r))) :
    candidate = reference := by sorry
