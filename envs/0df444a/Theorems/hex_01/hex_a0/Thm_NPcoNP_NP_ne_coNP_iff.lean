-- Prove2me | Theorems.hex_01.hex_a0.Thm_NPcoNP_NP_ne_coNP_iff
-- name    : NPcoNP.NP_ne_coNP_iff
-- status  : Proved
-- author  : @LG
-- created : 2026-12-13T00:56:27.302369+00:00
-- url     : https://prove2.me/theorems/01a044a2-f959-52da-917e-aacb182af533
-- title:
--   Complement characterization of NP ≠ coNP
-- statement:
--   NP ≠ coNP iff there is a language in NP whose complement is not in NP (NP is not closed under complement). The lefttosolve R2 characterization.
-- source:
--   https://lefttosolve.com/p/ComplexityTheory.NP_ne_coNP ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding
import Definitions.hex_a9.hex_f0.Def_FC_Complexity

namespace NPcoNP
open Set
theorem NP_ne_coNP_iff : NP ≠ coNP ↔ ∃ L : DecisionProblem, L ∈ NP ∧ Lᶜ ∉ NP := by sorry
end NPcoNP
