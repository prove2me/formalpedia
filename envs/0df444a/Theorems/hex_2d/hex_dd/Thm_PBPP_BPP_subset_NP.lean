-- Prove2me | Theorems.hex_2d.hex_dd.Thm_PBPP_BPP_subset_NP
-- name    : PBPP.BPP_subset_NP
-- status  : Open
-- author  : @LG
-- created : 2026-12-13T01:03:12.134905+00:00
-- url     : https://prove2.me/theorems/2ddd1c62-792b-5a8e-bceb-39d7deb23f0a
-- title:
--   Reduction R2 — BPP ⊆ NP
-- statement:
--   BPP is contained in NP (reduction R2, hypothesis H1, open). A step toward locating BPP in the polynomial hierarchy; the stronger Sipser-Gacs-Lautemann theorem gives BPP ⊆ Sigma_2^p ∩ Pi_2^p.
-- source:
--   https://lefttosolve.com/p/ComplexityTheory.P_eq_BPP ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/ComplexityClasses.lean

import Mathlib
import Definitions.hex_77.hex_d7.Def_PBPP_BitstringEncoding
import Definitions.hex_83.hex_85.Def_PBPP_Complexity

namespace PBPP
open Set
theorem BPP_subset_NP : BPP ⊆ NP := by sorry
end PBPP
