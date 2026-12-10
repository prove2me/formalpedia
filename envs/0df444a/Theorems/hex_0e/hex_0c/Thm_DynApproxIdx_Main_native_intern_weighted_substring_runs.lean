-- Prove2me | Theorems.hex_0e.hex_0c.Thm_DynApproxIdx_Main_native_intern_weighted_substring_runs
-- name    : DynApproxIdx.Main.native_intern_weighted_substring_runs
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T15:17:28.655712+00:00
-- url     : https://prove2.me/theorems/0e0c740c-f100-5fef-a4d4-ddfcbea987d8
-- title:
--   Intern exact substring runs with work charged to the compact fringe
-- statement:
--   Given a fringe of b weighted identifiers, a fixed word-RAM program computes exactly the canonical identifiers and spelling widths of the run-compressed expanded fringe. Its vocabulary extends the original one by at most b names and its work and allocation are bounded by b times a squared logarithm of the original vocabulary size plus b, independent of the total expanded length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring views and run recompression using a shared parse vocabulary.

import Definitions.hex_c0.hex_ae.Def_DynApproxIdx_Main_NativeWeightedSubstringPass

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeWeightedSubstringPass

theorem native_intern_weighted_substring_runs : NaturalSpec ∧ PhysicalSpec := by sorry
end DynApproxIdx.Main
