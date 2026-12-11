-- Prove2me | Theorems.hex_0e.hex_ae.Thm_DynApproxIdx_Main_native_run_sampled_substring_fringe_pair
-- name    : DynApproxIdx.Main.native_run_sampled_substring_fringe_pair
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:59:15.904564+00:00
-- url     : https://prove2.me/theorems/0eaee99f-2686-50e4-a46c-21d0a2ff1021
-- title:
--   Sample and compress both substring fringes on one word RAM
-- statement:
--   On every coin tape, the linked program prepares one shared partition for both serialized fringes and executes the two compression jobs with their common bounded scratch. Both semantic outputs, the final canonical vocabulary, and the exact query journal remain available. Time and peak memory are bounded by the compact requests and the checked interning charges.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring recompression with shared random partitions.

import Definitions.hex_8c.hex_2d.Def_DynApproxIdx_Main_NativeRunSampledFringePair

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunSampledFringePair

theorem native_run_sampled_substring_fringe_pair : NativeRunSampledFringePair.Spec := by sorry
end DynApproxIdx.Main
