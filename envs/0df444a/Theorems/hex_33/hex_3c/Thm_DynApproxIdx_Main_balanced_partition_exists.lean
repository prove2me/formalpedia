-- Prove2me | Theorems.hex_33.hex_3c.Thm_DynApproxIdx_Main_balanced_partition_exists
-- name    : DynApproxIdx.Main.balanced_partition_exists
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:40:27.150786+00:00
-- url     : https://prove2.me/theorems/333cd5cb-ff13-5b29-a8a5-f480abb88915
-- title:
--   Balanced monotone decomposition into at most 5kλ intervals
-- statement:
--   For every valid balanced monotone range decomposition input, there exists a partition satisfying the prescribed output order and top k+1 equal weights, with at most 5kλ intervals.
-- source:
--   Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, §6.1, Lemma 6.1 and Claim 6.2. This is the combinatorial output guarantee.

import Mathlib
import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine
import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run
import Definitions.hex_db.hex_e1.Def_DynApproxIdx_Main_Oracle

namespace DynApproxIdx.Main

theorem balanced_partition_exists (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (H : IsBMRDInput k m lam f) :
    ∃ I v, IsBMRDOutput k m f I v ∧ I.length ≤ 5*k*lam := by sorry

end DynApproxIdx.Main
