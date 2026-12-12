-- Prove2me | Theorems.hex_25.hex_df.Thm_PermutationRootsConjTExt_ultrametric_general_r_dominance
-- name    : PermutationRootsConjTExt.ultrametric_general_r_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:12:28.606455+00:00
-- url     : https://prove2.me/theorems/25df90f0-7096-52f0-a951-35027b1ca655
-- title:
--   Ultrametric general r dominance: Theorem 5 (NEW OV-42): General-remainder ultrametric dominance inequality!
-- statement:
--   Theorem 5 (NEW OV-42): General-remainder ultrametric dominance inequality!
--       Whenever `v_p(T_k(r)) - v_p(r!) < (v + 1) + v_p(M)` (written without subtraction as
--       `vTr < vrf + (v + 1) + dM`), the leading term `a_r * b_M` of valuation
--       `(vTr - vrf) - phi(M)` STRICTLY dominates every lower term `a_{(M-j)q+r} * b_j`
--       (of valuation `>= -phi(j)`) for every `j < M`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutationRootsConjTExt.ultrametric_general_r_dominance` from `lean/PermutationRootsConjTExt.lean` (`ARR-2026-2P7XZS5ZK68S4RP1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean#L99-L112

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem PermutationRootsConjTExt.ultrametric_general_r_dominance
    (v M j fM fPrev fj dM vTr vrf : Nat)
    (hstep : fM = fPrev + dM)
    (hmono : fj ≤ fPrev)
    (hj : j + 1 ≤ M)
    (hrem : vTr < vrf + (v + 1) + dM) :
    vTr + ((v + 1) * j + fj) < vrf + ((v + 1) * M + fM) := by sorry
