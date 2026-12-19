-- Prove2me | Theorems.hex_40.hex_04.Thm_P06_ExactFourCompletionResult
-- name    : P06_ExactFourCompletionResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T15:47:33.931643+00:00
-- url     : https://prove2.me/theorems/4004521e-557e-58df-8788-c4190ee34458
-- title:
--   Exact-four profiles, small-fresh boundaries, and minimal odd-L counterexamples
-- statement:
--   For [1,1,1], [1,4,1], and [0,0], the theorem gives exact added clauses, exact old-variable deficit counts, exactly four occurrences of each fresh variable, and three distinct variables per clause. Scheduled pair and singleton positions partition Fin profile.sum; indexedOldStubAt bijects each flat position with (old variable, local occurrence index), and forgetting only the index yields the old-variable literal. No original input-CNF clause IDs are asserted. It reuses the public residual-bucket theorem at (F,H,L)=(3,3,3),(3,6,2),(3,0,4). It proves the generic F=0,1,2 count classifications, the required distinct-fresh-variable obstructions for F=1,2, and infeasibility of the requested examples at those F values. The candidate's even-L assertion is refuted at the smallest compliant F by [4,4,4,4,4,3]: D=23,M=11,H=13,F=4,L=1, with actual residual clause [1,2,3]. A second minimum-F counterexample [3,3,3,2] has D=11,d=3,M=5,H=7,F=4,L=3 and actual residual clauses [0,1,3],[0,2,3],[1,2,3]; the theorem explicitly checks the respective profile maxima d=4 and d=3. These examples refute only the candidate's even-L derivation, not its overall optimal-padding claim; the published odd/even bucket theorem covers the concrete L=1 and L=3 cases. This package does not prove the overall optimality claim for arbitrary profiles, a general-profile end-to-end construction, an IPS theorem, or a complexity bound.
-- source:
--   P06-12:20261217T225851Z:01

import Definitions.hex_a2.hex_d2.Def_P06_ExactFourCompletionModel
open P06ExactFourCompletion

theorem P06_ExactFourCompletionResult :
    formula111 = [[Sum.inl 0, Sum.inl 2, Sum.inr 0],
                  [Sum.inl 1, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    formula141 = [[Sum.inl 0, Sum.inl 1, Sum.inr 0],
                  [Sum.inl 2, Sum.inl 1, Sum.inr 1],
                  [Sum.inl 1, Sum.inr 2, Sum.inr 0],
                  [Sum.inl 1, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    formula00 = [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    Completion111Claim ∧ Completion141Claim ∧ Completion00Claim ∧
    UsedPositionsPartitionClaim ∧ BucketExamplesClaim ∧
    InfeasibleF1Claim ∧ InfeasibleF2Claim ∧ InfeasibleF0Claim ∧
    EmptyProfileF0Claim ∧
    F0CountClassClaim ∧ F1CountClassClaim ∧ F2CountClassClaim ∧
    FreshEdgeObstructionClaim ∧ OddLExampleClaim ∧ OddLMinimalClaim ∧
    OddL3ExampleClaim ∧ OddLProfilesMaximaClaim := by sorry
