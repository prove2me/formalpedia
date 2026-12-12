-- Prove2me | Theorems.hex_20.hex_57.Thm_P06SingleLayerBlockExactDegree
-- name    : P06SingleLayerBlockExactDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:17:11.058741+00:00
-- url     : https://prove2.me/theorems/2057e46d-9e23-5b2f-8f50-468c80e82126
-- title:
--   Exact IPS source degree $q$ versus $\lceil q/r\rceil$ for a single-layer block recoding of double thresholds
-- statement:
--   Let $a,b\ge1$ and $n\ge a+b-1$, with any additional number of equality pairs. Define $q$ as the largest $1\le t\le a+b-1$ such that $\binom{t-1}{a-1}$ is odd. For the explicit pair and negative threshold clauses the minimum ordinary IPS source degree over $\mathbb F_2$ is exactly $q$. For every $r\ge2$ with $\lfloor k/r\rfloor+(k\bmod r)\le r+1$ for both $k=a,b$, the specified single-layer prefix-guarded block recoding has a unique Boolean extension through the gate definitions, uses clauses of width at most $r+1$, and has exact minimum degree $\lceil q/r\rceil$. All clause and Boolean slots, including auxiliary-variable Boolean slots, may occur nonlinearly. The result is for this explicit recoding, not for arbitrary extensions.
-- source:
--   Double-threshold source-degree calculation and one-layer block recoding, 11 December 2026. The proof uses an explicit reversed-Pascal separation functional and ordinary ring telescoping.

import Definitions.hex_95.hex_0e.Def_P06DoubleThreshold

theorem P06SingleLayerBlockExactDegree : ∀ n z a b : Nat, 0 < a → 0 < b → a+b-1 ≤ n →
    TwoTail.Exact ⟨n,z,a,b,1⟩ (TwoTail.optimum a b) ∧
    ∀ r : Nat, 2 ≤ r → TwoTail.Fits r a → TwoTail.Fits r b →
      TwoTail.Conservative ⟨n,z,a,b,r⟩ ∧ TwoTail.Within ⟨n,z,a,b,r⟩ ∧
      TwoTail.Exact ⟨n,z,a,b,r⟩ ((TwoTail.optimum a b + r-1)/r) := by sorry
