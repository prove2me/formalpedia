-- Prove2me | Theorems.hex_42.hex_48.Thm_DynApproxIdx_Main_PairedResources_dynamic_paired_errata_resource_bounds
-- name    : DynApproxIdx.Main.PairedResources.dynamic_paired_errata_resource_bounds
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-17T23:32:42.691378+00:00
-- url     : https://prove2.me/theorems/424840d3-b71b-538b-8d47-3c83de3bda61
-- title:
--   Worst-case resource accounting for the dynamic paired errata block controller
-- statement:
--   Let $N>0$ be the insertion horizon, $L=\log_2(\max(2,N))$ and $G=(2cL)^k/k!$, with $k\le cL$. At each one-sided error budget $i\le k$, construction time and space per identifier, query setup, terminal copies per identifier and query range count are bounded by $U(cL)^i/i!$, for one $U\ge1$. Construct a paired cost by adding the two one-sided charges and crossing the terminal copies or query ranges. Each primitive per-point construction, storage and deletion charge and each rectangle setup charge is at most $U$. Then paired build and space per identifier and setup per block cost at most $3U^3G$. Paired deletion per identifier costs at most $U^3G$.
--
--   At each of the $\lfloor\log_2 N\rfloor+1$ levels, assume at most five retained completed slots and one partial slot, with physical space at most the level block length times the paired space charge per slot. Assume each resumable build fits the corresponding block length times the paired build charge. Schedule one integer build slice and one replay deletion per level on insertion, and one direct deletion per level on deletion, with bookkeeping at most $U$ per level. The total resident charge of these slots is at most $36NU^3G$. The insertion and deletion charges are at most $12LU^3G$ and $4LU^3G$, respectively.
--
--   A query pays ingress once and visits at most $5(\lfloor\log_2 N\rfloor+1)+1$ homes. Its setup charge is at most $33LU^3G$. Each home’s raw report count is bounded by its number of distinct matching identifiers times $(k+1)d(k)$, with $d(k)=3^k$ for edit distance and $d(k)=1$ for mismatches. For a nonnegative per-emission charge, add that rate times $(k+1)d(k)$ times the sum of the distinct matching identifiers over the live homes. The output coefficient does not multiply by the number of homes.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7.2 and the static-index improvement remark (s7_dynamic_errata.tex, lines 198–229). The delayed two-block construction and deletion replay are in lines 143–155. The parent task is the Prove2Me private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction

open DynApproxIdx.Main.PairedResources

theorem DynApproxIdx.Main.PairedResources.dynamic_paired_errata_resource_bounds
    {N k homes : ℕ} {c L U book emit ingress : ℝ} {edit : Bool}
    (data : StaticProfile)
    (completed : ℕ → Finset ℕ) (used : ℕ → ℕ → ℝ) (pending : ℕ → ℝ)
    (ticks : ℕ → ℕ) (work : ℕ → ℝ) (hits reported : ℕ → ℕ)
    (hN : 0 < N) (hL : L = Real.logb 2 (max 2 N : ℝ)) (hU : 1 ≤ U)
    (cap : (k : ℝ) ≤ c*L)
    (staticBuild : ∀ i ≤ k, data.build i ≤ U*F c L i)
    (staticSpace : ∀ i ≤ k, data.storage i ≤ U*F c L i)
    (staticQuery : ∀ i ≤ k, data.query i ≤ U*F c L i)
    (copiesNonneg : ∀ i ≤ k, 0 ≤ data.copies i)
    (rangesNonneg : ∀ i ≤ k, 0 ≤ data.ranges i)
    (copies : ∀ i ≤ k, data.copies i ≤ U*F c L i)
    (ranges : ∀ i ≤ k, data.ranges i ≤ U*F c L i)
    (pointBuild : 0 ≤ data.buildPoint ∧ data.buildPoint ≤ U)
    (pointSpace : 0 ≤ data.storePoint ∧ data.storePoint ≤ U)
    (pointDelete : 0 ≤ data.erasePoint ∧ data.erasePoint ≤ U)
    (rectangle : 0 ≤ data.testRectangle ∧ data.testRectangle ≤ U)
    (count : ∀ j < levels N, (completed j).card ≤ 5)
    (stored : ∀ j < levels N, ∀ b ∈ completed j, used j b ≤ (blockLength j : ℝ)*spaceCharge data k)
    (unfinished : ∀ j < levels N, pending j ≤ (blockLength j : ℝ)*spaceCharge data k)
    (build : ∀ j < levels N, (ticks j : ℝ) ≤ (blockLength j : ℝ)*buildCharge data k)
    (bookkeeping : book ≤ U)
    (emitNonneg : 0 ≤ emit) (nhomes : homes ≤ 5*levels N+1)
    (multiplicity : ∀ b < homes, reported b ≤ (k+1)*duplicates edit k*hits b)
    (query : ∀ b < homes, work b ≤ queryCharge data k + emit*reported b) :
    let G := F (2*c) L k
    buildCharge data k ≤ 3*U^3*G ∧ spaceCharge data k ≤ 3*U^3*G ∧
      deleteCharge data k ≤ U^3*G ∧ queryCharge data k ≤ 3*U^3*G ∧
      (∑ j ∈ Finset.range (levels N), ((∑ b ∈ completed j, used j b) + pending j)) ≤ 36*(N : ℝ)*U^3*G ∧
      (∑ j ∈ Finset.range (levels N), (((ticks j / blockLength j + 1 : ℕ) : ℝ) + deleteCharge data k + book)) ≤
        12*L*U^3*G ∧
      (∑ _j ∈ Finset.range (levels N), (deleteCharge data k+book)) ≤ 4*L*U^3*G ∧
      ingress + (∑ b ∈ Finset.range homes, work b) ≤
        ingress + 33*L*U^3*G + emit*((k+1)*duplicates edit k : ℕ)*(∑ b ∈ Finset.range homes, hits b : ℕ) := by sorry
