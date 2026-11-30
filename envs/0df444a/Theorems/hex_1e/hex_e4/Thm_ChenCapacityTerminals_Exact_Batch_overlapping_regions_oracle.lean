-- Prove2me | Theorems.hex_1e.hex_e4.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_oracle
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_regions_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:38.536082+00:00
-- url     : https://prove2.me/theorems/1ee4baae-95b9-450a-8e9d-7adc9e132b55
-- title:
--   Lemma 3.1 on Figure 1: the oracle's regions are exactly $\{x,1,2\}$ and $\{x,3,4\}$
-- statement:
--   This runs Lemma 3.1 of the source, one group of terminals with one fixed-pair flow, on the "Overlapping regions" example of Section 3 (Figure 1). Lemma 3.1 attaches a supersink $z$ with arcs $t\to z$ of capacity $U$ for $t\in J$, and takes a minimum $r$-$z$ shore without $z$ as the region $B$. The example says: "Use $U=5$. For $J_1=\{1,2\}$ the unique minimizing region is $\{x,1,2\}$, and for $J_2=\{3,4\}$ it is $\{x,3,4\}$ ... The two regions share $x$."
--
--   Let $O$ be any lawful exact oracle, and let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten for each terminal $i$.
--
--   Let $z\ge6$ be a fresh supersink. Then:
--   1. the single oracle call on the supersink network for $J_1=\{1,2\}$ returns the region $\{x,1,2\}$ once $z$ is removed;
--   2. the call for $J_2=\{3,4\}$ returns $\{x,3,4\}$;
--   3. every terminal has a minimum $q$-to-$t$ sink side inside its own group's region.
--
--   Whatever ties the oracle breaks, the two regions computed by Lemma 3.1 overlap in $x$.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork G J 5 z`, and $G$ is the complete arc-record network of the example's capacity matrix, as in `ChenCapacityTerminals.Exact.Batch.overlapping_regions_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Lemma 3.1 and Section 3 paragraph 'Overlapping regions' with Figure 1 (pp. 6-8): 'Use U = 5. For J1 = {1,2} the unique minimizing region is {x,1,2}, and for J2 = {3,4} it is {x,3,4}'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_regions_oracle (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- Lemma 3.1 with U = 5: the single oracle call for J₁ = {1,2} returns the region {x,1,2} ...
    (O ⟨enclosureNetwork G {1, 2} 5 z, 0, z⟩).shore.erase z = {5, 1, 2} ∧
    -- ... the call for J₂ = {3,4} returns the region {x,3,4} ...
    (O ⟨enclosureNetwork G {3, 4} 5 z, 0, z⟩).shore.erase z = {5, 3, 4} ∧
    -- ... and each terminal has a minimum q-to-t sink side inside its own region
    (∀ t ∈ ({1, 2} : Finset ℕ), ∃ X, OptimalPair G 0 t X ∧ X ⊆ {5, 1, 2}) ∧
    (∀ t ∈ ({3, 4} : Finset ℕ), ∃ X, OptimalPair G 0 t X ∧ X ⊆ {5, 3, 4}) := by sorry

end ChenCapacityTerminals.Exact.Batch
