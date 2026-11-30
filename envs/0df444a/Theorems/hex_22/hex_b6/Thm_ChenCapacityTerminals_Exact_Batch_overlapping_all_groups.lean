-- Prove2me | Theorems.hex_22.hex_b6.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_all_groups
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_all_groups
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:27:52.020882+00:00
-- url     : https://prove2.me/theorems/22b6a353-ed8f-5c07-b894-05cedc6c36ba
-- title:
--   Figure 1, every group: the Lemma 3.1 region of a nonempty terminal group $J$ at $U=5$ is $\{x\}\cup J$
-- statement:
--   This determines the Lemma 3.1 region of every terminal group in the "Overlapping regions" example of Section 3 of the source (Figure 1). The source explains: "including $x$ makes each selected terminal cost one and earn five, while adding an unselected terminal costs one. Excluding $x$ gives objective at least zero." It then treats the groups $J_1=\{1,2\}$ and $J_2=\{3,4\}$.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten.
--
--   Let $z\ge6$ be a fresh supersink. Then for every group $J\subseteq\{1,2,3,4\}$, the single Lemma 3.1 oracle call at $U=5$ returns (once $z$ is removed)
--   $$
--   B(J)=\begin{cases}\{x\}\cup J,& J\neq\emptyset,\\ \emptyset,& J=\emptyset.\end{cases}
--   $$
--   In particular, any two nonempty groups receive regions that overlap in $x$, however the terminals are split. This generalizes the two regions $\{x,1,2\}$ and $\{x,3,4\}$ of Figure 1.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork G J 5 z`. $G$ is the complete arc-record network of the example's capacity matrix, as in `ChenCapacityTerminals.Exact.Batch.overlapping_regions_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, 'Overlapping regions' (pp. 7-8) and Figure 1: 'including x makes each selected terminal cost one and earn five, while adding an unselected terminal costs one. Excluding x gives objective at least zero'; Lemma 3.1.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_all_groups (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- for every group J of terminals, the Lemma 3.1 oracle call at U = 5 returns {x} ∪ J,
    -- and nothing for the empty group
    ∀ J ⊆ ({1, 2, 3, 4} : Finset ℕ),
      (O ⟨enclosureNetwork G J 5 z, 0, z⟩).shore.erase z = if J = ∅ then ∅ else insert 5 J := by sorry

end ChenCapacityTerminals.Exact.Batch
