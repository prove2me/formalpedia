-- Prove2me | Theorems.hex_22.hex_dc.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_charges
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_regions_charges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:51.383555+00:00
-- url     : https://prove2.me/theorems/22dc1269-160b-51bc-b4a9-4513e4a9d725
-- title:
--   Figure 1 charges: conditioned at $\eta=1$, $b(B_i)\le(U/\eta)|J_i\cap B_i|$, and the overlapping regions have total mass $6>5$
-- statement:
--   This is the charging picture of Figure 1 in the source: "Both child regions retain $x$. The charge for $B_1$ belongs to the two terminals in $J_1$ and the charge for $B_2$ belongs to the two in $J_2$. The algorithm need not assign $x$ to a unique child." The accompanying text says: "This accounting permits genuine overlap ... This charge includes copies of any nontarget vertex shared by several regions." The charge is the third part of Lemma 3.1: $b(B)\le(U/\eta)\,|J\cap B|$ on a graph conditioned at rate $\eta$.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten.
--
--   Let $B_1$ and $B_2$ be the regions returned by the single oracle calls of Lemma 3.1 for $J_1=\{1,2\}$ and $J_2=\{3,4\}$ at $U=5$, with a fresh supersink $z\ge6$. Then, with unit masses $b\equiv1$:
--   1. $G$ is conditioned at rate $\eta=1$, i.e. $|X|\le f(X)$ for every $X\subseteq V\setminus\{q\}$;
--   2. each region's mass is charged to its own terminals:
--   $$
--   b(B_1)\le\frac{U}{\eta}\,|J_1\cap B_1|,\qquad b(B_2)\le\frac{U}{\eta}\,|J_2\cap B_2| ;
--   $$
--   3. the regions share $x$, and their total mass is $b(B_1)+b(B_2)=6$, which exceeds the $5$ nonroot vertices.
--
--   So the shared vertex is charged once per region, as the accounting of Theorem 3.2 allows.
--
--   **Formalization Note.** $G$ is the complete arc-record network of the example's capacity matrix, and conditioning is the mission predicate `Conditioned`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Figure 1 caption ('Both child regions retain x. The charge for B1 belongs to the two terminals in J1 and the charge for B2 belongs to the two in J2'), Section 3 'Overlapping regions' and Lemma 3.1 part 3.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_regions_charges (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- the two regions computed by Lemma 3.1 with U = 5
    let B₁ : Finset ℕ := (O ⟨enclosureNetwork G {1, 2} 5 z, 0, z⟩).shore.erase z
    let B₂ : Finset ℕ := (O ⟨enclosureNetwork G {3, 4} 5 z, 0, z⟩).shore.erase z
    -- with unit masses the graph is conditioned at rate η = 1 ...
    Conditioned G 0 (fun _ => 1) 1 ∧
    -- ... each region's mass is charged to its own terminals: b(B) ≤ (U/η) |J ∩ B| ...
    (mass (fun _ => 1) B₁ : ℝ) ≤ 5 / 1 * ((({1, 2} : Finset ℕ) ∩ B₁).card : ℝ) ∧
    (mass (fun _ => 1) B₂ : ℝ) ≤ 5 / 1 * ((({3, 4} : Finset ℕ) ∩ B₂).card : ℝ) ∧
    -- ... and the charges genuinely overlap: the regions share x, so their total mass 6
    -- exceeds the 5 nonroot vertices
    5 ∈ B₁ ∩ B₂ ∧ mass (fun _ => 1) B₁ + mass (fun _ => 1) B₂ = 6 ∧
    (G.vertices \ {0}).card = 5 := by sorry

end ChenCapacityTerminals.Exact.Batch
