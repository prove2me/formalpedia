-- Prove2me | solution 1 for ErdosHajnal.c5
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T19:39:27.352622+00:00
-- url     : https://prove2.me/submissions/a3a78183-b145-4cb1-9e4e-1b46df438f13

/-
Adapted from the Apache-2.0 Lean formalization by Édouard Bonnet and Codex 5.6 and 6.
Source: https://github.com/EdouardBonnet/EH-C5/tree/63f5c9284f82bad4ea622526b93c4ddfb95fcae6
The upstream Apache License is reproduced below.
This port connects the checked proof implementations, calls Mathlib's regularity theorem directly,
and converts the integer power bound to Prove2Me's real-exponent formulation.
Original mathematical result by Maria Chudnovsky, Alex Scott, Paul Seymour and Sophie Spirkl,
Erdős–Hajnal for graphs with no 5-hole, https://doi.org/10.1112/plms.12504.
-/
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

set_option autoImplicit false

section
/- Source module: Lax54/GraphDefinitions.lean -/

/-!
---
title: Finite graph notions for the five-cycle Erdős–Hajnal theorem
type: definition
---
This module defines the graph-theoretic notions used in the formalization.
The graph $C_5$ is the cycle on five vertices, and induced-$C_5$-freeness is
expressed using mathlib's induced-containment relation. For a finite graph
$G$, the homogeneous number is
$h(G)=\max\{\alpha(G),\omega(G)\}$ and
$\kappa(G)=\alpha(G)\omega(G)$. The module also defines $q$-critical graphs,
the stable hubbed comb of Lemma 3.1, and the sparse-side and low-degree-side
conclusions used in Rödl's theorem and Lemma 4.3.
-/

open Finset
open scoped SimpleGraph

namespace Lax54.GraphDefinitions

universe u

/-- The five-cycle. -/
abbrev C5 : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

/-- A graph has no induced copy of the five-cycle. -/
def IsC5Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ¬ C5 ⊴ G

/-- The largest cardinality of a clique or stable set in a finite graph. -/
noncomputable def homogeneousNumber {V : Type u} (G : SimpleGraph V) : ℕ :=
  max G.cliqueNum G.indepNum

/-- The product `ω(G) · α(G)` used in the critical-graph argument. -/
noncomputable def kappa {V : Type u} (G : SimpleGraph V) : ℕ :=
  G.cliqueNum * G.indepNum

/--
A graph is `q`-critical if `kappa G ^ q < |V(G)|`, while every proper
vertex-induced subgraph `G[S]` satisfies `|S| ≤ kappa (G[S]) ^ q`.
-/
def IsQCritical {V : Type u} [Fintype V] (q : ℕ) (G : SimpleGraph V) : Prop :=
  kappa G ^ q < Fintype.card V ∧
    ∀ S : Finset V, S.card < Fintype.card V →
      S.card ≤ kappa (G.induce (S : Set V)) ^ q

/--
A comb whose teeth form a stable set, together with the hub vertex from
Lemma 3.1. The hub is adjacent to every tooth and nonadjacent to every block.
The tooth `a_i` is adjacent to its block `B_i` and nonadjacent to every other
block.
-/
structure StableHubComb {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ) where
  tooth : Fin t → V
  block : Fin t → Finset V
  hub : V
  tooth_injective : Function.Injective tooth
  blocks_disjoint : ∀ {i j : Fin t}, i ≠ j → Disjoint (block i) (block j)
  tooth_not_mem : ∀ i j : Fin t, tooth i ∉ block j
  hub_not_mem : ∀ i : Fin t, hub ∉ block i
  tooth_adj_block : ∀ i : Fin t, ∀ x ∈ block i, G.Adj (tooth i) x
  tooth_nonadj_other : ∀ {i j : Fin t}, i ≠ j →
    ∀ x ∈ block j, ¬ G.Adj (tooth i) x
  teeth_stable : ∀ {i j : Fin t}, i ≠ j → ¬ G.Adj (tooth i) (tooth j)
  hub_adj_tooth : ∀ i : Fin t, G.Adj hub (tooth i)
  hub_nonadj_block : ∀ i : Fin t, ∀ x ∈ block i, ¬ G.Adj hub x

/-- The vertices of `G` all have degree at most `d`. -/
def MaximumDegreeAtMost {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ v : V, G.degree v ≤ d

/--
The low-density alternative in Rödl's theorem. Either the graph or its
complement has edge density at most `1/E`; the definition clears the
denominator.
-/
def HasSparseSide {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : ℕ) : Prop :=
  E * 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) ∨
    E * 2 * Gᶜ.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1)

/--
The maximum-degree version of the sparse-side conclusion. The witness `X`
satisfies `|V(G)| ≤ D|X|`; in either `G[X]` or its complement, every degree
`d(x)` satisfies `E d(x) < |X|`.
-/
def HasLowDegreeSide {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E D : ℕ) : Prop :=
  ∃ X : Finset V,
    Fintype.card V ≤ D * X.card ∧
      ((∀ x : {v : V // v ∈ X},
          E * (G.induce (X : Set V)).degree x < X.card) ∨
       (∀ x : {v : V // v ∈ X},
          E * (Gᶜ.induce (X : Set V)).degree x < X.card))

end Lax54.GraphDefinitions
end

section
/- Source module: Lax54/BipartiteCombLemma.lean -/

/-!
---
title: Bipartite comb lemma
type: lemma
---
The $d=1/2$ case of Theorem 2.1, with denominators cleared. Let $A$ and $B$ be
disjoint vertex sets. Suppose that every vertex of $B$ has a neighbor in $A$
and that every vertex of $A$ has at most $\Delta$ neighbors in $B$. For every
$\Gamma>0$, either there is a comb with $t\geq 1$ teeth whose blocks satisfy
$\Gamma\leq t^2|B_i|$, or
$|B|^2\leq 128^2\Gamma\Delta$.

The constant $128$ is an absolute constant obtained from an integral
four-adic form of the peeling argument. Its precise value is not used later.
-/

namespace Lax54.BipartiteCombLemma

universe u

/--
A comb with distinct teeth in `A` and pairwise disjoint blocks in `B`. Each
tooth is adjacent to its own block and nonadjacent to every other block.
-/
structure CombBetween {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (t : ℕ) where
  tooth : Fin t → V
  block : Fin t → Finset V
  tooth_mem : ∀ i, tooth i ∈ A
  tooth_injective : Function.Injective tooth
  block_subset : ∀ i, block i ⊆ B
  blocks_disjoint : ∀ {i j}, i ≠ j → Disjoint (block i) (block j)
  tooth_adj_block : ∀ i, ∀ x ∈ block i, G.Adj (tooth i) x
  tooth_nonadj_other : ∀ {i j}, i ≠ j →
    ∀ x ∈ block j, ¬ G.Adj (tooth i) x

/-- The sparse alternative in the `d = 1/2` case of Theorem 2.1. -/
def SmallSideBound (C Gamma Delta b : ℕ) : Prop :=
  b ^ 2 ≤ C ^ 2 * Gamma * Delta

end Lax54.BipartiteCombLemma
end

section
/- Source module: Lax54/KeyCombLemma.lean -/

/-!
---
title: Stable hubbed comb in a critical graph
type: lemma
---
Lemma 3.1 of the paper, with reciprocal integer parameters. Let
$K=2^{20}$. For every sufficiently large $E$, every $D>0$, and every lower
bound $Q$, there is an exponent $q\geq\max\{3,Q\}$ with the following
property. If $G$ is $q$-critical, $|V(G)|\leq D|X|$, and
$E\deg_{G[X]}(x)<|X|$ for every $x\in X$, then $G$ contains a stable hubbed
comb such that $E\leq Kt$ and
$E|X|\leq Kt^2|B_i|$ for every block $B_i$.

The absolute constant $K$ replaces the constant $400$ in the paper to
accommodate the integral form of Theorem 2.1. Its value does not affect the
Erdős–Hajnal conclusion.
-/

namespace Lax54.KeyCombLemma

open Lax54.GraphDefinitions

universe u

/-- The absolute constant in the integral form of the key comb lemma. -/
def keyCombConstant : ℕ := 2 ^ 20

/-- A sufficient lower bound on the sparsity parameter for obtaining at least two teeth. -/
def keySparsityThreshold : ℕ := 2 * keyCombConstant

end Lax54.KeyCombLemma
end

section
/- Source module: Lax54Proofs/GraphComplements.lean -/

namespace Lax54Proofs

open scoped SimpleGraph Matrix
open Lax54.GraphDefinitions

universe u

/-- Taking an induced subgraph commutes with graph complementation. -/
theorem compl_induce_eq_induce_compl
    {V : Type u} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext x y
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

/-- The permutation of `Fin 5` given by multiplication by two modulo five. -/
def c5ComplementEquiv : Fin 5 ≃ Fin 5 where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The five-cycle is self-complementary. -/
def c5ComplementIso : C5 ≃g C5ᶜ where
  toEquiv := c5ComplementEquiv
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      decide

/-- Induced-`C₅`-freeness is invariant under graph complementation. -/
theorem IsC5Free.compl {V : Type u} {G : SimpleGraph V}
    (hfree : IsC5Free G) : IsC5Free Gᶜ := by
  intro hcopy
  apply hfree
  have hc : C5ᶜ ⊴ G := by
    simpa using hcopy.compl
  exact c5ComplementIso.isIndContained.trans hc

/-- The product `κ = ωα` is invariant under complementation. -/
@[simp] theorem kappa_compl {V : Type u} (G : SimpleGraph V) :
    kappa Gᶜ = kappa G := by
  simp [kappa, mul_comm]

/-- `q`-criticality is invariant under graph complementation. -/
theorem IsQCritical.compl {V : Type u} [Fintype V]
    {G : SimpleGraph V} {q : ℕ} (hcritical : IsQCritical q G) :
    IsQCritical q Gᶜ := by
  constructor
  · simpa using hcritical.1
  · intro S hS
    have h := hcritical.2 S hS
    simpa [← compl_induce_eq_induce_compl] using h

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/CombC5.lean -/

namespace Lax54Proofs

open Finset
open scoped SimpleGraph Matrix
open Lax54.GraphDefinitions

universe u

/-- Distinct blocks of a stable hubbed comb in a `C₅`-free graph are anticomplete. -/
theorem StableHubComb.blocks_anticomplete_of_c5Free
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} (C : StableHubComb G t) (hfree : IsC5Free G) :
    ∀ {i j : Fin t}, i ≠ j →
      ∀ x ∈ C.block i, ∀ y ∈ C.block j, ¬ G.Adj x y := by
  intro i j hij x hx y hy hxy
  apply hfree
  have hxy_ne : x ≠ y := by
    intro h
    subst y
    exact (Finset.disjoint_left.mp (C.blocks_disjoint hij)) hx hy
  have hx_tj : x ≠ C.tooth j := by
    intro h
    exact C.tooth_not_mem j i (h ▸ hx)
  have hx_hub : x ≠ C.hub := by
    intro h
    exact C.hub_not_mem i (h ▸ hx)
  have hx_ti : x ≠ C.tooth i := by
    intro h
    exact C.tooth_not_mem i i (h ▸ hx)
  have hy_tj : y ≠ C.tooth j := by
    intro h
    exact C.tooth_not_mem j j (h ▸ hy)
  have hy_hub : y ≠ C.hub := by
    intro h
    exact C.hub_not_mem j (h ▸ hy)
  have hy_ti : y ≠ C.tooth i := by
    intro h
    exact C.tooth_not_mem i j (h ▸ hy)
  have htj_hub : C.tooth j ≠ C.hub := by
    intro h
    exact G.loopless.irrefl _ (h ▸ C.hub_adj_tooth j)
  have htj_ti : C.tooth j ≠ C.tooth i :=
    C.tooth_injective.ne hij.symm
  have hhub_ti : C.hub ≠ C.tooth i := by
    intro h
    exact G.loopless.irrefl _ (h ▸ C.hub_adj_tooth i)
  have hy_tj_adj : G.Adj y (C.tooth j) :=
    (C.tooth_adj_block j y hy).symm
  have htj_hub_adj : G.Adj (C.tooth j) C.hub :=
    (C.hub_adj_tooth j).symm
  have hhub_ti_adj : G.Adj C.hub (C.tooth i) :=
    C.hub_adj_tooth i
  have hti_x_adj : G.Adj (C.tooth i) x :=
    C.tooth_adj_block i x hx
  have hx_tj_nonadj : ¬ G.Adj x (C.tooth j) := by
    simpa [G.adj_comm] using C.tooth_nonadj_other hij.symm x hx
  have hx_hub_nonadj : ¬ G.Adj x C.hub := by
    simpa [G.adj_comm] using C.hub_nonadj_block i x hx
  have hy_hub_nonadj : ¬ G.Adj y C.hub := by
    simpa [G.adj_comm] using C.hub_nonadj_block j y hy
  have hy_ti_nonadj : ¬ G.Adj y (C.tooth i) := by
    simpa [G.adj_comm] using C.tooth_nonadj_other hij y hy
  have htj_ti_nonadj : ¬ G.Adj (C.tooth j) (C.tooth i) :=
    C.teeth_stable hij.symm
  let f : Fin 5 → V := ![x, y, C.tooth j, C.hub, C.tooth i]
  refine ⟨{
    toFun := f
    inj' := ?_
    map_rel_iff' := ?_
  }⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp_all [f, Matrix.cons_val_zero, Matrix.cons_val_one]
  · intro a b
    change G.Adj (f a) (f b) ↔ _
    fin_cases a <;> fin_cases b <;>
      simp_all [f, SimpleGraph.cycleGraph_adj, Fin.ext_iff, G.adj_comm] <;>
      decide

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/KappaBlocks.lean -/

namespace Lax54Proofs

open Finset
open scoped BigOperators SimpleGraph
open Lax54.GraphDefinitions

universe u

/-- Taking a vertex-induced subgraph cannot increase the clique number. -/
theorem cliqueNum_induce_finset_le
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V) :
    (G.induce (B : Set V)).cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨K, hK⟩ := (G.induce (B : Set V)).exists_isNClique_cliqueNum
  let e : {x : V // x ∈ B} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let K' : Finset V := K.map e
  have hK'_clique : G.IsClique (K' : Set V) := by
    intro x hx y hy hxy
    change x ∈ K' at hx
    change y ∈ K' at hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hK.isClique hx' hy' (by simpa [e] using hxy)
  calc
    (G.induce (B : Set V)).cliqueNum = K.card := hK.card_eq.symm
    _ = K'.card := by simp [K']
    _ ≤ G.cliqueNum := hK'_clique.card_le_cliqueNum

/--
Independent sets chosen inside pairwise anticomplete blocks can be united; in
particular, the sum of the blocks' independence numbers is at most that of the
ambient graph.
-/
theorem sum_indepNum_induce_le
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} (B : Fin t → Finset V)
    (hdisj : ∀ {i j : Fin t}, i ≠ j → Disjoint (B i) (B j))
    (hanti : ∀ {i j : Fin t}, i ≠ j →
      ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y) :
    ∑ i : Fin t, (G.induce (B i : Set V)).indepNum ≤ G.indepNum := by
  classical
  let I (i : Fin t) : Finset {x : V // x ∈ B i} :=
    Classical.choose (G.induce (B i : Set V)).exists_isNIndepSet_indepNum
  have hI (i : Fin t) :
      (G.induce (B i : Set V)).IsNIndepSet
        (G.induce (B i : Set V)).indepNum (I i) :=
    Classical.choose_spec (G.induce (B i : Set V)).exists_isNIndepSet_indepNum
  let e (i : Fin t) : {x : V // x ∈ B i} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let J (i : Fin t) : Finset V := (I i).map (e i)
  have hJ_subset (i : Fin t) : J i ⊆ B i := by
    intro x hx
    obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx
    exact x'.property
  have hJ_indep (i : Fin t) : G.IsIndepSet (J i : Set V) := by
    intro x hx y hy hxy
    change x ∈ J i at hx
    change y ∈ J i at hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact (hI i).isIndepSet hx' hy' (by simpa [e] using hxy)
  have hJ_disj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)) J := by
    intro i _ j _ hij
    exact (hdisj hij).mono (hJ_subset i) (hJ_subset j)
  let U : Finset V := Finset.univ.biUnion J
  have hU_indep : G.IsIndepSet (U : Set V) := by
    intro x hx y hy hxy
    change x ∈ U at hx
    change y ∈ U at hy
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, -, hyj⟩ := Finset.mem_biUnion.mp hy
    by_cases hij : i = j
    · subst j
      exact hJ_indep i hxi hyj hxy
    · exact hanti hij x (hJ_subset i hxi) y (hJ_subset j hyj)
  have hJ_card (i : Fin t) :
      (J i).card = (G.induce (B i : Set V)).indepNum := by
    simpa [J] using (hI i).card_eq
  calc
    ∑ i : Fin t, (G.induce (B i : Set V)).indepNum =
        ∑ i : Fin t, (J i).card := by simp_rw [hJ_card]
    _ = U.card := by
      symm
      simpa [U] using Finset.card_biUnion hJ_disj
    _ ≤ G.indepNum := hU_indep.card_le_indepNum

/-- The sum of `κ` over pairwise anticomplete induced blocks is at most `κ(G)`. -/
theorem sum_kappa_induce_le
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : ℕ} (B : Fin t → Finset V)
    (hdisj : ∀ {i j : Fin t}, i ≠ j → Disjoint (B i) (B j))
    (hanti : ∀ {i j : Fin t}, i ≠ j →
      ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y) :
    ∑ i : Fin t, kappa (G.induce (B i : Set V)) ≤ kappa G := by
  classical
  calc
    ∑ i : Fin t, kappa (G.induce (B i : Set V)) =
        ∑ i : Fin t, (G.induce (B i : Set V)).cliqueNum *
          (G.induce (B i : Set V)).indepNum := by rfl
    _ ≤ ∑ i : Fin t, G.cliqueNum *
          (G.induce (B i : Set V)).indepNum := by
      exact Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul_right _ (cliqueNum_induce_finset_le G (B i))
    _ = G.cliqueNum * ∑ i : Fin t, (G.induce (B i : Set V)).indepNum := by
      rw [Finset.mul_sum]
    _ ≤ G.cliqueNum * G.indepNum :=
      Nat.mul_le_mul_left _ (sum_indepNum_induce_le B hdisj hanti)
    _ = kappa G := rfl

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/AveragingLemma.lean -/

namespace Lax54Proofs

open Finset
open scoped BigOperators

universe u

/-- Ordered edges of an induced graph are the ordered edges of the ambient
graph with both endpoints in the inducing set. -/
theorem twice_card_edges_induce_eq_card_interedges
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) :
    2 * (G.induce (Y : Set V)).edgeFinset.card = (G.interedges Y Y).card := by
  rw [SimpleGraph.two_mul_card_edgeFinset]
  refine Finset.card_bij
    (fun p (_ : p ∈ (Finset.univ.filter fun (x, y) ↦
      (G.induce (Y : Set V)).Adj x y)) ↦ (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨p.1.2, p.2.2, hp⟩
  · intro a ha b hb hab
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hab)
    · exact Subtype.ext (congrArg Prod.snd hab)
  · intro p hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    have hpm := hp
    let x : {v : V // v ∈ Y} := ⟨p.1, hpm.1⟩
    let y : {v : V // v ∈ Y} := ⟨p.2, hpm.2.1⟩
    refine ⟨(x, y), ?_, rfl⟩
    simpa [x, y] using hpm.2.2

/-- Double-count ordered edges over all `k`-subsets. Every ordered edge is
contained in exactly `choose (n-2) (k-2)` such subsets. -/
theorem sum_card_interedges_powersetCard
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Finset V) (k : ℕ) (hk : 2 ≤ k) :
    ∑ Y ∈ Z.powersetCard k, (G.interedges Y Y).card =
      (G.interedges Z Z).card * Nat.choose (Z.card - 2) (k - 2) := by
  classical
  let Ω := Z.powersetCard k
  let D := G.interedges Z Z
  calc
    ∑ Y ∈ Ω, (G.interedges Y Y).card =
        ∑ Y ∈ Ω, ∑ e ∈ D, if ({e.1, e.2} : Finset V) ⊆ Y then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro Y hY
      have hYZ : Y ⊆ Z := (Finset.mem_powersetCard.mp hY).1
      rw [← Finset.card_filter]
      congr 1
      ext e
      rw [Finset.mem_filter, SimpleGraph.mem_interedges_iff]
      constructor
      · rintro ⟨he₁, he₂, hadj⟩
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.mem_interedges_iff]
          exact ⟨hYZ he₁, hYZ he₂, hadj⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact he₁
          · exact he₂
      · rintro ⟨heD, hpair⟩
        rw [SimpleGraph.mem_interedges_iff] at heD
        exact ⟨hpair (by simp), hpair (by simp), heD.2.2⟩
    _ = ∑ e ∈ D, ∑ Y ∈ Ω,
          if ({e.1, e.2} : Finset V) ⊆ Y then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ _e ∈ D, Nat.choose (Z.card - 2) (k - 2) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.card_filter]
      have hedata : e.1 ∈ Z ∧ e.2 ∈ Z ∧ G.Adj e.1 e.2 := by
        rw [SimpleGraph.mem_interedges_iff] at he
        exact he
      have hadj : G.Adj e.1 e.2 := hedata.2.2
      have hpair : ({e.1, e.2} : Finset V).card = 2 := by
        simp [G.ne_of_adj hadj]
      rw [Finset.card_filter_powersetCard_subset
        ({e.1, e.2} : Finset V) Z k
          (by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hedata.1
            · exact hedata.2.1)
          (by omega)]
      simp [hpair]
    _ = (G.interedges Z Z).card * Nat.choose (Z.card - 2) (k - 2) := by
      simp [D]

/-- The binomial identity obtained by marking an ordered pair in a
`k`-subset. -/
theorem choose_mul_falling_two
    (n k : ℕ) (hk : 2 ≤ k) :
    Nat.choose n k * k * (k - 1) =
      n * (n - 1) * Nat.choose (n - 2) (k - 2) := by
  have hchoose := Nat.choose_mul (n := n) (k := k) (s := 2) hk
  rw [Nat.choose_two_right, Nat.choose_two_right] at hchoose
  have hk_even : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  have hn_even : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have hk_cancel : k * (k - 1) / 2 * 2 = k * (k - 1) :=
    Nat.div_mul_cancel hk_even
  have hn_cancel : n * (n - 1) / 2 * 2 = n * (n - 1) :=
    Nat.div_mul_cancel hn_even
  calc
    Nat.choose n k * k * (k - 1) =
        Nat.choose n k * (k * (k - 1)) := by ring
    _ = Nat.choose n k * ((k * (k - 1) / 2) * 2) := by
      rw [hk_cancel]
    _ = (Nat.choose n k * (k * (k - 1) / 2)) * 2 := by ring
    _ = ((n * (n - 1) / 2) * Nat.choose (n - 2) (k - 2)) * 2 := by
      rw [hchoose]
    _ = ((n * (n - 1) / 2) * 2) * Nat.choose (n - 2) (k - 2) := by ring
    _ = n * (n - 1) * Nat.choose (n - 2) (k - 2) := by rw [hn_cancel]

/-- Averaging over all `k`-subsets produces one whose ordered-edge density is
no larger than that of the ambient graph. -/
theorem exists_sparse_powersetCard
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Finset V) (E k : ℕ) (hk : 2 ≤ k)
    (hkn : k ≤ Z.card)
    (hsparse : E * 2 * (G.induce (Z : Set V)).edgeFinset.card ≤
      Z.card * (Z.card - 1)) :
    ∃ Y ∈ Z.powersetCard k,
      E * (G.interedges Y Y).card ≤ k * (k - 1) := by
  classical
  let Ω := Z.powersetCard k
  have hΩ : Ω.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.powersetCard_eq_empty]
    omega
  have hinteredges_univ :
      (G.interedges Z Z).card =
        2 * (G.induce (Z : Set V)).edgeFinset.card :=
    (twice_card_edges_induce_eq_card_interedges G Z).symm
  have htotal :
      ∑ Y ∈ Ω, E * (G.interedges Y Y).card ≤
        ∑ _Y ∈ Ω, k * (k - 1) := by
    rw [← Finset.mul_sum, sum_card_interedges_powersetCard G Z k hk,
      hinteredges_univ]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [show Ω.card = Nat.choose Z.card k by simp [Ω]]
    calc
      E * (2 * (G.induce (Z : Set V)).edgeFinset.card *
          Nat.choose (Z.card - 2) (k - 2)) =
          (E * 2 * (G.induce (Z : Set V)).edgeFinset.card) *
            Nat.choose (Z.card - 2) (k - 2) := by ring
      _ ≤ (Z.card * (Z.card - 1)) *
            Nat.choose (Z.card - 2) (k - 2) :=
        Nat.mul_le_mul_right _ hsparse
      _ = Nat.choose Z.card k * (k * (k - 1)) := by
        rw [← choose_mul_falling_two Z.card k hk]
        ring
  obtain ⟨Y, hYΩ, hY⟩ := Finset.exists_le_of_sum_le hΩ htotal
  exact ⟨Y, hYΩ, hY⟩

/--
An elementary averaging principle: if each of `N` values were at least `b`,
their sum would be at least `N*b`. Thus a strict upper bound on the sum gives
a value below `b`.
-/
theorem exists_lt_of_sum_lt_card_mul
    {I : Type u} [Fintype I] (f : I → ℕ) (b : ℕ)
    (h : ∑ i, f i < Fintype.card I * b) : ∃ i, f i < b := by
  by_contra hn
  push Not at hn
  have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hn i
  have : Fintype.card I * b ≤ ∑ i, f i := by
    simpa using this
  omega

/-- If at most `m-1` vertices are bad in a `2m-1` set, at least `m` are good. -/
theorem card_filter_ge_of_bad_lt
    {V : Type u} [DecidableEq V] (Y : Finset V) (bad : V → Prop)
    [DecidablePred bad] (m : ℕ) (hY : Y.card = 2 * m - 1)
    (hbad : (Y.filter bad).card < m) :
    m ≤ (Y.filter fun x ↦ ¬ bad x).card := by
  have hpartition := Finset.card_filter_add_card_filter_not (s := Y) bad
  omega

/--
The second half of the paper's proof of Lemma 4.2: from a `2m-1` vertex set
with fewer than `m` high-degree vertices, choose `m` low-degree vertices.
-/
theorem choose_low_degree_subset
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) (E m b : ℕ)
    (hY : Y.card = 2 * m - 1)
    (hbad : (Y.attach.filter fun y ↦
      b < E * (G.induce (Y : Set V)).degree y).card < m) :
    ∃ X : Finset V, X ⊆ Y ∧ X.card = m ∧
      ∀ x : {v : V // v ∈ X}, E * (G.induce (X : Set V)).degree x ≤ b := by
  classical
  let bad : V → Prop := fun y ↦
    ∃ hy : y ∈ Y, b < E * (G.induce (Y : Set V)).degree ⟨y, hy⟩
  let good := Y.filter fun y ↦ ¬ bad y
  have hgood : m ≤ good.card := by
    apply card_filter_ge_of_bad_lt Y bad m hY
    let source := Y.attach.filter fun y ↦
      b < E * (G.induce (Y : Set V)).degree y
    have hcardeq : source.card = (Y.filter bad).card := by
      refine Finset.card_bij (fun y (_ : y ∈ source) ↦ y.1) ?_ ?_ ?_
      · intro y hy
        have hydata := Finset.mem_filter.mp hy
        rw [Finset.mem_filter]
        exact ⟨y.2, ⟨y.2, hydata.2⟩⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        exact Subtype.ext heq
      · intro y hy
        have hydata := Finset.mem_filter.mp hy
        have hyY : y ∈ Y := hydata.1
        have hybad : bad y := hydata.2
        change ∃ hy' : y ∈ Y,
          b < E * (G.induce (Y : Set V)).degree ⟨y, hy'⟩ at hybad
        obtain ⟨hy', hineq⟩ := hybad
        let y' : {v : V // v ∈ Y} := ⟨y, hyY⟩
        refine ⟨y', ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_attach _ _, by simpa [y'] using hineq⟩
    rw [← hcardeq]
    exact hbad
  obtain ⟨X, hXY, hXcard⟩ := Finset.exists_subset_card_eq hgood
  have hXY' : X ⊆ Y := hXY.trans (Finset.filter_subset _ _)
  refine ⟨X, hXY', hXcard, ?_⟩
  intro x
  have hxgood : x.1 ∈ good := hXY x.2
  have hxY : x.1 ∈ Y := (Finset.mem_filter.mp hxgood).1
  have hlowY : E * (G.induce (Y : Set V)).degree ⟨x.1, hxY⟩ ≤ b := by
    have := (Finset.mem_filter.mp hxgood).2
    simp only [bad, not_exists] at this
    exact le_of_not_gt (this hxY)
  have hdeg : (G.induce (X : Set V)).degree x ≤
      (G.induce (Y : Set V)).degree ⟨x.1, hxY⟩ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    rw [← Finset.card_map (f := Function.Embedding.subtype (fun v ↦ v ∈ X)),
      ← Finset.card_map (f := Function.Embedding.subtype (fun v ↦ v ∈ Y))]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    let wY : {v : V // v ∈ Y} := ⟨w.1, hXY' w.2⟩
    refine Finset.mem_map.mpr ⟨wY, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  exact (Nat.mul_le_mul_left E hdeg).trans hlowY

/-- In the sampled `2m-1` set, fewer than `m` vertices can exceed the
degree threshold `4(m-1)/E`. -/
theorem card_high_degree_lt
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Y : Finset V) (E m : ℕ) (hm : 2 ≤ m)
    (hY : Y.card = 2 * m - 1)
    (havg : E * (G.interedges Y Y).card ≤
      (2 * m - 1) * (2 * m - 1 - 1)) :
    (Y.attach.filter fun y ↦
      4 * (m - 1) < E * (G.induce (Y : Set V)).degree y).card < m := by
  classical
  let H := G.induce (Y : Set V)
  let bad := Y.attach.filter fun y ↦ 4 * (m - 1) < E * H.degree y
  have hsum_eq :
      ∑ y ∈ Y.attach, E * H.degree y = E * (G.interedges Y Y).card := by
    calc
      ∑ y ∈ Y.attach, E * H.degree y = E * ∑ y ∈ Y.attach, H.degree y := by
        rw [Finset.mul_sum]
      _ = E * ∑ y : {v : V // v ∈ Y}, H.degree y := by
        rw [Finset.attach_eq_univ]
      _ = E * (2 * H.edgeFinset.card) := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      _ = E * (G.interedges Y Y).card := by
        rw [twice_card_edges_induce_eq_card_interedges]
  have hbad_each : ∀ y ∈ bad,
      4 * (m - 1) + 1 ≤ E * H.degree y := by
    intro y hy
    have := (Finset.mem_filter.mp hy).2
    omega
  have hbad_lower : bad.card * (4 * (m - 1) + 1) ≤
      ∑ y ∈ Y.attach, E * H.degree y := by
    calc
      bad.card * (4 * (m - 1) + 1) =
          ∑ _y ∈ bad, (4 * (m - 1) + 1) := by simp
      _ ≤ ∑ y ∈ bad, E * H.degree y :=
        Finset.sum_le_sum hbad_each
      _ ≤ ∑ y ∈ Y.attach, E * H.degree y :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change bad.card < m
  by_contra hnot
  have hmbad : m ≤ bad.card := by omega
  have hlower : m * (4 * (m - 1) + 1) ≤
      ∑ y ∈ Y.attach, E * H.degree y :=
    (Nat.mul_le_mul_right _ hmbad).trans hbad_lower
  have hupper : ∑ y ∈ Y.attach, E * H.degree y ≤
      (2 * m - 1) * (2 * m - 1 - 1) := by
    rw [hsum_eq]
    exact havg
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := by
    use m - 2
    omega
  have h₁ : r + 2 - 1 = r + 1 := by omega
  have h₂ : 2 * (r + 2) - 1 = 2 * r + 3 := by omega
  rw [h₁] at hlower
  rw [h₂] at hupper
  have h₃ : 2 * r + 3 - 1 = 2 * r + 2 := by omega
  rw [h₃] at hupper
  have hgap :
      (r + 2) * (4 * (r + 1) + 1) =
        (2 * r + 3) * (2 * r + 2) + (3 * r + 4) := by ring
  omega

/--
Proof of Lemma 4.2. Average the ordered edge count over all
$(2m-1)$-element subsets, select a subset no denser than the ambient graph,
and retain $m$ vertices whose degrees do not exceed the stated bound.
-/
theorem sparse_graph_thinning :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (Z : Finset V) (E m : ℕ),
      0 < E → 2 * m ≤ Z.card + 1 →
      E * 2 * (G.induce (Z : Set V)).edgeFinset.card ≤
        Z.card * (Z.card - 1) →
      ∃ X : Finset V, X ⊆ Z ∧ X.card = m ∧
        ∀ x : {v : V // v ∈ X},
          E * (G.induce (X : Set V)).degree x ≤ 4 * (m - 1) := by
  intro V _ _ G _ Z E m hE hsize hsparse
  classical
  rcases m with _ | _ | m
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro x
    exact (Finset.notMem_empty x.1 x.2).elim
  · have hcard : 0 < Z.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
    refine ⟨{v}, by simpa, by simp, ?_⟩
    intro x
    have hdeg :
        (G.induce (({v} : Finset V) : Set V)).degree x < 1 := by
      simpa only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton] using
        (G.induce (({v} : Finset V) : Set V)).degree_lt_card_verts x
    have hdeg0 :
        (G.induce (({v} : Finset V) : Set V)).degree x = 0 := by omega
    rw [hdeg0]
    simp
  · let M := m + 2
    let k := 2 * M - 1
    have hM : 2 ≤ M := by omega
    have hk : 2 ≤ k := by
      dsimp [k, M]
      omega
    have hkn : k ≤ Z.card := by
      dsimp [k, M]
      omega
    obtain ⟨Y, hYmem, havg⟩ :=
      exists_sparse_powersetCard G Z E k hk hkn hsparse
    have hYcard : Y.card = 2 * M - 1 := by
      exact (Finset.mem_powersetCard.mp hYmem).2
    have hbad := card_high_degree_lt G Y E M hM hYcard (by simpa [k] using havg)
    obtain ⟨X, _hXY, hXcard, hdegree⟩ :=
      choose_low_degree_subset G Y E M (4 * (M - 1)) hYcard hbad
    refine ⟨X, _hXY.trans (Finset.mem_powersetCard.mp hYmem).1,
      by simpa [M] using hXcard, ?_⟩
    intro x
    simpa [M] using hdegree x

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/BipartiteCombLemma.lean -/

namespace Lax54Proofs

open Finset
open scoped BigOperators SimpleGraph
open Lax54.BipartiteCombLemma

universe u

namespace BipartiteComb

variable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbors first acquired by the `i`th tooth of an ordered peeling sequence. -/
def privateNeighbors {k : ℕ} (D : Finset V) (tooth : Fin k → V)
    (i : Fin k) : Finset V :=
  D.filter fun b ↦ G.Adj (tooth i) b ∧
    ∀ j : Fin k, j < i → ¬ G.Adj (tooth j) b

/-- An initial segment of the greedy sequence in the proof of Theorem 2.1. -/
structure PeelingSequence (A D : Finset V) (L k : ℕ) where
  tooth : Fin k ↪ V
  tooth_mem : ∀ i, tooth i ∈ A
  private_large : ∀ i, L ≤ (privateNeighbors G D tooth i).card

/-- Vertices not adjacent to any tooth of a peeling sequence. -/
def PeelingSequence.remainder {A D : Finset V} {L k : ℕ}
    (S : PeelingSequence G A D L k) : Finset V :=
  D.filter fun b ↦ ∀ i : Fin k, ¬ G.Adj (S.tooth i) b

lemma PeelingSequence.tooth_ne_of_remainder_neighbor
    {A D : Finset V} {L k : ℕ} (hL : 0 < L)
    (S : PeelingSequence G A D L k) {a : V}
    (ha : L ≤ ((S.remainder G).filter fun b ↦ G.Adj a b).card) :
    a ∉ Set.range S.tooth := by
  rintro ⟨i, rfl⟩
  have hzero : ((S.remainder G).filter fun b ↦ G.Adj (S.tooth i) b) = ∅ := by
    ext b
    simp only [PeelingSequence.remainder, mem_filter]
    constructor
    · rintro ⟨⟨-, hnone⟩, hadj⟩
      exact (hnone i hadj).elim
    · intro hb
      simpa using hb
  rw [hzero] at ha
  simp at ha
  omega

lemma privateNeighbors_snoc_castSucc
    {D : Finset V} {k : ℕ} (tooth : Fin k → V) (a : V) (i : Fin k) :
    privateNeighbors G D (Fin.snoc tooth a) i.castSucc =
      privateNeighbors G D tooth i := by
  ext b
  simp only [privateNeighbors, mem_filter]
  constructor
  · rintro ⟨hbD, hib, hprev⟩
    refine ⟨hbD, ?_, fun j hj ↦ ?_⟩
    · simpa using hib
    · simpa using hprev j.castSucc (by simpa using hj)
  · rintro ⟨hbD, hib, hprev⟩
    refine ⟨hbD, by simpa using hib, ?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hj).elim
    | cast j' =>
        simpa only [Fin.snoc_castSucc] using hprev j' (by simpa using hj)

lemma privateNeighbors_snoc_last
    {D : Finset V} {k : ℕ} (tooth : Fin k → V) (a : V) :
    privateNeighbors G D (Fin.snoc tooth a) (Fin.last k) =
      (D.filter fun b ↦ ∀ i : Fin k, ¬ G.Adj (tooth i) b).filter
        fun b ↦ G.Adj a b := by
  ext b
  simp only [privateNeighbors, mem_filter, Fin.snoc_last]
  constructor
  · rintro ⟨hbD, haba, hprev⟩
    exact ⟨⟨hbD, fun i ↦ by simpa using hprev i.castSucc (by simp)⟩, haba⟩
  · rintro ⟨⟨hbD, hprev⟩, haba⟩
    refine ⟨hbD, haba, ?_⟩
    intro j hj
    cases j using Fin.lastCases with
    | last => exact (lt_irrefl _ hj).elim
    | cast i => simpa only [Fin.snoc_castSucc] using hprev i

noncomputable def PeelingSequence.snoc
    {A D : Finset V} {L k : ℕ} (hL : 0 < L)
    (S : PeelingSequence G A D L k) {a : V} (haA : a ∈ A)
    (ha : L ≤ ((S.remainder G).filter fun b ↦ G.Adj a b).card) :
    PeelingSequence G A D L (k + 1) := by
  let e : Fin (k + 1) ↪ V :=
    Fin.Embedding.snoc S.tooth (S.tooth_ne_of_remainder_neighbor G hL ha)
  refine ⟨e, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [e] using haA
    · simpa [e] using S.tooth_mem j
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [e, PeelingSequence.remainder,
        privateNeighbors_snoc_last (G := G)] using ha
    · simpa [e, privateNeighbors_snoc_castSucc (G := G)] using S.private_large j

/-- A maximal greedy peeling sequence leaves maximum cross-degree below `L`. -/
lemma exists_maximal_peeling (A D : Finset V) (L : ℕ) (hL : 0 < L) :
    ∃ (k : ℕ) (S : PeelingSequence G A D L k),
      ∀ a ∈ A, ((S.remainder G).filter fun b ↦ G.Adj a b).card < L := by
  let T := Σ k : ℕ, PeelingSequence G A D L k
  have hbound : ∀ z : T, z.1 ≤ A.card := by
    rintro ⟨k, S⟩
    let teeth : Finset V := Finset.univ.map S.tooth
    have hsubset : teeth ⊆ A := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
      exact S.tooth_mem i
    calc
      k = teeth.card := by simp [teeth]
      _ ≤ A.card := Finset.card_le_card hsubset
  have hfinite : ((fun z : T ↦ z.1) '' Set.univ).Finite := by
    apply (Set.finite_Iic A.card).subset
    rintro k ⟨z, -, rfl⟩
    exact hbound z
  have hempty : T :=
    ⟨0, ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  letI : Nonempty T := ⟨hempty⟩
  obtain ⟨z, -, hzmax⟩ :=
    hfinite.exists_maximalFor' (fun z : T ↦ z.1) Set.univ Set.univ_nonempty
  refine ⟨z.1, z.2, ?_⟩
  intro a haA
  by_contra hnot
  have ha : L ≤ ((z.2.remainder G).filter fun b ↦ G.Adj a b).card :=
    Nat.le_of_not_gt hnot
  let z' : T := ⟨z.1 + 1, z.2.snoc G hL haA ha⟩
  have hz'le : z'.1 ≤ z.1 := hzmax (by simp) (by simp [z'])
  simp [z'] at hz'le

/-- Moving to a larger `Fin k` index strictly decreases its distance from the end. -/
lemma reverseMeasure_lt {k : ℕ} {i j : Fin k} (h : i < j) :
    k - j.1 < k - i.1 := by
  apply Nat.sub_lt_sub_left i.isLt
  exact h

/-- Reverse greedy selection of the teeth used in the proof of Theorem 2.1. -/
noncomputable def goodIndex {k : ℕ} (P Q : Fin k → Finset V) : Fin k → Bool :=
  (InvImage.wf (fun i : Fin k ↦ k - i.1) Nat.lt_wfRel.wf).fix fun i rec ↦
    decide (4 * ((P i).filter fun x ↦
      ∃ j : {j : Fin k // i < j},
        rec j.1 (reverseMeasure_lt j.property) = true ∧ x ∈ Q j.1).card ≤
      3 * (P i).card)

lemma goodIndex_eq {k : ℕ} (P Q : Fin k → Finset V) (i : Fin k) :
    goodIndex P Q i =
      decide (4 * ((P i).filter fun x ↦
        ∃ j : {j : Fin k // i < j},
          goodIndex P Q j.1 = true ∧ x ∈ Q j.1).card ≤
        3 * (P i).card) := by
  rw [goodIndex, WellFounded.fix_eq]

/-- The indices retained by the reverse greedy selection. -/
noncomputable def goodIndices {k : ℕ} (P Q : Fin k → Finset V) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ goodIndex P Q i = true

lemma goodIndex_eq_true_iff {k : ℕ} (P Q : Fin k → Finset V) (i : Fin k) :
    goodIndex P Q i = true ↔
      4 * ((P i).filter fun x ↦
        ∃ j : {j : Fin k // i < j}, goodIndex P Q j.1 = true ∧ x ∈ Q j.1).card ≤
      3 * (P i).card := by
  rw [goodIndex_eq]
  simp

lemma mem_goodIndices_iff {k : ℕ} (P Q : Fin k → Finset V) (i : Fin k) :
    i ∈ goodIndices P Q ↔ goodIndex P Q i = true := by
  simp [goodIndices]

lemma laterGood_eq_laterIndices {k : ℕ} (P Q : Fin k → Finset V) (i : Fin k) :
    ((P i).filter fun x ↦
      ∃ j : {j : Fin k // i < j}, goodIndex P Q j.1 = true ∧ x ∈ Q j.1) =
    ((P i).filter fun x ↦
      ∃ j : {j : Fin k // i < j}, j.1 ∈ goodIndices P Q ∧ x ∈ Q j.1) := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hxP, j, hj, hxj⟩
    exact ⟨hxP, j, (mem_goodIndices_iff P Q j.1).mpr hj, hxj⟩
  · rintro ⟨hxP, j, hj, hxj⟩
    exact ⟨hxP, j, (mem_goodIndices_iff P Q j.1).mp hj, hxj⟩

/-- All neighbors in the current residual set. -/
def neighborsIn {k : ℕ} (D : Finset V) (tooth : Fin k → V)
    (i : Fin k) : Finset V :=
  D.filter fun b ↦ G.Adj (tooth i) b

/-- Neighbors already acquired by an earlier tooth. -/
def otherNeighbors {k : ℕ} (D : Finset V) (tooth : Fin k → V)
    (i : Fin k) : Finset V :=
  neighborsIn G D tooth i \ privateNeighbors G D tooth i

lemma privateNeighbors_subset_neighborsIn {k : ℕ} (D : Finset V)
    (tooth : Fin k → V) (i : Fin k) :
    privateNeighbors G D tooth i ⊆ neighborsIn G D tooth i := by
  intro x hx
  exact Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩

lemma privateNeighbors_pairwise_disjoint {k : ℕ} (D : Finset V)
    (tooth : Fin k → V) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (privateNeighbors G D tooth) := by
  intro i _ j _ hij
  change Disjoint (privateNeighbors G D tooth i) (privateNeighbors G D tooth j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · exact ((Finset.mem_filter.mp hxj).2.2 i hij')
      (Finset.mem_filter.mp hxi).2.1
  · exact ((Finset.mem_filter.mp hxi).2.2 j hji')
      (Finset.mem_filter.mp hxj).2.1

lemma private_mem_other_implies_lt {k : ℕ} (D : Finset V)
    (tooth : Fin k → V) {i j : Fin k} {x : V}
    (hxi : x ∈ privateNeighbors G D tooth i)
    (hxj : x ∈ otherNeighbors G D tooth j) : i < j := by
  have hxjN : x ∈ neighborsIn G D tooth j := (Finset.mem_sdiff.mp hxj).1
  have hadj : G.Adj (tooth j) x := (Finset.mem_filter.mp hxjN).2
  by_contra hnlt
  have hji : j ≤ i := le_of_not_gt hnlt
  rcases hji.eq_or_lt with rfl | hji'
  · exact (Finset.mem_sdiff.mp hxj).2 hxi
  · exact ((Finset.mem_filter.mp hxi).2.2 j hji') hadj

/-- The union of the `Q_i` belonging to selected good teeth. -/
def contamination {k : ℕ} (D : Finset V) (tooth : Fin k → V)
    (I : Finset (Fin k)) : Finset V :=
  I.biUnion (otherNeighbors G D tooth)

/-- The vertices retained for one selected tooth. -/
def retainedBlock {k : ℕ} (D : Finset V) (tooth : Fin k → V)
    (I : Finset (Fin k)) (i : Fin k) : Finset V :=
  privateNeighbors G D tooth i \ contamination G D tooth I

lemma private_inter_contamination_eq_later {k : ℕ} (D : Finset V)
    (tooth : Fin k → V) (I : Finset (Fin k)) (i : Fin k) :
    privateNeighbors G D tooth i ∩ contamination G D tooth I =
      (privateNeighbors G D tooth i).filter fun x ↦
        ∃ j : {j : Fin k // i < j}, j.1 ∈ I ∧
          x ∈ otherNeighbors G D tooth j.1 := by
  ext x
  simp only [Finset.mem_inter, contamination, Finset.mem_biUnion,
    Finset.mem_filter]
  constructor
  · rintro ⟨hxi, ⟨j, hjI, hxj⟩⟩
    exact ⟨hxi, ⟨⟨j, private_mem_other_implies_lt G D tooth hxi hxj⟩,
      hjI, hxj⟩⟩
  · rintro ⟨hxi, ⟨j, hjI, hxj⟩⟩
    exact ⟨hxi, ⟨j.1, hjI, hxj⟩⟩

lemma retainedBlock_add_later_card {k : ℕ} (D : Finset V)
    (tooth : Fin k → V) (I : Finset (Fin k)) (i : Fin k) :
    (retainedBlock G D tooth I i).card +
        ((privateNeighbors G D tooth i).filter fun x ↦
          ∃ j : {j : Fin k // i < j}, j.1 ∈ I ∧
            x ∈ otherNeighbors G D tooth j.1).card =
      (privateNeighbors G D tooth i).card := by
  let P := privateNeighbors G D tooth i
  let R := contamination G D tooth I
  have hpart := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : P ∩ R ⊆ P)
  have hdiff : P \ (P ∩ R) = P \ R := by
    ext x
    simp
  rw [hdiff, private_inter_contamination_eq_later (G := G)] at hpart
  exact hpart

lemma retainedBlock_large_of_good {k : ℕ} {A D : Finset V}
    {L : ℕ} (S : PeelingSequence G A D L k)
    (i : Fin k) (hi : i ∈ goodIndices
      (privateNeighbors G D S.tooth) (otherNeighbors G D S.tooth)) :
    L ≤ 4 * (retainedBlock G D S.tooth
      (goodIndices (privateNeighbors G D S.tooth) (otherNeighbors G D S.tooth)) i).card := by
  let P : Fin k → Finset V := privateNeighbors G D S.tooth
  let Q : Fin k → Finset V := otherNeighbors G D S.tooth
  let I : Finset (Fin k) := goodIndices P Q
  have hgood : goodIndex P Q i = true :=
    (mem_goodIndices_iff P Q i).mp (by simpa [I, P, Q] using hi)
  have hineq := (goodIndex_eq_true_iff P Q i).mp hgood
  have hlater := laterGood_eq_laterIndices P Q i
  rw [hlater] at hineq
  change 4 * ((P i).filter fun x ↦
      ∃ j : {j : Fin k // i < j}, j.1 ∈ I ∧ x ∈ Q j.1).card ≤
    3 * (P i).card at hineq
  have hpart :
      (retainedBlock G D S.tooth I i).card +
          ((P i).filter fun x ↦
            ∃ j : {j : Fin k // i < j}, j.1 ∈ I ∧ x ∈ Q j.1).card =
        (P i).card := by
    simpa [P, Q] using retainedBlock_add_later_card (G := G) D S.tooth I i
  have hprivate : L ≤ (P i).card := S.private_large i
  change L ≤ 4 * (retainedBlock G D S.tooth I i).card
  omega

/-- At least one eleventh of a maximal peeling sequence survives the reverse pruning. -/
lemma peeling_card_le_nine_good {k : ℕ} {A D : Finset V} {L Delta : ℕ}
    (hL : 0 < L) (hDeltaL : Delta ≤ 8 * L)
    (S : PeelingSequence G A D L k)
    (hdegree : ∀ i : Fin k, (neighborsIn G D S.tooth i).card ≤ Delta) :
    k ≤ 11 * (goodIndices
      (privateNeighbors G D S.tooth) (otherNeighbors G D S.tooth)).card := by
  let P : Fin k → Finset V := privateNeighbors G D S.tooth
  let Q : Fin k → Finset V := otherNeighbors G D S.tooth
  let I : Finset (Fin k) := goodIndices P Q
  let Bad : Finset (Fin k) := Finset.univ \ I
  let R : Finset V := I.biUnion Q
  let T : Fin k → Finset V := fun i ↦
    (P i).filter fun x ↦
      ∃ j : {j : Fin k // i < j}, j.1 ∈ I ∧ x ∈ Q j.1
  have hQ (i : Fin k) : (Q i).card ≤ 7 * L := by
    have hsubset : P i ⊆ neighborsIn G D S.tooth i :=
      privateNeighbors_subset_neighborsIn G D S.tooth i
    have hpart := Finset.card_sdiff_add_card_eq_card hsubset
    have hprivate : L ≤ (P i).card := S.private_large i
    have hdeg := hdegree i
    change (Q i).card + (P i).card = (neighborsIn G D S.tooth i).card at hpart
    omega
  have hR : R.card ≤ I.card * (7 * L) := by
    calc
      R.card ≤ ∑ i ∈ I, (Q i).card := by
        simpa [R] using Finset.card_biUnion_le (s := I) (t := Q)
      _ ≤ ∑ _i ∈ I, 7 * L :=
        Finset.sum_le_sum fun i _ ↦ hQ i
      _ = I.card * (7 * L) := by simp
  have hbad (i : Fin k) (hi : i ∈ Bad) : 3 * L ≤ 4 * (T i).card := by
    have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hnotgood : goodIndex P Q i ≠ true := by
      intro h
      exact hiI ((mem_goodIndices_iff P Q i).mpr h)
    have hnotineq : ¬ 4 * ((P i).filter fun x ↦
        ∃ j : {j : Fin k // i < j},
          goodIndex P Q j.1 = true ∧ x ∈ Q j.1).card ≤ 3 * (P i).card := by
      intro h
      exact hnotgood ((goodIndex_eq_true_iff P Q i).mpr h)
    have hlater := laterGood_eq_laterIndices P Q i
    rw [hlater] at hnotineq
    have hprivate : L ≤ (P i).card := S.private_large i
    change ¬4 * (T i).card ≤ 3 * (P i).card at hnotineq
    omega
  have hTdisj : Set.PairwiseDisjoint (↑Bad : Set (Fin k)) T := by
    intro i _ j _ hij
    change Disjoint (T i) (T j)
    exact (privateNeighbors_pairwise_disjoint G D S.tooth
      (Set.mem_univ i) (Set.mem_univ j) hij).mono
        (by intro x hx; exact (Finset.mem_filter.mp hx).1)
        (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hTsubset : Bad.biUnion T ⊆ R := by
    intro x hx
    obtain ⟨i, hiBad, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨-, j, hjI, hxj⟩ := Finset.mem_filter.mp hxi
    exact Finset.mem_biUnion.mpr ⟨j.1, hjI, hxj⟩
  have hsumT : ∑ i ∈ Bad, (T i).card ≤ R.card := by
    calc
      ∑ i ∈ Bad, (T i).card = (Bad.biUnion T).card := by
        symm
        exact Finset.card_biUnion hTdisj
      _ ≤ R.card := Finset.card_le_card hTsubset
  have hsumBad : Bad.card * (3 * L) ≤ 4 * R.card := by
    calc
      Bad.card * (3 * L) = ∑ _i ∈ Bad, 3 * L := by simp
      _ ≤ ∑ i ∈ Bad, 4 * (T i).card :=
        Finset.sum_le_sum fun i hi ↦ hbad i hi
      _ = 4 * ∑ i ∈ Bad, (T i).card := by
        rw [Finset.mul_sum]
      _ ≤ 4 * R.card := Nat.mul_le_mul_left 4 hsumT
  have hbadI : Bad.card ≤ 10 * I.card := by
    have hcombined : Bad.card * (3 * L) ≤ 4 * (I.card * (7 * L)) :=
      hsumBad.trans (Nat.mul_le_mul_left 4 hR)
    have hcancel : L * (3 * Bad.card) ≤ L * (28 * I.card) := by
      calc
        L * (3 * Bad.card) = Bad.card * (3 * L) := by ring
        _ ≤ 4 * (I.card * (7 * L)) := hcombined
        _ = L * (28 * I.card) := by ring
    have := Nat.le_of_mul_le_mul_left hcancel hL
    omega
  have hpartition : Bad.card + I.card = k := by
    simpa [Bad] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I))
  change k ≤ 11 * I.card
  omega

/-- Reindex the good teeth and their retained private neighborhoods as a comb. -/
noncomputable def combOfPeeling {k : ℕ} {A D B : Finset V} {L : ℕ}
    (hDB : D ⊆ B) (S : PeelingSequence G A D L k) :
    CombBetween G A B
      (goodIndices (privateNeighbors G D S.tooth)
        (otherNeighbors G D S.tooth)).card := by
  let P : Fin k → Finset V := privateNeighbors G D S.tooth
  let Q : Fin k → Finset V := otherNeighbors G D S.tooth
  let I : Finset (Fin k) := goodIndices P Q
  let e : Fin I.card → Fin k := fun i ↦ (I.orderIsoOfFin rfl i).1
  have he_mem (i : Fin I.card) : e i ∈ I := (I.orderIsoOfFin rfl i).2
  have he_inj : Function.Injective e := by
    intro i j hij
    apply (I.orderIsoOfFin rfl).injective
    exact Subtype.ext hij
  refine
    { tooth := fun i ↦ S.tooth (e i)
      block := fun i ↦ retainedBlock G D S.tooth I (e i)
      tooth_mem := fun i ↦ S.tooth_mem (e i)
      tooth_injective := S.tooth.injective.comp he_inj
      block_subset := ?_
      blocks_disjoint := ?_
      tooth_adj_block := ?_
      tooth_nonadj_other := ?_ }
  · intro i x hx
    apply hDB
    exact (Finset.mem_filter.mp
      ((Finset.mem_sdiff.mp hx).1)).1
  · intro i j hij
    have he_ne : e i ≠ e j := he_inj.ne hij
    exact (privateNeighbors_pairwise_disjoint G D S.tooth
      (Set.mem_univ _) (Set.mem_univ _) he_ne).mono
        (fun _ hx ↦ (Finset.mem_sdiff.mp hx).1)
        (fun _ hx ↦ (Finset.mem_sdiff.mp hx).1)
  · intro i x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2.1
  · intro i j hij x hx
    have he_ne : e i ≠ e j := he_inj.ne hij
    have hxP : x ∈ P (e j) := Finset.mem_sdiff.mp hx |>.1
    have hxnotR : x ∉ contamination G D S.tooth I :=
      Finset.mem_sdiff.mp hx |>.2
    rcases lt_or_gt_of_ne he_ne with hlt | hgt
    · exact (Finset.mem_filter.mp hxP).2.2 (e i) hlt
    · intro hadj
      have hxN : x ∈ neighborsIn G D S.tooth (e i) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxP).1, hadj⟩
      have hxnotP : x ∉ P (e i) := by
        intro hxPi
        exact (Finset.disjoint_left.mp
          (privateNeighbors_pairwise_disjoint G D S.tooth
            (Set.mem_univ _) (Set.mem_univ _) he_ne)) hxPi hxP
      have hxQ : x ∈ Q (e i) := Finset.mem_sdiff.mpr ⟨hxN, hxnotP⟩
      exact hxnotR (Finset.mem_biUnion.mpr ⟨e i, he_mem i, hxQ⟩)

/-- Enlarging the allowed right vertex class preserves a comb. -/
def CombBetween.mono_right {A B B' : Finset V} {t : ℕ}
    (C : CombBetween G A B t) (hBB' : B ⊆ B') : CombBetween G A B' t where
  tooth := C.tooth
  block := C.block
  tooth_mem := C.tooth_mem
  tooth_injective := C.tooth_injective
  block_subset i := (C.block_subset i).trans hBB'
  blocks_disjoint := C.blocks_disjoint
  tooth_adj_block := C.tooth_adj_block
  tooth_nonadj_other := C.tooth_nonadj_other

lemma combOfPeeling_block_large {k : ℕ} {A D B : Finset V} {L : ℕ}
    (hDB : D ⊆ B) (S : PeelingSequence G A D L k)
    (i : Fin (goodIndices (privateNeighbors G D S.tooth)
      (otherNeighbors G D S.tooth)).card) :
    L ≤ 4 * ((combOfPeeling G hDB S).block i).card := by
  let P : Fin k → Finset V := privateNeighbors G D S.tooth
  let Q : Fin k → Finset V := otherNeighbors G D S.tooth
  let I : Finset (Fin k) := goodIndices P Q
  let e : Fin I.card → Fin k := fun i ↦ (I.orderIsoOfFin rfl i).1
  have hei : e i ∈ I := (I.orderIsoOfFin rfl i).2
  simpa [combOfPeeling, P, Q, I, e] using
    retainedBlock_large_of_good (G := G) S (e i) (by simpa [P, Q, I] using hei)

/-- Vertices removed by one peeling level. -/
def PeelingSequence.covered {A D : Finset V} {L k : ℕ}
    (S : PeelingSequence G A D L k) : Finset V :=
  Finset.univ.biUnion (neighborsIn G D S.tooth)

lemma PeelingSequence.covered_card_le {A D : Finset V} {L k Delta : ℕ}
    (S : PeelingSequence G A D L k)
    (hdegree : ∀ i : Fin k, (neighborsIn G D S.tooth i).card ≤ Delta) :
    (S.covered G).card ≤ k * Delta := by
  calc
    (S.covered G).card ≤ ∑ i : Fin k, (neighborsIn G D S.tooth i).card := by
      simpa [PeelingSequence.covered] using
        Finset.card_biUnion_le
          (s := (Finset.univ : Finset (Fin k)))
          (t := neighborsIn G D S.tooth)
    _ ≤ ∑ _i : Fin k, Delta :=
      Finset.sum_le_sum fun i _ ↦ hdegree i
    _ = k * Delta := by simp

lemma PeelingSequence.covered_union_remainder {A D : Finset V} {L k : ℕ}
    (S : PeelingSequence G A D L k) :
    S.covered G ∪ S.remainder G = D := by
  ext x
  simp only [PeelingSequence.covered, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, neighborsIn, Finset.mem_filter,
    PeelingSequence.remainder]
  constructor
  · rintro (⟨i, hxD, -⟩ | ⟨hxD, -⟩) <;> exact hxD
  · intro hxD
    by_cases h : ∃ i : Fin k, G.Adj (S.tooth i) x
    · exact Or.inl ⟨h.choose, hxD, h.choose_spec⟩
    · exact Or.inr ⟨hxD, fun i hi ↦ h ⟨i, hi⟩⟩

lemma PeelingSequence.covered_disjoint_remainder {A D : Finset V} {L k : ℕ}
    (S : PeelingSequence G A D L k) :
    Disjoint (S.covered G) (S.remainder G) := by
  rw [Finset.disjoint_left]
  intro x hxC hxR
  obtain ⟨i, -, hix⟩ := Finset.mem_biUnion.mp hxC
  exact (Finset.mem_filter.mp hxR).2 i (Finset.mem_filter.mp hix).2

lemma PeelingSequence.card_eq_covered_add_remainder {A D : Finset V} {L k : ℕ}
    (S : PeelingSequence G A D L k) :
    D.card = (S.covered G).card + (S.remainder G).card := by
  have hunion := S.covered_union_remainder G
  have hcard := Finset.card_union_of_disjoint (S.covered_disjoint_remainder G)
  calc
    D.card = (S.covered G ∪ S.remainder G).card := congrArg Finset.card hunion.symm
    _ = (S.covered G).card + (S.remainder G).card := hcard

/-- The four-adic peeling proof of the square-form bipartite comb lemma. -/
theorem bipartite_comb_lemma_aux
    (A B : Finset V) (Gamma Delta : ℕ)
    (hAB : Disjoint A B) (hGamma : 0 < Gamma)
    (hcoverage : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b)
    (hdegree : ∀ a ∈ A, (B.filter fun b ↦ G.Adj a b).card ≤ Delta) :
    (∃ (t : ℕ) (Cmb : CombBetween G A B t),
        0 < t ∧ ∀ i : Fin t, Gamma ≤ t ^ 2 * (Cmb.block i).card) ∨
      SmallSideBound 128 Gamma Delta B.card := by
  induction Delta using Nat.strong_induction_on generalizing B with
  | h Delta ih =>
      by_cases hDelta : Delta = 0
      · subst Delta
        have hB : B = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          rintro ⟨b, hb⟩
          obtain ⟨a, haA, hab⟩ := hcoverage b hb
          have hbN : b ∈ B.filter fun x ↦ G.Adj a x :=
            Finset.mem_filter.mpr ⟨hb, hab⟩
          have hpos : 0 < (B.filter fun x ↦ G.Adj a x).card :=
            Finset.card_pos.mpr ⟨b, hbN⟩
          have hzero := hdegree a haA
          omega
        right
        subst B
        simp [SmallSideBound]
      · have hDeltaPos : 0 < Delta := Nat.pos_of_ne_zero hDelta
        let L : ℕ := (Delta + 7) / 8
        have hL : 0 < L := by
          dsimp [L]
          omega
        have hDeltaL : Delta ≤ 8 * L := by
          dsimp [L]
          omega
        have hnext : L - 1 < Delta := by
          dsimp [L]
          omega
        have hnextScale : 8 * (L - 1) ≤ Delta := by
          dsimp [L]
          omega
        obtain ⟨k, S, hremdegree⟩ := exists_maximal_peeling G A B L hL
        have hseqdegree : ∀ i : Fin k,
            (neighborsIn G B S.tooth i).card ≤ Delta := by
          intro i
          simpa [neighborsIn] using hdegree (S.tooth i) (S.tooth_mem i)
        let t : ℕ := (goodIndices (privateNeighbors G B S.tooth)
          (otherNeighbors G B S.tooth)).card
        let C : CombBetween G A B t := combOfPeeling G (Finset.Subset.rfl) S
        have hblock (i : Fin t) : L ≤ 4 * (C.block i).card := by
          simpa [C, t] using
            combOfPeeling_block_large (G := G) (Finset.Subset.rfl) S i
        by_cases hsuccess : 0 < t ∧
            ∀ i : Fin t, Gamma ≤ t ^ 2 * (C.block i).card
        · exact Or.inl ⟨t, C, hsuccess⟩
        have htL : t ^ 2 * L < 4 * Gamma := by
          by_cases htzero : t = 0
          · simp [htzero, hGamma]
          · have htpos : 0 < t := Nat.pos_of_ne_zero htzero
            have hnall : ¬∀ i : Fin t,
                Gamma ≤ t ^ 2 * (C.block i).card := by
              intro hall
              exact hsuccess ⟨htpos, hall⟩
            obtain ⟨i, hi⟩ := not_forall.mp hnall
            have hi' : t ^ 2 * (C.block i).card < Gamma :=
              Nat.lt_of_not_ge hi
            calc
              t ^ 2 * L ≤ t ^ 2 * (4 * (C.block i).card) :=
                Nat.mul_le_mul_left _ (hblock i)
              _ = 4 * (t ^ 2 * (C.block i).card) := by ring
              _ < 4 * Gamma :=
                (Nat.mul_lt_mul_left (by norm_num : 0 < 4)).2 hi'
        have hkt : k ≤ 11 * t := by
          simpa [t] using peeling_card_le_nine_good (G := G)
            hL hDeltaL S hseqdegree
        let Covered : Finset V := S.covered G
        let R : Finset V := S.remainder G
        have hcoveredCard : Covered.card ≤ k * Delta := by
          simpa [Covered] using S.covered_card_le G hseqdegree
        have hkSqL : k ^ 2 * L < 484 * Gamma := by
          calc
            k ^ 2 * L ≤ (11 * t) ^ 2 * L :=
              Nat.mul_le_mul_right L (Nat.pow_le_pow_left hkt 2)
            _ = 121 * (t ^ 2 * L) := by ring
            _ < 121 * (4 * Gamma) :=
              (Nat.mul_lt_mul_left (by norm_num : 0 < 121)).2 htL
            _ = 484 * Gamma := by ring
        have hkSqDelta : k ^ 2 * Delta ≤ 3872 * Gamma := by
          calc
            k ^ 2 * Delta ≤ k ^ 2 * (8 * L) :=
              Nat.mul_le_mul_left _ hDeltaL
            _ = 8 * (k ^ 2 * L) := by ring
            _ ≤ 8 * (484 * Gamma) :=
              Nat.mul_le_mul_left 8 (Nat.le_of_lt hkSqL)
            _ = 3872 * Gamma := by ring
        have hcoveredSq : Covered.card ^ 2 ≤ 3872 * Gamma * Delta := by
          calc
            Covered.card ^ 2 ≤ (k * Delta) ^ 2 :=
              Nat.pow_le_pow_left hcoveredCard 2
            _ = (k ^ 2 * Delta) * Delta := by ring
            _ ≤ (3872 * Gamma) * Delta :=
              Nat.mul_le_mul_right Delta hkSqDelta
        have hRsub : R ⊆ B := by
          intro x hx
          exact (Finset.mem_filter.mp hx).1
        have hAR : Disjoint A R := hAB.mono_right hRsub
        have hRcoverage : ∀ b ∈ R, ∃ a ∈ A, G.Adj a b := by
          intro b hb
          exact hcoverage b (hRsub hb)
        have hRdegree : ∀ a ∈ A,
            (R.filter fun b ↦ G.Adj a b).card ≤ L - 1 := by
          intro a haA
          have := hremdegree a haA
          simpa [R] using (show
            ((S.remainder G).filter fun b ↦ G.Adj a b).card ≤ L - 1 by omega)
        rcases ih (L - 1) hnext R hAR hRcoverage hRdegree with
          hcombR | hsmallR
        · left
          obtain ⟨t', C', ht', hblocks'⟩ := hcombR
          exact ⟨t', Lax54Proofs.BipartiteComb.CombBetween.mono_right G C' hRsub,
            ht', hblocks'⟩
        · right
          have hremSq : R.card ^ 2 ≤ 128 ^ 2 * Gamma * (L - 1) := hsmallR
          have hcoveredTwice :
              2 * Covered.card ^ 2 ≤ 7744 * Gamma * Delta := by
            calc
              2 * Covered.card ^ 2 ≤ 2 * (3872 * Gamma * Delta) :=
                Nat.mul_le_mul_left 2 hcoveredSq
              _ = 7744 * Gamma * Delta := by ring
          have hremTwice : 2 * R.card ^ 2 ≤ 4096 * Gamma * Delta := by
            calc
              2 * R.card ^ 2 ≤ 2 * (128 ^ 2 * Gamma * (L - 1)) :=
                Nat.mul_le_mul_left 2 hremSq
              _ = 4096 * Gamma * (8 * (L - 1)) := by norm_num; ring
              _ ≤ 4096 * Gamma * Delta :=
                Nat.mul_le_mul_left (4096 * Gamma) hnextScale
          have haddSquare : (Covered.card + R.card) ^ 2 ≤
              2 * Covered.card ^ 2 + 2 * R.card ^ 2 := by
            calc
              (Covered.card + R.card) ^ 2 =
                  Covered.card ^ 2 + R.card ^ 2 +
                    2 * Covered.card * R.card := by ring
              _ ≤ Covered.card ^ 2 + R.card ^ 2 +
                    (Covered.card ^ 2 + R.card ^ 2) :=
                Nat.add_le_add_left (two_mul_le_add_sq Covered.card R.card) _
              _ = 2 * Covered.card ^ 2 + 2 * R.card ^ 2 := by ring
          have hBcard : B.card = Covered.card + R.card := by
            simpa [Covered, R] using S.card_eq_covered_add_remainder G
          unfold SmallSideBound
          rw [hBcard]
          calc
            (Covered.card + R.card) ^ 2 ≤
                2 * Covered.card ^ 2 + 2 * R.card ^ 2 := haddSquare
            _ ≤ 7744 * Gamma * Delta + 4096 * Gamma * Delta :=
              Nat.add_le_add hcoveredTwice hremTwice
            _ = 11840 * Gamma * Delta := by ring
            _ ≤ 128 ^ 2 * Gamma * Delta := by
              norm_num
              exact Nat.mul_le_mul_right Delta (Nat.mul_le_mul_right Gamma (by omega))

end BipartiteComb

/--
Proof of the $d=1/2$ case of Theorem 2.1. At each four-adic degree scale, a
maximal peeling sequence is pruned in reverse order to form a comb. If no
block has the required size, strong induction on the degree bound, together
with $(a+b)^2\leq 2a^2+2b^2$, yields the sparse alternative.
-/
theorem bipartite_comb_lemma :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) (Gamma Delta : ℕ),
      Disjoint A B → 0 < Gamma →
      (∀ b ∈ B, ∃ a ∈ A, G.Adj a b) →
      (∀ a ∈ A, (B.filter fun b ↦ G.Adj a b).card ≤ Delta) →
      (∃ (t : ℕ) (Cmb : CombBetween G A B t),
          0 < t ∧ ∀ i : Fin t, Gamma ≤ t ^ 2 * (Cmb.block i).card) ∨
        SmallSideBound 128 Gamma Delta B.card := by
  intro V _ _ G _ A B Gamma Delta hAB hGamma hcoverage hdegree
  exact BipartiteComb.bipartite_comb_lemma_aux G A B Gamma Delta
    hAB hGamma hcoverage hdegree

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/RodlTheorem.lean -/

/-!
# Rödl's theorem

This file proves the sparse-or-dense induced-subgraph theorem quoted as
Theorem 4.1 in the paper. Apply Szemerédi's regularity lemma, use Turán's
theorem to select classes whose pairs are all regular, and apply finite Ramsey
theory to the three-coloring determined by low, high, and intermediate pair
density. The low- and high-density cases give a sparse induced subgraph in the
graph or its complement; the intermediate case gives an induced copy of the
forbidden graph by a greedy embedding argument.
-/

open Finset Fintype
open scoped SimpleGraph

namespace Lax54Proofs.RodlTheorem

open Lax54.GraphDefinitions

universe u v

section FiniteRamsey

/-- An explicit bound for the finite focusing argument. -/
def focusBound (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + q * focusBound q n

@[simp] lemma focusBound_zero (q : ℕ) : focusBound q 0 = 0 := rfl

@[simp] lemma focusBound_succ (q n : ℕ) :
    focusBound q (n + 1) = 1 + q * focusBound q n := rfl

lemma focusBound_pos {q n : ℕ} (hn : 0 < n) : 0 < focusBound q n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [focusBound]

lemma le_focusBound {q n : ℕ} (hq : 0 < q) : n ≤ focusBound q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [focusBound_succ]
      calc
        n + 1 ≤ focusBound q n + 1 := Nat.add_le_add_right ih 1
        _ ≤ q * focusBound q n + 1 :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hq) 1
        _ = 1 + q * focusBound q n := by omega

/--
The finite focusing construction. It produces an ordered tuple such that
all edges from an earlier vertex to later vertices have one colour depending
only on the earlier vertex.
-/
lemma exists_focused_tuple
    {A : Type*} [DecidableEq A] {q n : ℕ} (hq : 0 < q)
    (c : A → A → Fin q) (S : Finset A)
    (hS : focusBound q n ≤ S.card) :
    ∃ f : Fin n → A, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧
      ∃ d : Fin n → Fin q, ∀ i j : Fin n, i < j → c (f i) (f j) = d i := by
  induction n generalizing S with
  | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
      have hSne : S.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hzero
        rw [hzero, Finset.card_empty] at hS
        simpa [focusBound] using hS
      let a := hSne.choose
      let T := S.erase a
      have haS : a ∈ S := hSne.choose_spec
      have hTcard : q * focusBound q n ≤ T.card := by
        rw [card_erase_of_mem haS]
        change 1 + q * focusBound q n ≤ S.card at hS
        omega
      letI : Nonempty (Fin q) := Fintype.card_pos_iff.mp (by simpa using hq)
      have hmaps : ∀ x ∈ T, c a x ∈ (Finset.univ : Finset (Fin q)) := by simp
      obtain ⟨colour, -, hcolour⟩ :=
        Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
          (Finset.univ_nonempty) (by simpa using hTcard)
      let U := {x ∈ T | c a x = colour}
      have hU : focusBound q n ≤ U.card := by simpa [U] using hcolour
      obtain ⟨g, hg_inj, hgU, e, he⟩ := ih U hU
      let f : Fin (n + 1) → A := Fin.cons a g
      let d : Fin (n + 1) → Fin q := Fin.cons colour e
      refine ⟨f, ?_, ?_, d, ?_⟩
      · rw [Fin.cons_injective_iff]
        refine ⟨?_, hg_inj⟩
        rintro ⟨i, hi⟩
        have hgiU := hgU i
        have hgiT : g i ∈ T := (mem_filter.1 hgiU).1
        exact (mem_erase.1 hgiT).1 hi
      · intro i
        refine Fin.cases haS (fun j => ?_) i
        exact (mem_erase.1 (mem_filter.1 (hgU j)).1).2
      · intro i j hij
        by_cases hi0 : i = 0
        · subst i
          have hj0 : j ≠ 0 := ne_of_gt hij
          obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          simpa [f, d] using (mem_filter.1 (hgU j')).2
        · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          have hj0 : j ≠ 0 := by
            intro hj
            subst j
            exact (Fin.not_lt_zero _ hij)
          obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          simpa [f, d] using he i' j' hij'

/-- A multicolor Ramsey bound obtained from `focusBound`. -/
def ramseyBound (q r : ℕ) : ℕ := focusBound q (q * (r - 1) + 1)

/-- Finite Ramsey extraction for a symmetric colouring of unordered pairs. -/
lemma exists_monochromatic_tuple
    {A : Type*} [DecidableEq A] {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (c : A → A → Fin q) (S : Finset A)
    (hsymm : ∀ a b, c a b = c b a)
    (hS : ramseyBound q r ≤ S.card) :
    ∃ f : Fin r → A, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∃ colour : Fin q, ∀ i j : Fin r, i ≠ j → c (f i) (f j) = colour := by
  let m := q * (r - 1) + 1
  obtain ⟨f, hf_inj, hfS, d, hd⟩ :=
    exists_focused_tuple hq c S (n := m) (by simpa [ramseyBound, m] using hS)
  have hpigeon : q * (r - 1) < Fintype.card (Fin m) := by simp [m]
  obtain ⟨colour, hcolour⟩ :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card (f := d) (n := r - 1) (by simpa using hpigeon)
  let I : Finset (Fin m) := Finset.univ.filter fun i => d i = colour
  have hIcard : r ≤ I.card := by
    have : r - 1 < I.card := by simpa [I] using hcolour
    omega
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hIcard
  let e : Fin r → Fin m := fun i => J.orderIsoOfFin hJcard i
  have he_inj : Function.Injective e := by
    intro i j hij
    apply (J.orderIsoOfFin hJcard).injective
    exact Subtype.ext hij
  -- Record explicitly the membership supplied by `orderIsoOfFin`.
  have heJ' (i : Fin r) : (e i : Fin m) ∈ J := (J.orderIsoOfFin hJcard i).property
  refine ⟨fun i => f (e i), hf_inj.comp he_inj, fun i => hfS (e i), colour, ?_⟩
  intro i j hij
  have hdi : d (e i) = colour := (mem_filter.1 (hJI (heJ' i))).2
  have hdj : d (e j) = colour := (mem_filter.1 (hJI (heJ' j))).2
  rcases lt_or_gt_of_ne (he_inj.ne hij) with hij' | hji'
  · exact (hd (e i) (e j) hij').trans hdi
  · have hback := hd (e j) (e i) hji'
    change c (f (e i)) (f (e j)) = colour
    rw [hsymm]
    exact hback.trans hdj

end FiniteRamsey

section UniformPairExtraction

variable {A : Type*} [Fintype A] [DecidableEq A]
  (G : SimpleGraph A) [DecidableRel G.Adj]

/-- The graph whose vertices are classes of `P` and whose edges are its non-uniform pairs. -/
def nonUniformGraph (P : Finpartition (Finset.univ : Finset A)) (η : ℝ) :
    SimpleGraph {U // U ∈ P.parts} where
  Adj U V := U ≠ V ∧ ¬ G.IsUniform η U.1 V.1
  symm := ⟨by
    rintro U V ⟨hUV, hirr⟩
    refine ⟨hUV.symm, ?_⟩
    intro hreg
    exact hirr hreg.symm⟩
  loopless := ⟨fun U h => h.1 rfl⟩

noncomputable instance nonUniformGraph.instDecidableRel
    (P : Finpartition (Finset.univ : Finset A)) (η : ℝ) :
    DecidableRel (nonUniformGraph G P η).Adj := Classical.decRel _

/-- Ordered nonuniform pairs are precisely the ordered adjacent pairs of `nonUniformGraph`. -/
lemma two_mul_card_nonUniformGraph_edges
    (P : Finpartition (Finset.univ : Finset A)) (η : ℝ) :
    2 * (nonUniformGraph G P η).edgeFinset.card = (P.nonUniforms G η).card := by
  classical
  let B := nonUniformGraph G P η
  let Q : Finset ({U // U ∈ P.parts} × {U // U ∈ P.parts}) :=
    Finset.univ.filter fun p => B.Adj p.1 p.2
  rw [B.two_mul_card_edgeFinset]
  let e :
      (↑Q) ≃
      {p : Finset A × Finset A // p ∈ P.nonUniforms G η} :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), by
          have hp := (Finset.mem_filter.1 p.2).2
          simpa [B, nonUniformGraph] using
            (show p.1.1.1 ≠ p.1.2.1 ∧ ¬G.IsUniform η p.1.1.1 p.1.2.1 from
              ⟨fun h => hp.1 (Subtype.ext h), hp.2⟩) ⟩
      invFun := fun p =>
        ⟨(⟨p.1.1, (Finpartition.mk_mem_nonUniforms P G).mp p.2 |>.1⟩,
          ⟨p.1.2, (Finpartition.mk_mem_nonUniforms P G).mp p.2 |>.2.1⟩), by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hp := (Finpartition.mk_mem_nonUniforms P G).mp p.2
            exact ⟨fun h => hp.2.2.1 (congrArg Subtype.val h), hp.2.2.2⟩ ⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro p; apply Subtype.ext; rfl }
  calc
    #((Finset.univ : Finset ({U // U ∈ P.parts} × {U // U ∈ P.parts})).filter
        fun p => B.Adj p.1 p.2) = Q.card := by rfl
    _ = Fintype.card (↑Q) := (Fintype.card_coe Q).symm
    _ = Fintype.card (↑(P.nonUniforms G η)) := Fintype.card_congr e
    _ = #(P.nonUniforms G η) := Fintype.card_coe _

lemma card_edges_add_compl
    {B : Type*} [Fintype B] [DecidableEq B] (J : SimpleGraph B)
    [DecidableRel J.Adj] :
    J.edgeFinset.card + Jᶜ.edgeFinset.card = (Fintype.card B).choose 2 := by
  classical
  have hc : Jᶜ.edgeFinset = (⊤ : SimpleGraph B).edgeFinset \ J.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp [SimpleGraph.compl_adj]
  have hsub : J.edgeFinset ⊆ (⊤ : SimpleGraph B).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  rw [hc, Finset.card_sdiff_of_subset hsub,
    Nat.add_sub_of_le (Finset.card_le_card hsub),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- A partition with few non-uniform pairs contains many mutually uniform classes. -/
lemma exists_pairwise_uniform_parts
    (P : Finpartition (Finset.univ : Finset A)) (η : ℝ) (N : ℕ)
    (hN : 2 ≤ N) (hNP : N ≤ P.parts.card)
    (hsmall : ((N - 1 : ℕ) : ℝ) ^ 2 * η < 1)
    (hP : P.IsUniform G η) :
    ∃ f : Fin N → Finset A, Function.Injective f ∧
      (∀ i, f i ∈ P.parts) ∧
      ∀ i j : Fin N, i ≠ j → G.IsUniform η (f i) (f j) := by
  classical
  let B := nonUniformGraph G P η
  have hcardB : Fintype.card {U // U ∈ P.parts} = P.parts.card := by simp
  by_contra! hcontra
  have hfree : B.IndepSetFree N := by
    intro T hT
    let eT : Fin N → T := fun i => T.equivFin.symm (Fin.cast hT.card_eq.symm i)
    let e : Fin N → {U // U ∈ P.parts} := fun i => (eT i).1
    have heTinj : Function.Injective eT :=
      T.equivFin.symm.injective.comp (Fin.cast_injective hT.card_eq.symm)
    have heinj : Function.Injective e := by
      intro i j hij
      apply heTinj
      exact Subtype.ext hij
    have hf_uniform : ∀ i j : Fin N, i ≠ j → G.IsUniform η (e i).1 (e j).1 := by
      intro i j hij
      have hnonadj := hT.isIndepSet (eT i).property (eT j).property (heinj.ne hij)
      have hnot : ¬ B.Adj (e i) (e j) := by simpa [e] using hnonadj
      by_contra hunif
      exact hnot ⟨heinj.ne hij, hunif⟩
    obtain ⟨i, j, hij, hn⟩ := hcontra (fun i => (e i).1)
      (fun i j h => heinj (Subtype.ext h)) (fun i => (e i).2)
    exact hn (hf_uniform i j hij)
  have hcf : Bᶜ.CliqueFree ((N - 1) + 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ N)] using hfree
  let k := P.parts.card
  have hkN : N ≤ k := hNP
  have hkpos : 0 < k := lt_of_lt_of_le (by omega : 0 < N) hkN
  have hedge_turan :
      Bᶜ.edgeFinset.card ≤
        (SimpleGraph.turanGraph k (N - 1)).edgeFinset.card := by
    simpa [k, hcardB, SimpleGraph.card_edgeFinset_turanGraph] using
      (hcf.card_edgeFinset_le (r := N - 1))
  have hcomp :
      2 * (N - 1) * Bᶜ.edgeFinset.card ≤ (N - 2) * k ^ 2 := by
    calc
      2 * (N - 1) * Bᶜ.edgeFinset.card ≤
          2 * (N - 1) * (SimpleGraph.turanGraph k (N - 1)).edgeFinset.card := by
            gcongr
      _ ≤ ((N - 1) - 1) * k ^ 2 :=
        SimpleGraph.mul_card_edgeFinset_turanGraph_le
      _ = (N - 2) * k ^ 2 := by rw [show (N - 1) - 1 = N - 2 by omega]
  have htotal : B.edgeFinset.card + Bᶜ.edgeFinset.card = k.choose 2 := by
    simpa [k, hcardB] using card_edges_add_compl B
  have hirr : ((2 * B.edgeFinset.card : ℕ) : ℝ) ≤
      ((k * (k - 1) : ℕ) : ℝ) * η := by
    rw [two_mul_card_nonUniformGraph_edges G P η]
    simpa [Finpartition.IsUniform, k] using hP
  have hkprodpos : (0 : ℝ) < ((k * (k - 1) : ℕ) : ℝ) := by
    norm_cast
    exact Nat.mul_pos hkpos (Nat.sub_pos_iff_lt.mpr (lt_of_lt_of_le (by omega) hkN))
  have hupper :
      (((N - 1) ^ 2 * (2 * B.edgeFinset.card) : ℕ) : ℝ) <
        ((k * (k - 1) : ℕ) : ℝ) := by
    calc
      (((N - 1) ^ 2 * (2 * B.edgeFinset.card) : ℕ) : ℝ) =
          (((N - 1 : ℕ) : ℝ) ^ 2) * ((2 * B.edgeFinset.card : ℕ) : ℝ) := by norm_num
      _ ≤ (((N - 1 : ℕ) : ℝ) ^ 2) *
          (((k * (k - 1) : ℕ) : ℝ) * η) := by gcongr
      _ = ((k * (k - 1) : ℕ) : ℝ) *
          ((((N - 1 : ℕ) : ℝ) ^ 2) * η) := by ring
      _ < ((k * (k - 1) : ℕ) : ℝ) * 1 :=
        mul_lt_mul_of_pos_left hsmall hkprodpos
      _ = ((k * (k - 1) : ℕ) : ℝ) := mul_one _
  have htotal' :
      2 * B.edgeFinset.card + 2 * Bᶜ.edgeFinset.card = k * (k - 1) := by
    calc
      2 * B.edgeFinset.card + 2 * Bᶜ.edgeFinset.card =
          2 * (B.edgeFinset.card + Bᶜ.edgeFinset.card) := by omega
      _ = 2 * k.choose 2 := by rw [htotal]
      _ = k * (k - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hcompR :
      (2 : ℝ) * ((N - 1 : ℕ) : ℝ) * Bᶜ.edgeFinset.card ≤
        ((N - 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast hcomp
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)] at hcompR
  have htotalR :
      (2 : ℝ) * B.edgeFinset.card + 2 * Bᶜ.edgeFinset.card =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast htotal'
  rw [Nat.cast_sub (by omega : 1 ≤ k)] at htotalR
  have hkNR : (N : ℝ) ≤ k := by exact_mod_cast hkN
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlowerR :
      (k : ℝ) * ((k : ℝ) - N + 1) ≤
        ((N : ℝ) - 1) * (2 * B.edgeFinset.card) := by
    have hscaled := congrArg (fun x : ℝ => ((N : ℝ) - 1) * x) htotalR
    ring_nf at hscaled hcompR ⊢
    nlinarith
  have hfactor :
      (0 : ℝ) ≤ (k : ℝ) * ((N : ℝ) - 2) * ((k : ℝ) - N) := by
    positivity
  have halgebraR :
      (k : ℝ) * ((k : ℝ) - 1) ≤
        ((N : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - N + 1)) := by
    nlinarith
  have hlowerR' :
      (k : ℝ) * ((k : ℝ) - 1) ≤
        ((N : ℝ) - 1) ^ 2 * (2 * B.edgeFinset.card) := by
    calc
      (k : ℝ) * ((k : ℝ) - 1) ≤
          ((N : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - N + 1)) := halgebraR
      _ ≤ ((N : ℝ) - 1) * (((N : ℝ) - 1) * (2 * B.edgeFinset.card)) := by
        gcongr
        nlinarith
      _ = ((N : ℝ) - 1) ^ 2 * (2 * B.edgeFinset.card) := by ring
  have hupperR :
      (((N - 1 : ℕ) : ℝ)) ^ 2 * (2 * B.edgeFinset.card) <
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hupper
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ k)] at hupperR
  norm_num at hupperR
  exact (not_lt_of_ge hlowerR') hupperR

end UniformPairExtraction

section TypicalVertices

variable {A : Type*} [Fintype A] [DecidableEq A]
  (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Uniformity is preserved by complementation on disjoint vertex sets. -/
lemma isUniform_compl_of_disjoint {s t : Finset A} {η : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : Disjoint s t)
    (hu : G.IsUniform η s t) : Gᶜ.IsUniform η s t := by
  intro s' hs's t' ht't hs' ht'
  have hη : 0 < η := hu.pos
  have hs'ne : s'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hzero
    rw [hzero, Finset.card_empty, Nat.cast_zero] at hs'
    have : (0 : ℝ) < (s.card : ℝ) * η := mul_pos (by exact_mod_cast hs.card_pos) hη
    linarith
  have ht'ne : t'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hzero
    rw [hzero, Finset.card_empty, Nat.cast_zero] at ht'
    have : (0 : ℝ) < (t.card : ℝ) * η := mul_pos (by exact_mod_cast ht.card_pos) hη
    linarith
  have hst' : Disjoint s' t' := hst.mono hs's ht't
  have hmain := hu hs's ht't hs' ht'
  have hsum := G.edgeDensity_add_edgeDensity_compl hs'ne ht'ne hst'
  have hsum0 := G.edgeDensity_add_edgeDensity_compl hs ht hst
  have hsumR : (G.edgeDensity s' t' : ℝ) + Gᶜ.edgeDensity s' t' = 1 := by
    exact_mod_cast hsum
  have hsum0R : (G.edgeDensity s t : ℝ) + Gᶜ.edgeDensity s t = 1 := by
    exact_mod_cast hsum0
  have hc : (Gᶜ.edgeDensity s' t' : ℝ) = 1 - G.edgeDensity s' t' := by linarith
  have hc0 : (Gᶜ.edgeDensity s t : ℝ) = 1 - G.edgeDensity s t := by linarith
  rw [hc, hc0, show 1 - (G.edgeDensity s' t' : ℝ) -
      (1 - G.edgeDensity s t) = -(G.edgeDensity s' t' - G.edgeDensity s t) by ring,
    abs_neg]
  exact hmain

/-- Vertices whose degree into `t` is lower than regularity predicts. -/
noncomputable def badVertices (η : ℝ) (s t : Finset A) : Finset A :=
  {x ∈ s | #{y ∈ t | G.Adj x y} < (G.edgeDensity s t - η) * #t}

private lemma card_interedges_badVertices_le {s t : Finset A} {η : ℝ} :
    #(Rel.interedges G.Adj (badVertices G η s t) t) ≤
      #(badVertices G η s t) * #t * (G.edgeDensity s t - η) := by
  classical
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#t : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le

private lemma edgeDensity_badVertices_le {s t : Finset A} {η : ℝ}
    (hη : 0 ≤ η) (hd : 2 * η ≤ G.edgeDensity s t) :
    G.edgeDensity (badVertices G η s t) t ≤ G.edgeDensity s t - η := by
  rw [SimpleGraph.edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) (sub_nonneg_of_le <| by linarith) ?_
  rw [mul_comm]
  exact card_interedges_badVertices_le G

/-- In a regular pair, at most an `η`-fraction of the first class is atypical. -/
lemma card_badVertices_le {s t : Finset A} {η : ℝ}
    (hd : 2 * η ≤ G.edgeDensity s t) (hu : G.IsUniform η s t) :
    ((badVertices G η s t).card : ℝ) ≤ s.card * η := by
  have hηone : η ≤ 1 := (le_mul_of_one_le_left hu.pos.le (by simp)).trans
    (hd.trans <| mod_cast G.edgeDensity_le_one s t)
  by_contra! h
  have hdiff :
      |(G.edgeDensity (badVertices G η s t) t - G.edgeDensity s t : ℝ)| < η :=
    hu (filter_subset _ _) Subset.rfl h.le
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hηone)
  rw [abs_sub_lt_iff] at hdiff
  linarith [edgeDensity_badVertices_le G hu.pos.le hd]

/-- A vertex outside `badVertices` satisfies the corresponding degree lower bound. -/
lemma card_neighbors_ge_of_not_bad {s t : Finset A} {η : ℝ} {x : A}
    (hx : x ∈ s) (hxbad : x ∉ badVertices G η s t) :
    (G.edgeDensity s t - η) * t.card ≤ ({y ∈ t | G.Adj x y}.card : ℝ) := by
  simpa [badVertices, hx, not_lt] using hxbad

/--
Vertices of `s` that have fewer neighbors in a prescribed large subset
`t' ⊆ t` than the density of the original pair `(s,t)` predicts.
-/
noncomputable def relativeBadVertices (η : ℝ) (s t t' : Finset A) : Finset A :=
  {x ∈ s | #{y ∈ t' | G.Adj x y} < (G.edgeDensity s t - η) * #t'}

private lemma card_interedges_relativeBadVertices_le
    {s t t' : Finset A} {η : ℝ} :
    #(Rel.interedges G.Adj (relativeBadVertices G η s t t') t') ≤
      #(relativeBadVertices G η s t t') * #t' * (G.edgeDensity s t - η) := by
  classical
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#t' : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le

/-- The relative bad set still has size at most an `η`-fraction of `s`. -/
lemma card_relativeBadVertices_le
    {s t t' : Finset A} {η : ℝ}
    (ht'sub : t' ⊆ t) (ht'card : (t.card : ℝ) * η ≤ t'.card)
    (hd : η ≤ G.edgeDensity s t) (hu : G.IsUniform η s t) :
    ((relativeBadVertices G η s t t').card : ℝ) ≤ s.card * η := by
  by_contra! hbad
  have hdiff :
      |(G.edgeDensity (relativeBadVertices G η s t t') t' - G.edgeDensity s t : ℝ)| < η :=
    hu (filter_subset _ _) ht'sub hbad.le ht'card
  have hdensity :
      G.edgeDensity (relativeBadVertices G η s t t') t' ≤ G.edgeDensity s t - η := by
    rw [SimpleGraph.edgeDensity_def]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) (sub_nonneg.mpr hd) ?_
    rw [mul_comm]
    exact card_interedges_relativeBadVertices_le G
  rw [abs_sub_lt_iff] at hdiff
  linarith

/-- Outside the relative bad set, the predicted degree lower bound holds. -/
lemma card_neighbors_ge_of_not_relativeBad
    {s t t' : Finset A} {η : ℝ} {x : A}
    (hx : x ∈ s) (hxbad : x ∉ relativeBadVertices G η s t t') :
    (G.edgeDensity s t - η) * t'.card ≤
      ({y ∈ t' | G.Adj x y}.card : ℝ) := by
  simpa [relativeBadVertices, hx, not_lt] using hxbad

end TypicalVertices

section InducedEmbedding

variable {I A : Type*} [DecidableEq I] [Fintype A] [DecidableEq A]
  (H : SimpleGraph I) [DecidableRel H.Adj]
  (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Use adjacency in `G` for an edge of `H`, and adjacency in `Gᶜ` for a nonedge. -/
def targetGraph (i j : I) : SimpleGraph A := if H.Adj i j then G else Gᶜ

noncomputable instance targetGraph.instDecidableRel (i j : I) :
    DecidableRel (targetGraph H G i j).Adj := Classical.decRel _

/--
Greedy embedding with shrinking candidate sets. `d` records how many
vertices have already been embedded, so candidates have retained a
`q^d`-fraction of their original class.
-/
lemma inducedEmbeddingAux
    (U : I → Finset A) (η ρ q : ℝ) (N d n : ℕ)
    (hU_nonempty : ∀ i, (U i).Nonempty)
    (huniform : ∀ i j, i ≠ j →
      (targetGraph H G i j).IsUniform η (U i) (U j))
    (hdense : ∀ i j, i ≠ j →
      ρ ≤ (targetGraph H G i j).edgeDensity (U i) (U j))
    (hη : 0 ≤ η) (hq : 0 < q) (hq1 : q ≤ 1) (hqρ : q + η ≤ ρ)
    (hglobal : (N : ℝ) * η < q ^ N) (hdn : d + n = N)
    (idx : Fin n → I) (hidx : Function.Injective idx)
    (S : Fin n → Finset A)
    (hSU : ∀ i, S i ⊆ U (idx i))
    (hScard : ∀ i, q ^ d * (U (idx i)).card ≤ (S i).card) :
    ∃ f : Fin n → A, (∀ i, f i ∈ S i) ∧
      ∀ i j : Fin n, i < j → (targetGraph H G (idx i) (idx j)).Adj (f i) (f j) := by
  classical
  induction n generalizing d with
  | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
      let i₀ : I := idx 0
      let U₀ : Finset A := U i₀
      let S₀ : Finset A := S 0
      let idx' : Fin n → I := fun j => idx j.succ
      have hidx' : Function.Injective idx' := hidx.comp (Fin.succ_injective n)
      have hi₀j (j : Fin n) : i₀ ≠ idx' j := by
        intro h
        exact Fin.succ_ne_zero j (hidx h).symm
      let K (j : Fin n) : SimpleGraph A := targetGraph H G i₀ (idx' j)
      let bad (j : Fin n) : Finset A :=
        relativeBadVertices (K j) η U₀ (U (idx' j)) (S j.succ)
      have hdle : d ≤ N := by omega
      have hpow : q ^ N ≤ q ^ d := pow_right_anti₀ hq.le hq1 hdle
      have hNpos : 0 < N := by omega
      have hηN : η ≤ (N : ℝ) * η := by
        nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hNpos]
      have hηpow : η < q ^ d := hηN.trans_lt (hglobal.trans_le hpow)
      have htailLarge (j : Fin n) :
          ((U (idx' j)).card : ℝ) * η ≤ (S j.succ).card := by
        calc
          ((U (idx' j)).card : ℝ) * η ≤
              q ^ d * (U (idx' j)).card := by
                nlinarith [mul_nonneg (show (0 : ℝ) ≤ (U (idx' j)).card by positivity)
                  hη]
          _ ≤ (S j.succ).card := hScard j.succ
      have hbad (j : Fin n) : ((bad j).card : ℝ) ≤ U₀.card * η := by
        have hηdens : η ≤ (K j).edgeDensity U₀ (U (idx' j)) := by
          have := hdense i₀ (idx' j) (hi₀j j)
          dsimp [K]
          linarith
        exact card_relativeBadVertices_le (K j) (hSU j.succ) (htailLarge j)
          hηdens (huniform i₀ (idx' j) (hi₀j j))
      let badUnion : Finset A := Finset.univ.biUnion bad
      have hbadUnion : (badUnion.card : ℝ) ≤ (n : ℝ) * (U₀.card * η) := by
        calc
          (badUnion.card : ℝ) ≤ ∑ j : Fin n, ((bad j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin n, (U₀.card : ℝ) * η := by
            exact Finset.sum_le_sum fun j _ => hbad j
          _ = (n : ℝ) * (U₀.card * η) := by simp
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
      have hnηpow : (n : ℝ) * η < q ^ d := by
        calc
          (n : ℝ) * η ≤ N * η := by gcongr
          _ < q ^ N := hglobal
          _ ≤ q ^ d := hpow
      have hU₀pos : (0 : ℝ) < U₀.card := by
        exact_mod_cast (hU_nonempty i₀).card_pos
      have hbad_lt_S : badUnion.card < S₀.card := by
        have hreal : (badUnion.card : ℝ) < S₀.card := calc
          (badUnion.card : ℝ) ≤ (n : ℝ) * (U₀.card * η) := hbadUnion
          _ = ((n : ℝ) * η) * U₀.card := by ring
          _ < q ^ d * U₀.card := mul_lt_mul_of_pos_right hnηpow hU₀pos
          _ ≤ S₀.card := hScard 0
        exact_mod_cast hreal
      have hnotSub : ¬ S₀ ⊆ badUnion := fun hsub =>
        (not_lt_of_ge (Finset.card_le_card hsub)) hbad_lt_S
      obtain ⟨x, hxS₀, hxgood⟩ := Set.not_subset.mp hnotSub
      have hxU₀ : x ∈ U₀ := hSU 0 hxS₀
      have hxnotbad (j : Fin n) : x ∉ bad j := by
        intro hx
        exact hxgood (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
      let S' (j : Fin n) : Finset A := {y ∈ S j.succ | (K j).Adj x y}
      have hS'U (j : Fin n) : S' j ⊆ U (idx' j) :=
        fun y hy => hSU j.succ (Finset.mem_filter.1 hy).1
      have hS'card (j : Fin n) :
          q ^ (d + 1) * (U (idx' j)).card ≤ (S' j).card := by
        have hdegree := card_neighbors_ge_of_not_relativeBad (K j) hxU₀ (hxnotbad j)
        have hqden : q ≤ (K j).edgeDensity U₀ (U (idx' j)) - η := by
          have := hdense i₀ (idx' j) (hi₀j j)
          dsimp [K]
          linarith
        calc
          q ^ (d + 1) * (U (idx' j)).card =
              q * (q ^ d * (U (idx' j)).card) := by rw [pow_succ]; ring
          _ ≤ q * (S j.succ).card := by gcongr; exact hScard j.succ
          _ ≤ ((K j).edgeDensity U₀ (U (idx' j)) - η) * (S j.succ).card := by
            gcongr
          _ ≤ (S' j).card := by simpa [S'] using hdegree
      have hdn' : (d + 1) + n = N := by omega
      obtain ⟨f', hf'S, hf'adj⟩ := ih (d + 1) hdn' idx' hidx' S' hS'U hS'card
      let f : Fin (n + 1) → A := Fin.cons x f'
      refine ⟨f, ?_, ?_⟩
      · intro i
        refine Fin.cases hxS₀ (fun j => ?_) i
        exact (Finset.mem_filter.1 (hf'S j)).1
      · intro i j hij
        by_cases hi0 : i = 0
        · subst i
          have hj0 : j ≠ 0 := ne_of_gt hij
          obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          simpa [f, K, i₀, idx'] using (Finset.mem_filter.1 (hf'S j')).2
        · obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          have hj0 : j ≠ 0 := by
            intro hj
            subst j
            exact Fin.not_lt_zero _ hij
          obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          simpa [f, idx'] using hf'adj i' j' hij'

/-- Adjacency in `targetGraph` records exactly the adjacency pattern of `H`. -/
lemma targetGraph_adj_agrees {i j : I} {x y : A}
    (h : (targetGraph H G i j).Adj x y) : G.Adj x y ↔ H.Adj i j := by
  by_cases hij : H.Adj i j
  · simpa [targetGraph, hij] using h
  · have h' : Gᶜ.Adj x y := by simpa [targetGraph, hij] using h
    exact ⟨fun hxy => (h'.2 hxy).elim, fun hH => (hij hH).elim⟩

/-- An induced embedding lemma for mutually regular, intermediate-density classes. -/
lemma induced_copy_of_uniform_middle
    [Fintype I]
    (U : I → Finset A) (η ρ q : ℝ)
    (hU_nonempty : ∀ i, (U i).Nonempty)
    (hU_disjoint : ∀ {i j}, i ≠ j → Disjoint (U i) (U j))
    (huniform : ∀ i j, i ≠ j → G.IsUniform η (U i) (U j))
    (hlow : ∀ i j, i ≠ j → ρ ≤ G.edgeDensity (U i) (U j))
    (hhigh : ∀ i j, i ≠ j → G.edgeDensity (U i) (U j) ≤ 1 - ρ)
    (hη : 0 ≤ η) (hq : 0 < q) (hq1 : q ≤ 1) (hqρ : q + η ≤ ρ)
    (hglobal : (Fintype.card I : ℝ) * η < q ^ Fintype.card I) :
    H ⊴ G := by
  classical
  let N := Fintype.card I
  let idx : Fin N → I := (Fintype.equivFin I).symm
  have hidx : Function.Injective idx := (Fintype.equivFin I).symm.injective
  have htarget_uniform : ∀ i j, i ≠ j →
      (targetGraph H G i j).IsUniform η (U i) (U j) := by
    intro i j hij
    by_cases hHij : H.Adj i j
    · simpa [targetGraph, hHij] using huniform i j hij
    · simpa [targetGraph, hHij] using
        isUniform_compl_of_disjoint G (hU_nonempty i) (hU_nonempty j)
          (hU_disjoint hij) (huniform i j hij)
  have htarget_dense : ∀ i j, i ≠ j →
      ρ ≤ (targetGraph H G i j).edgeDensity (U i) (U j) := by
    intro i j hij
    by_cases hHij : H.Adj i j
    · simpa [targetGraph, hHij] using hlow i j hij
    · have hsum := G.edgeDensity_add_edgeDensity_compl
          (hU_nonempty i) (hU_nonempty j) (hU_disjoint hij)
      have hsumR : (G.edgeDensity (U i) (U j) : ℝ) +
          Gᶜ.edgeDensity (U i) (U j) = 1 := by exact_mod_cast hsum
      have : ρ ≤ (Gᶜ.edgeDensity (U i) (U j) : ℝ) := by
        linarith [hhigh i j hij]
      simpa [targetGraph, hHij] using this
  obtain ⟨f, hfU, hfadj⟩ := inducedEmbeddingAux H G U η ρ q N 0 N
    hU_nonempty htarget_uniform htarget_dense hη hq hq1 hqρ
    (by simpa [N] using hglobal) (by simp) idx hidx (fun i => U (idx i))
    (fun _ => Subset.rfl) (by simp)
  let φ : I → A := fun i => f (Fintype.equivFin I i)
  have hφmem (i : I) : φ i ∈ U i := by
    simpa [φ, idx] using hfU (Fintype.equivFin I i)
  have hφinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    have hd := Finset.disjoint_left.mp (hU_disjoint hne)
    exact hd (hφmem i) (by simpa [hij] using hφmem j)
  refine ⟨{
    toFun := φ
    inj' := hφinj
    map_rel_iff' := ?_
  }⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  have heij : Fintype.equivFin I i ≠ Fintype.equivFin I j :=
    (Fintype.equivFin I).injective.ne hij
  rcases lt_or_gt_of_ne heij with hlt | hgt
  · have ht := hfadj (Fintype.equivFin I i) (Fintype.equivFin I j) hlt
    simpa [φ, idx] using targetGraph_adj_agrees H G ht
  · have ht := hfadj (Fintype.equivFin I j) (Fintype.equivFin I i) hgt
    simpa [φ, idx, H.adj_comm, G.adj_comm] using targetGraph_adj_agrees H G ht

end InducedEmbedding

section SparseUnion

variable {A : Type*} [Fintype A] [DecidableEq A]
  (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Ordered edges in a set are the ordered adjacent pairs of the corresponding induced graph. -/
lemma two_mul_card_edge_induce_eq_interedges (X : Finset A) :
    2 * (G.induce (X : Set A)).edgeFinset.card = (G.interedges X X).card := by
  classical
  let J := G.induce (X : Set A)
  let Q : Finset ({x // x ∈ X} × {x // x ∈ X}) :=
    Finset.univ.filter fun p => J.Adj p.1 p.2
  rw [J.two_mul_card_edgeFinset]
  let e : (↑Q) ≃ (↑(G.interedges X X)) :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), by
          have hp := (Finset.mem_filter.1 p.2).2
          simpa [J, SimpleGraph.mem_interedges_iff] using
            (show p.1.1.1 ∈ X ∧ p.1.2.1 ∈ X ∧ G.Adj p.1.1.1 p.1.2.1 from
              ⟨p.1.1.2, p.1.2.2, hp⟩) ⟩
      invFun := fun p => ⟨(⟨p.1.1, ((G.mem_interedges_iff).mp p.2).1⟩,
          ⟨p.1.2, ((G.mem_interedges_iff).mp p.2).2.1⟩), by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, ((G.mem_interedges_iff).mp p.2).2.2⟩ ⟩
      left_inv := by intro p; apply Subtype.ext; rfl
      right_inv := by intro p; apply Subtype.ext; rfl }
  calc
    #((Finset.univ : Finset ({x // x ∈ X} × {x // x ∈ X})).filter
        fun p => J.Adj p.1 p.2) = Q.card := by rfl
    _ = Fintype.card (↑Q) := (Fintype.card_coe Q).symm
    _ = Fintype.card (↑(G.interedges X X)) := Fintype.card_congr e
    _ = (G.interedges X X).card := Fintype.card_coe _

/-- A union of many equal, mutually sparse blocks is itself sparse. -/
lemma sparse_equal_block_union
    {r m : ℕ} (U : Fin r → Finset A) (θ : ℝ)
    (hm : 0 < m) (hθ : 0 ≤ θ)
    (hcard : ∀ i, (U i).card = m)
    (hdis : ∀ {i j}, i ≠ j → Disjoint (U i) (U j))
    (hsparse : ∀ i j, i ≠ j → (G.edgeDensity (U i) (U j) : ℝ) < θ) :
    let X := Finset.univ.biUnion U
    ((2 * (G.induce (X : Set A)).edgeFinset.card : ℕ) : ℝ) ≤
      (r : ℝ) * m ^ 2 + θ * r ^ 2 * m ^ 2 := by
  classical
  dsimp
  let pairs : Finset (Fin r × Fin r) := Finset.univ ×ˢ Finset.univ
  let diag : Finset (Fin r × Fin r) := pairs.filter fun ij => ij.1 = ij.2
  let off : Finset (Fin r × Fin r) := pairs.filter fun ij => ij.1 ≠ ij.2
  have hdecomp : pairs = diag ∪ off := by
    ext ij
    simp [pairs, diag, off, Classical.em]
  have hdo : Disjoint diag off := by
    rw [Finset.disjoint_left]
    intro ij hd ho
    exact (Finset.mem_filter.1 ho).2 (Finset.mem_filter.1 hd).2
  have hdiagcard : diag.card = r := by
    let emb : Fin r ↪ Fin r × Fin r :=
      ⟨fun i => (i, i), fun i j h => congrArg Prod.fst h⟩
    have heq : diag = Finset.univ.map emb := by
      ext ij
      constructor
      · intro hij
        have heqij : ij.1 = ij.2 := (Finset.mem_filter.1 hij).2
        rw [Finset.mem_map]
        exact ⟨ij.1, Finset.mem_univ _, Prod.ext rfl heqij⟩
      · intro hij
        rw [Finset.mem_map] at hij
        obtain ⟨i, -, rfl⟩ := hij
        change (i, i) ∈ diag
        simp [diag, pairs]
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hoffcard : off.card ≤ r ^ 2 := by
    calc
      off.card ≤ pairs.card := Finset.card_le_card (filter_subset _ _)
      _ = r ^ 2 := by simp [pairs, pow_two]
  have hinterdiag (ij : Fin r × Fin r) (hij : ij ∈ diag) :
      ((G.interedges (U ij.1) (U ij.2)).card : ℝ) ≤ m ^ 2 := by
    have := G.card_interedges_le_mul (U ij.1) (U ij.2)
    rw [hcard ij.1, hcard ij.2] at this
    norm_cast
    simpa [pow_two] using this
  have hinteroff (ij : Fin r × Fin r) (hij : ij ∈ off) :
      ((G.interedges (U ij.1) (U ij.2)).card : ℝ) ≤ θ * m ^ 2 := by
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.1 hij).2
    have hdens := hsparse ij.1 ij.2 hne
    rw [SimpleGraph.edgeDensity_def, hcard ij.1, hcard ij.2] at hdens
    push_cast at hdens
    have hmR : (0 : ℝ) < (m : ℝ) * m := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hm)
    have := (div_lt_iff₀ hmR).mp hdens
    nlinarith
  have hsumdiag :
      (∑ ij ∈ diag, ((G.interedges (U ij.1) (U ij.2)).card : ℝ)) ≤ r * m ^ 2 := by
    calc
      _ ≤ diag.card * (m : ℝ) ^ 2 :=
        by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hinterdiag
      _ = r * (m : ℝ) ^ 2 := by rw [hdiagcard]
  have hsumoff :
      (∑ ij ∈ off, ((G.interedges (U ij.1) (U ij.2)).card : ℝ)) ≤
        θ * r ^ 2 * m ^ 2 := by
    calc
      _ ≤ off.card * (θ * (m : ℝ) ^ 2) :=
        by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hinteroff
      _ ≤ (r : ℝ) ^ 2 * (θ * (m : ℝ) ^ 2) := by
        gcongr
        exact_mod_cast hoffcard
      _ = θ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
  rw [two_mul_card_edge_induce_eq_interedges]
  have hinter := G.interedges_biUnion (Finset.univ : Finset (Fin r))
    (Finset.univ : Finset (Fin r)) U U
  rw [hinter]
  calc
    (((pairs.biUnion fun ij => G.interedges (U ij.1) (U ij.2)).card : ℕ) : ℝ) ≤
        ∑ ij ∈ pairs, ((G.interedges (U ij.1) (U ij.2)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ = (∑ ij ∈ diag, ((G.interedges (U ij.1) (U ij.2)).card : ℝ)) +
        ∑ ij ∈ off, ((G.interedges (U ij.1) (U ij.2)).card : ℝ) := by
          rw [hdecomp, Finset.sum_union hdo]
    _ ≤ (r : ℝ) * m ^ 2 + θ * r ^ 2 * m ^ 2 := add_le_add hsumdiag hsumoff

/-- A bounded-block version of `sparse_equal_block_union`. -/
lemma sparse_bounded_block_union
    {r b : ℕ} (U : Fin r → Finset A) (θ : ℝ)
    (hθ : 0 ≤ θ)
    (hne : ∀ i, (U i).Nonempty)
    (hcard : ∀ i, (U i).card ≤ b)
    (hsparse : ∀ i j, i ≠ j → (G.edgeDensity (U i) (U j) : ℝ) < θ) :
    let X := Finset.univ.biUnion U
    ((2 * (G.induce (X : Set A)).edgeFinset.card : ℕ) : ℝ) ≤
      (r : ℝ) * b ^ 2 + θ * r ^ 2 * b ^ 2 := by
  classical
  dsimp
  let pairs : Finset (Fin r × Fin r) := Finset.univ ×ˢ Finset.univ
  let diag : Finset (Fin r × Fin r) := pairs.filter fun ij => ij.1 = ij.2
  let off : Finset (Fin r × Fin r) := pairs.filter fun ij => ij.1 ≠ ij.2
  have hdecomp : pairs = diag ∪ off := by
    ext ij
    simp [pairs, diag, off, Classical.em]
  have hdo : Disjoint diag off := by
    rw [Finset.disjoint_left]
    intro ij hd ho
    exact (Finset.mem_filter.1 ho).2 (Finset.mem_filter.1 hd).2
  have hdiagcard : diag.card = r := by
    let emb : Fin r ↪ Fin r × Fin r :=
      ⟨fun i => (i, i), fun i j h => congrArg Prod.fst h⟩
    have heq : diag = Finset.univ.map emb := by
      ext ij
      constructor
      · intro hij
        have heqij : ij.1 = ij.2 := (Finset.mem_filter.1 hij).2
        rw [Finset.mem_map]
        exact ⟨ij.1, Finset.mem_univ _, Prod.ext rfl heqij⟩
      · intro hij
        rw [Finset.mem_map] at hij
        obtain ⟨i, -, rfl⟩ := hij
        change (i, i) ∈ diag
        simp [diag, pairs]
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hoffcard : off.card ≤ r ^ 2 := by
    calc
      off.card ≤ pairs.card := Finset.card_le_card (filter_subset _ _)
      _ = r ^ 2 := by simp [pairs, pow_two]
  have hinterdiag (ij : Fin r × Fin r) (hij : ij ∈ diag) :
      ((G.interedges (U ij.1) (U ij.2)).card : ℝ) ≤ b ^ 2 := by
    calc
      ((G.interedges (U ij.1) (U ij.2)).card : ℝ) ≤
          ((U ij.1).card * (U ij.2).card : ℕ) := by
            exact_mod_cast G.card_interedges_le_mul (U ij.1) (U ij.2)
      _ ≤ (b : ℝ) ^ 2 := by
        exact_mod_cast (show (U ij.1).card * (U ij.2).card ≤ b ^ 2 by
          simpa [pow_two] using Nat.mul_le_mul (hcard ij.1) (hcard ij.2))
  have hinteroff (ij : Fin r × Fin r) (hij : ij ∈ off) :
      ((G.interedges (U ij.1) (U ij.2)).card : ℝ) ≤ θ * b ^ 2 := by
    have hneij : ij.1 ≠ ij.2 := (Finset.mem_filter.1 hij).2
    have hdens := hsparse ij.1 ij.2 hneij
    rw [SimpleGraph.edgeDensity_def] at hdens
    push_cast at hdens
    have hden : (0 : ℝ) < (U ij.1).card * (U ij.2).card := by
      exact mul_pos (by exact_mod_cast (hne ij.1).card_pos)
        (by exact_mod_cast (hne ij.2).card_pos)
    have hraw := (div_lt_iff₀ hden).mp hdens
    calc
      ((G.interedges (U ij.1) (U ij.2)).card : ℝ) ≤
          θ * ((U ij.1).card * (U ij.2).card) := hraw.le
      _ ≤ θ * (b : ℝ) ^ 2 := by
        gcongr
        exact_mod_cast (show (U ij.1).card * (U ij.2).card ≤ b ^ 2 by
          simpa [pow_two] using Nat.mul_le_mul (hcard ij.1) (hcard ij.2))
  have hsumdiag :
      (∑ ij ∈ diag, ((G.interedges (U ij.1) (U ij.2)).card : ℝ)) ≤ r * b ^ 2 := by
    calc
      _ ≤ diag.card * (b : ℝ) ^ 2 :=
        by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hinterdiag
      _ = r * (b : ℝ) ^ 2 := by rw [hdiagcard]
  have hsumoff :
      (∑ ij ∈ off, ((G.interedges (U ij.1) (U ij.2)).card : ℝ)) ≤
        θ * r ^ 2 * b ^ 2 := by
    calc
      _ ≤ off.card * (θ * (b : ℝ) ^ 2) :=
        by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hinteroff
      _ ≤ (r : ℝ) ^ 2 * (θ * (b : ℝ) ^ 2) := by
        gcongr
        exact_mod_cast hoffcard
      _ = θ * (r : ℝ) ^ 2 * (b : ℝ) ^ 2 := by ring
  rw [two_mul_card_edge_induce_eq_interedges]
  have hinter := G.interedges_biUnion (Finset.univ : Finset (Fin r))
    (Finset.univ : Finset (Fin r)) U U
  rw [hinter]
  calc
    (((pairs.biUnion fun ij => G.interedges (U ij.1) (U ij.2)).card : ℕ) : ℝ) ≤
        ∑ ij ∈ pairs, ((G.interedges (U ij.1) (U ij.2)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ = (∑ ij ∈ diag, ((G.interedges (U ij.1) (U ij.2)).card : ℝ)) +
        ∑ ij ∈ off, ((G.interedges (U ij.1) (U ij.2)).card : ℝ) := by
          rw [hdecomp, Finset.sum_union hdo]
    _ ≤ (r : ℝ) * b ^ 2 + θ * r ^ 2 * b ^ 2 := add_le_add hsumdiag hsumoff

end SparseUnion

section NumericalChoice

/-- A positive regularity scale satisfying both extraction and embedding requirements. -/
lemma exists_small_regularity_scale (q : ℝ) (N h : ℕ) (hq : 0 < q) :
    ∃ η : ℝ, 0 < η ∧ η < q ∧
      ((N - 1 : ℕ) : ℝ) ^ 2 * η < 1 ∧
      (h : ℝ) * η < q ^ h := by
  let a : ℝ := q
  let b : ℝ := 1 / ((((N - 1 : ℕ) : ℝ) ^ 2) + 1)
  let c : ℝ := q ^ h / ((h : ℝ) + 1)
  let t := min a (min b c)
  have ha : 0 < a := hq
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  have ht : 0 < t := by simp [t, ha, hb, hc]
  refine ⟨t / 2, by positivity, ?_, ?_, ?_⟩
  · have hta : t ≤ a := min_le_left _ _
    have hta' : t ≤ q := by simpa [a] using hta
    linarith
  · have htb : t ≤ b := (min_le_right a _).trans (min_le_left b c)
    have hden : 0 < ((((N - 1 : ℕ) : ℝ) ^ 2) + 1) := by positivity
    have hmul : ((((N - 1 : ℕ) : ℝ) ^ 2) + 1) * (t / 2) < 1 := by
      have hlt : t / 2 < b := by linarith
      have hlt' : t / 2 < 1 / ((((N - 1 : ℕ) : ℝ) ^ 2) + 1) := by
        simpa [b] using hlt
      rw [lt_div_iff₀ hden] at hlt'
      nlinarith
    nlinarith [sq_nonneg (((N - 1 : ℕ) : ℝ))]
  · have htc : t ≤ c := (min_le_right a _).trans (min_le_right b c)
    have hhden : (0 : ℝ) < (h : ℝ) + 1 := by positivity
    have hmul : ((h : ℝ) + 1) * (t / 2) < q ^ h := by
      have hlt : t / 2 < c := by linarith
      have hlt' : t / 2 < q ^ h / ((h : ℝ) + 1) := by simpa [c] using hlt
      rw [lt_div_iff₀ hhden] at hlt'
      nlinarith
    nlinarith

/-- The numerical estimate used for a sparse union of regularity classes. -/
lemma sparse_numerical_bound {E r m x e : ℕ}
    (hE : 0 < E) (hr : 128 * E ≤ r) (hm : 0 < m) (hx : r * m ≤ x)
    (he : (e : ℝ) ≤
      (r : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 +
        (1 / (1024 * (E : ℝ))) * (r : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) :
    E * e ≤ x * (x - 1) := by
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hEone : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hrR : (128 : ℝ) * E ≤ r := by exact_mod_cast hr
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hxR : (r : ℝ) * m ≤ x := by exact_mod_cast hx
  have hr128 : (128 : ℝ) ≤ r := by nlinarith
  have hx128 : (128 : ℝ) ≤ x := by
    have hrm : (r : ℝ) ≤ r * m := by nlinarith
    linarith
  have hb : (((m + 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) := by
    push_cast
    linarith
  have hb2 : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (((m + 1 : ℕ) : ℝ)), sq_nonneg (m : ℝ)]
  have hEr : (E : ℝ) * r ≤ (r : ℝ) ^ 2 / 128 := by
    have hrnonneg : (0 : ℝ) ≤ r := by positivity
    nlinarith [mul_nonneg hrnonneg (sub_nonneg.mpr hrR)]
  have hEt : (E : ℝ) * (1 / (1024 * (E : ℝ))) = 1 / 1024 := by
    field_simp
  have he' : (E : ℝ) * e ≤ (9 / 256 : ℝ) * ((r : ℝ) * m) ^ 2 := by
    calc
      (E : ℝ) * e ≤ (E : ℝ) *
          ((r : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 +
            (1 / (1024 * (E : ℝ))) * (r : ℝ) ^ 2 *
              ((m + 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ = ((E : ℝ) * r +
          ((E : ℝ) * (1 / (1024 * (E : ℝ)))) * (r : ℝ) ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ = ((E : ℝ) * r + (1 / 1024 : ℝ) * (r : ℝ) ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 2 := by rw [hEt]
      _ ≤ (((r : ℝ) ^ 2 / 128) + (1 / 1024 : ℝ) * (r : ℝ) ^ 2) *
          ((m + 1 : ℕ) : ℝ) ^ 2 := by gcongr
      _ = (9 / 1024 : ℝ) * (r : ℝ) ^ 2 *
          ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ (9 / 1024 : ℝ) * (r : ℝ) ^ 2 * (4 * (m : ℝ) ^ 2) := by
        gcongr
      _ = (9 / 256 : ℝ) * ((r : ℝ) * m) ^ 2 := by ring
  have hxx : (9 / 256 : ℝ) * ((r : ℝ) * m) ^ 2 ≤
      (9 / 256 : ℝ) * (x : ℝ) ^ 2 := by
    gcongr
  have hxone : 1 ≤ x := by exact_mod_cast (show (1 : ℝ) ≤ x by linarith)
  have hfinalR : (E : ℝ) * e ≤ (x : ℝ) * ((x : ℝ) - 1) := by
    nlinarith [he'.trans hxx, sq_nonneg (x : ℝ)]
  have hcast : ((E * e : ℕ) : ℝ) ≤ ((x * (x - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hxone]
    exact hfinalR
  exact_mod_cast hcast

end NumericalChoice

section RodlTheorem

/-- Taking an induced subgraph commutes with complementation. -/
lemma compl_induce_eq_induce_compl
    {A : Type*} (G : SimpleGraph A) (S : Set A) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext x y
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

/-- The selected pairwise-disjoint blocks contribute the sum of their cardinalities. -/
lemma card_biUnion_eq_sum_of_pairwise_disjoint
    {A : Type*} [DecidableEq A] {r : ℕ} (U : Fin r → Finset A)
    (hdis : ∀ {i j}, i ≠ j → Disjoint (U i) (U j)) :
    (Finset.univ.biUnion U).card = ∑ i : Fin r, (U i).card := by
  classical
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact hdis hij

/--
Proof of Rödl's theorem. Regularity and Turán's theorem produce a large family
of pairwise regular classes. A three-color Ramsey argument yields either a
sparse union in the graph, a sparse union in its complement, or sufficiently
many intermediate-density pairs to embed an induced copy of the forbidden
graph.
-/
theorem rodl_theorem :
    ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (E : ℕ),
      0 < E → ∃ D : ℕ, 0 < D ∧
        ∀ {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
          [DecidableRel G.Adj],
          ¬ H ⊴ G →
            ∃ X : Finset V, Fintype.card V ≤ D * X.card ∧
              HasSparseSide (G.induce (X : Set V)) E := by
  classical
  intro W _ H E hE
  let h := Fintype.card W
  let r := max (128 * E) h
  have hrE : 128 * E ≤ r := le_max_left _ _
  have hhr : h ≤ r := le_max_right _ _
  have hrpos : 0 < r := by
    have : 0 < 128 * E := Nat.mul_pos (by norm_num) hE
    exact this.trans_le hrE
  let N := ramseyBound 3 r
  have hrN : r ≤ N := by
    have hrm : r ≤ 3 * (r - 1) + 1 := by omega
    exact hrm.trans (by
      simpa [N, ramseyBound] using
        (le_focusBound (q := 3) (n := 3 * (r - 1) + 1) (by norm_num)))
  have hNtwo : 2 ≤ N := by omega
  let β : ℝ := 1 / (1024 * (E : ℝ))
  let q : ℝ := β / 2
  have hβ : 0 < β := by dsimp [β]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨η, hη, hηq, hηextract, hηembed⟩ :=
    exists_small_regularity_scale q N h hq
  let M := SzemerediRegularity.bound η N
  have hNM : N ≤ M := SzemerediRegularity.le_bound η N
  have hMpos : 0 < M := lt_of_lt_of_le (by omega : 0 < N) hNM
  refine ⟨2 * M, by positivity, ?_⟩
  intro V _ _ G _ hfree
  by_cases hnlarge : N ≤ Fintype.card V
  · obtain ⟨P, hPeq, hNP, hPM, hPunif⟩ := szemeredi_regularity G hη hnlarge
    obtain ⟨classes, hclasses_inj, hclasses_mem, hclasses_uniform⟩ :=
      exists_pairwise_uniform_parts G P η N hNtwo hNP hηextract hPunif
    let edgeColour : Fin N → Fin N → Fin 3 := fun i j =>
      if G.edgeDensity (classes i) (classes j) < β then ⟨0, by omega⟩
      else if Gᶜ.edgeDensity (classes i) (classes j) < β then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    have hcolour_symm : ∀ i j, edgeColour i j = edgeColour j i := by
      intro i j
      simp only [edgeColour]
      rw [G.edgeDensity_comm (classes i) (classes j),
        Gᶜ.edgeDensity_comm (classes i) (classes j)]
    obtain ⟨sel, hsel_inj, -, colour, hmono⟩ :=
      exists_monochromatic_tuple (q := 3) (r := r) (by norm_num) hrpos
        edgeColour Finset.univ hcolour_symm (by simp [N])
    let U : Fin r → Finset V := fun i => classes (sel i)
    have hUmem (i : Fin r) : U i ∈ P.parts := hclasses_mem (sel i)
    have hUne (i : Fin r) : (U i).Nonempty := P.nonempty_of_mem_parts (hUmem i)
    have hUinj : Function.Injective U := hclasses_inj.comp hsel_inj
    have hUdis : ∀ {i j : Fin r}, i ≠ j → Disjoint (U i) (U j) := by
      intro i j hij
      exact P.disjoint (hUmem i) (hUmem j) (hUinj.ne hij)
    have hUuniform : ∀ i j : Fin r, i ≠ j → G.IsUniform η (U i) (U j) := by
      intro i j hij
      exact hclasses_uniform (sel i) (sel j) (hsel_inj.ne hij)
    let m := Fintype.card V / P.parts.card
    have hkpos : 0 < P.parts.card := lt_of_lt_of_le (by omega : 0 < N) hNP
    have hkV : P.parts.card ≤ Fintype.card V := by
      simpa using P.card_parts_le_card
    have hmpos : 0 < m := by
      exact Nat.div_pos hkV hkpos
    have hUlower (i : Fin r) : m ≤ (U i).card := by
      simpa [m] using hPeq.average_le_card_part (hUmem i)
    have hUupper (i : Fin r) : (U i).card ≤ m + 1 := by
      simpa [m] using hPeq.card_part_le_average_add_one (hUmem i)
    let X : Finset V := Finset.univ.biUnion U
    have hXcard : X.card = ∑ i : Fin r, (U i).card := by
      simpa [X] using card_biUnion_eq_sum_of_pairwise_disjoint U hUdis
    have hXlower : r * m ≤ X.card := by
      rw [hXcard]
      calc
        r * m = ∑ _i : Fin r, m := by simp
        _ ≤ ∑ i : Fin r, (U i).card := Finset.sum_le_sum fun i _ => hUlower i
    have hmX : m ≤ X.card := by
      have hrone : 1 ≤ r := hrpos
      exact (Nat.le_mul_of_pos_left m hrpos).trans hXlower
    have hn_partition : Fintype.card V < P.parts.card * (m + 1) := by
      simpa [m, Nat.mul_comm] using
        (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (Fintype.card V / P.parts.card)) hkpos)
    have hn_two : Fintype.card V ≤ 2 * P.parts.card * m := by
      have hmone : m + 1 ≤ 2 * m := by omega
      calc
        Fintype.card V ≤ P.parts.card * (m + 1) := hn_partition.le
        _ ≤ P.parts.card * (2 * m) := Nat.mul_le_mul_left _ hmone
        _ = 2 * P.parts.card * m := by ring
    have hsize : Fintype.card V ≤ (2 * M) * X.card := by
      calc
        Fintype.card V ≤ 2 * P.parts.card * m := hn_two
        _ ≤ 2 * M * X.card := by gcongr
        _ = (2 * M) * X.card := rfl
    have hβ1 : β ≤ 1 := by
      dsimp [β]
      have hER : (1 : ℝ) ≤ E := by exact_mod_cast hE
      have : (1 : ℝ) ≤ 1024 * E := by nlinarith
      exact (div_le_one (by positivity)).2 this
    fin_cases colour
    · have hsparse : ∀ i j : Fin r, i ≠ j →
          (G.edgeDensity (U i) (U j) : ℝ) < β := by
        intro i j hij
        have hc := hmono i j hij
        by_contra hg
        by_cases hgc : (Gᶜ.edgeDensity (U i) (U j) : ℝ) < β
        · simp [edgeColour, U, hg, hgc] at hc
        · simp [edgeColour, U, hg, hgc] at hc
      have hedge := sparse_bounded_block_union G U β hβ.le hUne hUupper hsparse
      refine ⟨X, hsize, Or.inl ?_⟩
      have hnum := sparse_numerical_bound hE hrE hmpos hXlower (e :=
        2 * (G.induce (X : Set V)).edgeFinset.card) (by
          simpa [X, β] using hedge)
      simpa [HasSparseSide, Nat.mul_assoc] using hnum
    · have hsparse : ∀ i j : Fin r, i ≠ j →
          (Gᶜ.edgeDensity (U i) (U j) : ℝ) < β := by
        intro i j hij
        have hc := hmono i j hij
        by_contra hgc
        by_cases hg : (G.edgeDensity (U i) (U j) : ℝ) < β
        · simp [edgeColour, U, hg] at hc
        · simp [edgeColour, U, hg, hgc] at hc
      have hedge := sparse_bounded_block_union Gᶜ U β hβ.le hUne hUupper hsparse
      refine ⟨X, hsize, Or.inr ?_⟩
      have hnum := sparse_numerical_bound hE hrE hmpos hXlower (e :=
        2 * (Gᶜ.induce (X : Set V)).edgeFinset.card) (by
          simpa [X, β] using hedge)
      have hedgeeq : ((G.induce (X : Set V))ᶜ).edgeFinset =
          (Gᶜ.induce (X : Set V)).edgeFinset := by
        ext e
        simp only [SimpleGraph.mem_edgeFinset]
        rw [compl_induce_eq_induce_compl]
      rw [hedgeeq]
      simpa [HasSparseSide, Nat.mul_assoc] using hnum
    · have hmiddle : ∀ i j : Fin r, i ≠ j →
          β ≤ G.edgeDensity (U i) (U j) ∧
            β ≤ Gᶜ.edgeDensity (U i) (U j) := by
        intro i j hij
        have hc := hmono i j hij
        constructor
        · apply le_of_not_gt
          intro hg
          simp [edgeColour, U, hg] at hc
        · apply le_of_not_gt
          intro hgc
          by_cases hg : (G.edgeDensity (U i) (U j) : ℝ) < β
          · simp [edgeColour, U, hg] at hc
          · simp [edgeColour, U, hg, hgc] at hc
      let eW : W → Fin h := Fintype.equivFin W
      let embedIndex : W → Fin r := fun w => Fin.castLE hhr (eW w)
      let UH : W → Finset V := fun w => U (embedIndex w)
      have hembedIndex : Function.Injective embedIndex :=
        (Fin.castLE_injective hhr).comp (Fintype.equivFin W).injective
      have hUHne (w : W) : (UH w).Nonempty := hUne (embedIndex w)
      have hUHdis : ∀ {i j : W}, i ≠ j → Disjoint (UH i) (UH j) := by
        intro i j hij
        exact hUdis (hembedIndex.ne hij)
      have hUHunif : ∀ i j : W, i ≠ j → G.IsUniform η (UH i) (UH j) := by
        intro i j hij
        exact hUuniform (embedIndex i) (embedIndex j) (hembedIndex.ne hij)
      have hUHlow : ∀ i j : W, i ≠ j → β ≤ G.edgeDensity (UH i) (UH j) := by
        intro i j hij
        exact (hmiddle (embedIndex i) (embedIndex j) (hembedIndex.ne hij)).1
      have hUHhigh : ∀ i j : W, i ≠ j →
          G.edgeDensity (UH i) (UH j) ≤ 1 - β := by
        intro i j hij
        have hc := (hmiddle (embedIndex i) (embedIndex j) (hembedIndex.ne hij)).2
        have hsum := G.edgeDensity_add_edgeDensity_compl
          (hUHne i) (hUHne j) (hUHdis hij)
        have hsumR : (G.edgeDensity (UH i) (UH j) : ℝ) +
            Gᶜ.edgeDensity (UH i) (UH j) = 1 := by exact_mod_cast hsum
        linarith
      have hq1 : q ≤ 1 := by dsimp [q]; linarith
      have hqβ : q + η ≤ β := by
        dsimp [q] at hηq ⊢
        linarith
      have hinduced : H ⊴ G := induced_copy_of_uniform_middle H G UH η β q
        hUHne hUHdis hUHunif hUHlow hUHhigh hη.le hq hq1 hqβ
        (by simpa [h] using hηembed)
      exact (hfree hinduced).elim
  · have hnsmall : Fintype.card V < N := Nat.lt_of_not_ge hnlarge
    by_cases hVzero : Fintype.card V = 0
    · refine ⟨∅, by simp [hVzero], ?_⟩
      left
      have hbot : G.induce (((∅ : Finset V) : Set V)) = ⊥ := by
        ext x y
        have hxfalse : False := by simpa using x.property
        exact hxfalse.elim
      have hedgeempty : (G.induce (((∅ : Finset V) : Set V))).edgeFinset = ∅ :=
        SimpleGraph.edgeFinset_eq_empty.mpr hbot
      rw [hedgeempty]
      simp
    · have hVpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hVzero
      let v : V := (Fintype.card_pos_iff.mp hVpos).some
      refine ⟨{v}, ?_, ?_⟩
      · simp only [Finset.card_singleton, mul_one]
        exact hnsmall.le.trans (hNM.trans (Nat.le_mul_of_pos_left M (by norm_num)))
      · left
        have hbot : G.induce ((({v} : Finset V) : Set V)) = ⊥ := by
          ext ⟨x, hx⟩ ⟨y, hy⟩
          simp only [SimpleGraph.bot_adj, iff_false]
          intro hxy
          have hxv : x = v := by simpa using hx
          have hyv : y = v := by simpa using hy
          subst x
          subst y
          exact G.loopless.irrefl _ hxy
        have hedgeempty : (G.induce ((({v} : Finset V) : Set V))).edgeFinset = ∅ :=
          SimpleGraph.edgeFinset_eq_empty.mpr hbot
        rw [hedgeempty]
        simp

end RodlTheorem

end Lax54Proofs.RodlTheorem
end

section
/- Source module: Lax54Proofs/MaximumDegreeReduction.lean -/

namespace Lax54Proofs

open Finset
open scoped SimpleGraph
open Lax54.GraphDefinitions

universe u v

/--
Proof of Lemma 4.3. Apply Rödl's theorem with density parameter $4E$, then
apply Lemma 4.2 with $m=\lceil |Z|/2\rceil$. The resulting set loses at most
a factor of two in size and satisfies the required degree bound.
-/
theorem maximum_degree_reduction :
    ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) (E : ℕ),
      0 < E → ∃ D : ℕ, 0 < D ∧
        ∀ {V : Type v} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
          [DecidableRel G.Adj],
          ¬ H ⊴ G → HasLowDegreeSide G E D := by
  intro W _ H E hE
  obtain ⟨D₀, hD₀, hrodl⟩ :=
    Lax54Proofs.RodlTheorem.rodl_theorem H (4 * E) (by positivity)
  refine ⟨2 * D₀, by positivity, ?_⟩
  intro V _ _ G _ hfree
  by_cases hV : Fintype.card V = 0
  · refine ⟨∅, by simp [hV], Or.inl ?_⟩
    intro x
    exact (Finset.notMem_empty x.1 x.2).elim
  obtain ⟨Z, hlarge, hsparse⟩ := hrodl G hfree
  have hZpos : 0 < Z.card := by
    by_contra hz
    have hz0 : Z.card = 0 := by omega
    simp [hz0] at hlarge
    exact hV hlarge
  let m := (Z.card + 1) / 2
  have hmpos : 0 < m := by
    dsimp [m]
    omega
  have hmsize : 2 * m ≤ Z.card + 1 := by
    dsimp [m]
    omega
  have hZle : Z.card ≤ 2 * m := by
    dsimp [m]
    omega
  have horder (X : Finset V) (hXcard : X.card = m) :
      Fintype.card V ≤ (2 * D₀) * X.card := by
    calc
      Fintype.card V ≤ D₀ * Z.card := hlarge
      _ ≤ D₀ * (2 * m) := Nat.mul_le_mul_left D₀ hZle
      _ = (2 * D₀) * X.card := by rw [hXcard]; ring
  rcases hsparse with hsparse | hsparse
  · have hsparse' : (4 * E) * 2 * (G.induce (Z : Set V)).edgeFinset.card ≤
        Z.card * (Z.card - 1) := by
      simpa [← Set.toFinset_card] using hsparse
    obtain ⟨X, hXZ, hXcard, hdegree⟩ :=
      Lax54Proofs.sparse_graph_thinning G Z (4 * E) m
        (by positivity) hmsize hsparse'
    refine ⟨X, horder X hXcard, Or.inl ?_⟩
    intro x
    have hx := hdegree x
    have hx' : 4 * (E * (G.induce (X : Set V)).degree x) ≤
        4 * (m - 1) := by
      simpa [mul_assoc] using hx
    have hle : E * (G.induce (X : Set V)).degree x ≤ m - 1 := by
      omega
    rw [hXcard]
    omega
  · have hsparse' : (4 * E) * 2 * ((G.induce (Z : Set V))ᶜ).edgeFinset.card ≤
        Z.card * (Z.card - 1) := by
      simpa [← Set.toFinset_card] using hsparse
    have hedgeFinset : ((G.induce (Z : Set V))ᶜ).edgeFinset =
        (Gᶜ.induce (Z : Set V)).edgeFinset := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset]
      rw [compl_induce_eq_induce_compl]
    rw [hedgeFinset] at hsparse'
    obtain ⟨X, hXZ, hXcard, hdegree⟩ :=
      Lax54Proofs.sparse_graph_thinning Gᶜ Z (4 * E) m
        (by positivity) hmsize hsparse'
    refine ⟨X, horder X hXcard, Or.inr ?_⟩
    intro x
    have hx := hdegree x
    have hx' : 4 * (E * (Gᶜ.induce (X : Set V)).degree x) ≤
        4 * (m - 1) := by
      simpa [mul_assoc] using hx
    have hle : E * (Gᶜ.induce (X : Set V)).degree x ≤ m - 1 := by
      omega
    rw [hXcard]
    omega

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/KeyCombLemma.lean -/

namespace Lax54Proofs

open Finset
open scoped BigOperators SimpleGraph
open Lax54.GraphDefinitions
open Lax54.BipartiteCombLemma
open Lax54.KeyCombLemma

universe u

namespace KeyComb

variable {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbors of `v` in a specified finite vertex set. -/
def neighborsWithin (X : Finset V) (v : V) : Finset V :=
  X.filter fun x ↦ G.Adj v x

lemma neighborsWithin_card_eq_degree (X : Finset V) {v : V} (hv : v ∈ X) :
    (neighborsWithin G X v).card =
      (G.induce (X : Set V)).degree ⟨v, hv⟩ := by
  classical
  let e : {x : V // x ∈ X} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : ((G.induce (X : Set V)).neighborFinset ⟨v, hv⟩).map e =
      neighborsWithin G X v := by
    ext x
    simp [neighborsWithin, e, and_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  simpa using (congrArg Finset.card heq).symm

/-- A maximum stable set in the subgraph induced by `A`, viewed in `V`. -/
noncomputable def maximumStableIn (A : Finset V) : Finset V :=
  let I : Finset {x : V // x ∈ A} :=
    Classical.choose (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  I.map ⟨Subtype.val, Subtype.val_injective⟩

lemma maximumStableIn_subset (A : Finset V) : maximumStableIn G A ⊆ A := by
  classical
  intro x hx
  obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx
  exact x'.property

lemma maximumStableIn_card (A : Finset V) :
    (maximumStableIn G A).card = (G.induce (A : Set V)).indepNum := by
  classical
  let I : Finset {x : V // x ∈ A} :=
    Classical.choose (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  have hI : (G.induce (A : Set V)).IsNIndepSet
      (G.induce (A : Set V)).indepNum I :=
    Classical.choose_spec (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  simpa [maximumStableIn, I] using hI.card_eq

lemma maximumStableIn_isIndep (A : Finset V) :
    G.IsIndepSet (maximumStableIn G A : Set V) := by
  classical
  let I : Finset {x : V // x ∈ A} :=
    Classical.choose (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  have hI : (G.induce (A : Set V)).IsNIndepSet
      (G.induce (A : Set V)).indepNum I :=
    Classical.choose_spec (G.induce (A : Set V)).exists_isNIndepSet_indepNum
  intro x hx y hy hxy
  change x ∈ maximumStableIn G A at hx
  change y ∈ maximumStableIn G A at hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
  exact hI.isIndepSet hx' hy' (by simpa using hxy)

/--
The finite decomposition constructed in the proof of Lemma 3.1. Each layer
consists of a hub, its neighborhood `A`, a maximum stable set `C ⊆ A`, and
the vertices `D` reached from `C` outside the hub's neighborhood.
-/
structure CriticalPartition (q : ℕ) (X : Finset V) where
  s : ℕ
  hub : Fin s → V
  A : Fin s → Finset V
  C : Fin s → Finset V
  D : Fin s → Finset V
  hub_mem : ∀ i, hub i ∈ X
  A_subset : ∀ i, A i ⊆ X
  A_subset_neighbors : ∀ i, A i ⊆ neighborsWithin G X (hub i)
  C_subset_A : ∀ i, C i ⊆ A i
  D_subset : ∀ i, D i ⊆ X
  hub_injective : Function.Injective hub
  hubs_stable : ∀ {i j}, i ≠ j → ¬G.Adj (hub i) (hub j)
  C_disjoint : ∀ {i j}, i ≠ j → Disjoint (C i) (C j)
  C_stable : ∀ {i j} {x y : V}, x ∈ C i → y ∈ C j → x ≠ y → ¬G.Adj x y
  hub_adj_C : ∀ i, ∀ x ∈ C i, G.Adj (hub i) x
  hub_not_mem_D : ∀ i, hub i ∉ D i
  hub_nonadj_D : ∀ i, ∀ x ∈ D i, ¬G.Adj (hub i) x
  C_D_disjoint : ∀ i, Disjoint (C i) (D i)
  D_covered : ∀ i, ∀ x ∈ D i, ∃ c ∈ C i, G.Adj c x
  C_degree_D : ∀ i, ∀ c ∈ C i,
    ((D i).filter fun x ↦ G.Adj c x).card ≤ (A i).card
  A_power_bound : ∀ i, (A i).card ≤ (G.cliqueNum * (C i).card) ^ q
  card_partition : X.card = s + ∑ i : Fin s, ((A i).card + (D i).card)

/-- The empty vertex set has the empty critical partition. -/
def CriticalPartition.empty (q : ℕ) : CriticalPartition G q ∅ where
  s := 0
  hub := Fin.elim0
  A := Fin.elim0
  C := Fin.elim0
  D := Fin.elim0
  hub_mem := fun i ↦ Fin.elim0 i
  A_subset := fun i ↦ Fin.elim0 i
  A_subset_neighbors := fun i ↦ Fin.elim0 i
  C_subset_A := fun i ↦ Fin.elim0 i
  D_subset := fun i ↦ Fin.elim0 i
  hub_injective := fun i ↦ Fin.elim0 i
  hubs_stable := fun {i} ↦ Fin.elim0 i
  C_disjoint := fun {i} ↦ Fin.elim0 i
  C_stable := fun {i} ↦ Fin.elim0 i
  hub_adj_C := fun i ↦ Fin.elim0 i
  hub_not_mem_D := fun i ↦ Fin.elim0 i
  hub_nonadj_D := fun i ↦ Fin.elim0 i
  C_D_disjoint := fun i ↦ Fin.elim0 i
  D_covered := fun i ↦ Fin.elim0 i
  C_degree_D := fun i ↦ Fin.elim0 i
  A_power_bound := fun i ↦ Fin.elim0 i
  card_partition := by simp

/-- Every vertex set admits the iterative critical decomposition from Section 3. -/
theorem exists_criticalPartition (q : ℕ) (hcritical : IsQCritical q G)
    (X : Finset V) : Nonempty (CriticalPartition G q X) := by
  classical
  apply Finset.strongInduction (p := fun Y : Finset V ↦
    Nonempty (CriticalPartition G q Y))
  intro X ih
  ·
      by_cases hX : X = ∅
      · subst X
        exact ⟨CriticalPartition.empty G q⟩
      have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
      obtain ⟨v, hvX, hvmax⟩ :=
        Finset.exists_max_image X (fun x ↦ (neighborsWithin G X x).card) hXne
      let A : Finset V := neighborsWithin G X v
      let C : Finset V := maximumStableIn G A
      let X' : Finset V := X.filter fun x ↦
        x ≠ v ∧ ¬G.Adj v x ∧ ∀ c ∈ C, ¬G.Adj c x
      let U : Finset V := insert v (A ∪ X')
      let D : Finset V := X \ U
      have hAsub : A ⊆ X := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      have hCsubA : C ⊆ A := maximumStableIn_subset G A
      have hX'sub : X' ⊆ X := by
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      have hvnotA : v ∉ A := by
        intro hv
        exact G.loopless.irrefl v (Finset.mem_filter.mp hv).2
      have hvnotX' : v ∉ X' := by
        simp [X']
      have hAX' : Disjoint A X' := by
        rw [Finset.disjoint_left]
        intro x hxA hxX'
        exact (Finset.mem_filter.mp hxX').2.2.1 (Finset.mem_filter.mp hxA).2
      have hUsub : U ⊆ X := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvX
        · rcases Finset.mem_union.mp hx with hxA | hxX'
          · exact hAsub hxA
          · exact hX'sub hxX'
      have hDsub : D ⊆ X := Finset.sdiff_subset
      have hX'ssubset : X' ⊂ X := by
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hX'sub, fun heq ↦ hvnotX' (heq ▸ hvX)⟩
      let P : CriticalPartition G q X' := Classical.choice (ih X' hX'ssubset)
      have hCindep : G.IsIndepSet (C : Set V) := maximumStableIn_isIndep G A
      have hDnotU {x : V} (hx : x ∈ D) : x ∉ U := (Finset.mem_sdiff.mp hx).2
      have hDnotA {x : V} (hx : x ∈ D) : x ∉ A := by
        intro hxA
        exact hDnotU hx (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_union.mpr (Or.inl hxA))))
      have hDnotv {x : V} (hx : x ∈ D) : x ≠ v := by
        intro h
        subst x
        exact hDnotU hx (Finset.mem_insert_self _ _)
      have hDnotX' {x : V} (hx : x ∈ D) : x ∉ X' := by
        intro hxX'
        exact hDnotU hx (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_union.mpr (Or.inr hxX'))))
      have hDnonadj {x : V} (hx : x ∈ D) : ¬G.Adj v x := by
        intro hvx
        exact hDnotA hx (Finset.mem_filter.mpr ⟨hDsub hx, hvx⟩)
      have hDcovered {x : V} (hx : x ∈ D) : ∃ c ∈ C, G.Adj c x := by
        by_contra hn
        have hnone : ∀ c ∈ C, ¬G.Adj c x := by
          intro c hc hcx
          exact hn ⟨c, hc, hcx⟩
        exact hDnotX' hx (Finset.mem_filter.mpr
          ⟨hDsub hx, hDnotv hx, hDnonadj hx, hnone⟩)
      have hCD : Disjoint C D := by
        exact Finset.disjoint_left.mpr fun x hxC hxD ↦
          hDnotA hxD (hCsubA hxC)
      have hAproper : A.card < Fintype.card V := by
        rw [← Finset.card_univ]
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨hAsub.trans (Finset.subset_univ _), fun heq ↦ hvnotA (heq ▸ Finset.mem_univ v)⟩
      have hApower : A.card ≤ (G.cliqueNum * C.card) ^ q := by
        have hcriticalA := hcritical.2 A hAproper
        have hclique := cliqueNum_induce_finset_le G A
        calc
          A.card ≤ kappa (G.induce (A : Set V)) ^ q := hcriticalA
          _ = ((G.induce (A : Set V)).cliqueNum * C.card) ^ q := by
            rw [maximumStableIn_card (G := G) A]
            rfl
          _ ≤ (G.cliqueNum * C.card) ^ q :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right C.card hclique) q
      have hCdegree : ∀ c ∈ C,
          (D.filter fun x ↦ G.Adj c x).card ≤ A.card := by
        intro c hcC
        have hcX : c ∈ X := hAsub (hCsubA hcC)
        have hsubset : D.filter (fun x ↦ G.Adj c x) ⊆ neighborsWithin G X c := by
          intro x hx
          exact Finset.mem_filter.mpr
            ⟨hDsub (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
        calc
          (D.filter fun x ↦ G.Adj c x).card ≤ (neighborsWithin G X c).card :=
            Finset.card_le_card hsubset
          _ ≤ (neighborsWithin G X v).card := hvmax c hcX
          _ = A.card := rfl
      have hUcard : U.card = 1 + A.card + X'.card := by
        have hvnotUnion : v ∉ A ∪ X' := by simp [hvnotA, hvnotX']
        calc
          U.card = (A ∪ X').card + 1 := by
            simpa [U, hvnotUnion] using Finset.card_insert_of_not_mem hvnotUnion
          _ = (A.card + X'.card) + 1 := by
            rw [Finset.card_union_of_disjoint hAX']
          _ = 1 + A.card + X'.card := by omega
      have hDcard : X.card = 1 + A.card + D.card + X'.card := by
        have hpart := Finset.card_sdiff_add_card_eq_card hUsub
        change D.card + U.card = X.card at hpart
        omega
      let hub : Fin (P.s + 1) → V := Fin.cons v P.hub
      let Afun : Fin (P.s + 1) → Finset V := Fin.cons A P.A
      let Cfun : Fin (P.s + 1) → Finset V := Fin.cons C P.C
      let Dfun : Fin (P.s + 1) → Finset V := Fin.cons D P.D
      refine ⟨{
        s := P.s + 1
        hub := hub
        A := Afun
        C := Cfun
        D := Dfun
        hub_mem := ?_
        A_subset := ?_
        A_subset_neighbors := ?_
        C_subset_A := ?_
        D_subset := ?_
        hub_injective := ?_
        hubs_stable := ?_
        C_disjoint := ?_
        C_stable := ?_
        hub_adj_C := ?_
        hub_not_mem_D := ?_
        hub_nonadj_D := ?_
        C_D_disjoint := ?_
        D_covered := ?_
        C_degree_D := ?_
        A_power_bound := ?_
        card_partition := ?_ }⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [hub] using hvX
        · exact hX'sub (by simpa [hub] using P.hub_mem j)
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hAsub
        · exact (P.A_subset j).trans hX'sub
      · intro i
        cases i using Fin.cases with
        | zero =>
            intro x hx
            simpa [Afun, A, hub] using hx
        | succ j =>
            intro x hx
            have hx' := P.A_subset_neighbors j hx
            exact Finset.mem_filter.mpr
              ⟨hX'sub (Finset.mem_filter.mp hx').1,
                (Finset.mem_filter.mp hx').2⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hCsubA
        · exact P.C_subset_A j
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hDsub
        · exact (P.D_subset j).trans hX'sub
      · intro i j heq
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j =>
                exfalso
                have hvj : v = P.hub j := by simpa [hub] using heq
                exact hvnotX' (hvj ▸ P.hub_mem j)
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                exfalso
                have hiv : P.hub i = v := by simpa [hub] using heq
                exact hvnotX' (hiv ▸ P.hub_mem i)
            | succ j =>
                exact congrArg Fin.succ (P.hub_injective (by simpa [hub] using heq))
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j =>
                simpa [hub] using (Finset.mem_filter.mp (P.hub_mem j)).2.2.1
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                simpa [hub, G.adj_comm] using
                  (Finset.mem_filter.mp (P.hub_mem i)).2.2.1
            | succ j =>
                exact P.hubs_stable (fun h ↦ hij (congrArg Fin.succ h))
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j =>
                simpa [Cfun] using
                  hAX'.mono hCsubA (P.C_subset_A j |>.trans (P.A_subset j))
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                simpa [Cfun] using
                  (hAX'.mono hCsubA (P.C_subset_A i |>.trans (P.A_subset i))).symm
            | succ j =>
                exact P.C_disjoint (fun h ↦ hij (congrArg Fin.succ h))
      · intro i j x y hx hy hxy
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero =>
                exact hCindep (by simpa [Cfun] using hx)
                  (by simpa [Cfun] using hy) hxy
            | succ j =>
                have hy' : y ∈ P.C j := by simpa [Cfun] using hy
                have hx' : x ∈ C := by simpa [Cfun] using hx
                exact (Finset.mem_filter.mp
                  ((P.C_subset_A j |>.trans (P.A_subset j)) hy')).2.2.2 x hx'
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                have hx' : x ∈ P.C i := by simpa [Cfun] using hx
                have hy' : y ∈ C := by simpa [Cfun] using hy
                simpa [G.adj_comm] using
                  (Finset.mem_filter.mp
                    ((P.C_subset_A i |>.trans (P.A_subset i)) hx')).2.2.2 y hy'
            | succ j =>
                exact P.C_stable (by simpa [Cfun] using hx)
                  (by simpa [Cfun] using hy) hxy
      · intro i x hx
        cases i using Fin.cases with
        | zero => exact (Finset.mem_filter.mp (hCsubA (by simpa [Cfun] using hx))).2
        | succ j => exact P.hub_adj_C j x (by simpa [Cfun] using hx)
      · intro i
        cases i using Fin.cases with
        | zero => exact fun hx ↦ hDnotv hx rfl
        | succ j => exact P.hub_not_mem_D j
      · intro i x hx
        cases i using Fin.cases with
        | zero => exact hDnonadj (by simpa [Dfun] using hx)
        | succ j => exact P.hub_nonadj_D j x (by simpa [Dfun] using hx)
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hCD
        · exact P.C_D_disjoint j
      · intro i x hx
        cases i using Fin.cases with
        | zero => exact hDcovered (by simpa [Dfun] using hx)
        | succ j => exact P.D_covered j x (by simpa [Dfun] using hx)
      · intro i c hc
        cases i using Fin.cases with
        | zero =>
            simpa [Cfun, Dfun, Afun] using hCdegree c (by simpa [Cfun] using hc)
        | succ j =>
            simpa [Cfun, Dfun, Afun] using
              P.C_degree_D j c (by simpa [Cfun] using hc)
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hApower
        · exact P.A_power_bound j
      · rw [hDcard, P.card_partition]
        simp [Afun, Dfun, Fin.sum_univ_succ]
        omega

/-- The hubs form a stable set, so there are at most `α(G)` layers. -/
lemma CriticalPartition.s_le_indepNum {q : ℕ} {X : Finset V}
    (P : CriticalPartition G q X) : P.s ≤ G.indepNum := by
  classical
  let H : Finset V := Finset.univ.map ⟨P.hub, P.hub_injective⟩
  have hH : G.IsIndepSet (H : Set V) := by
    intro x hx y hy hxy
    change x ∈ H at hx
    change y ∈ H at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    exact P.hubs_stable (fun h ↦ hxy (congrArg P.hub h))
  calc
    P.s = H.card := by simp [H]
    _ ≤ G.indepNum := hH.card_le_indepNum

/-- The stable sets chosen in all layers have total size at most `α(G)`. -/
lemma CriticalPartition.sum_C_le_indepNum {q : ℕ} {X : Finset V}
    (P : CriticalPartition G q X) :
    ∑ i : Fin P.s, (P.C i).card ≤ G.indepNum := by
  classical
  let U : Finset V := Finset.univ.biUnion P.C
  have hpair : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin P.s)) : Set (Fin P.s)) P.C := by
    intro i _ j _ hij
    exact P.C_disjoint hij
  have hU : G.IsIndepSet (U : Set V) := by
    intro x hx y hy hxy
    change x ∈ U at hx
    change y ∈ U at hy
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, -, hyj⟩ := Finset.mem_biUnion.mp hy
    exact P.C_stable hxi hyj hxy
  calc
    ∑ i : Fin P.s, (P.C i).card = U.card := by
      symm
      simpa [U] using Finset.card_biUnion hpair
    _ ≤ G.indepNum := hU.card_le_indepNum

/-- Taking `q`th roots in the critical bounds and summing over the layers. -/
lemma CriticalPartition.sum_A_rpow_le_kappa {q : ℕ} {X : Finset V}
    (hq : q ≠ 0) (P : CriticalPartition G q X) :
    ∑ i : Fin P.s, ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹) ≤ (kappa G : ℝ) := by
  have hone (i : Fin P.s) :
      ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹) ≤
        (G.cliqueNum : ℝ) * (P.C i).card := by
    have hcast : ((P.A i).card : ℝ) ≤
        (((G.cliqueNum * (P.C i).card) ^ q : ℕ) : ℝ) := by
      exact_mod_cast P.A_power_bound i
    calc
      ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹) ≤
          ((((G.cliqueNum * (P.C i).card) ^ q : ℕ) : ℝ)) ^ ((q : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hcast (by positivity)
      _ = ((G.cliqueNum * (P.C i).card : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.pow_rpow_inv_natCast (by positivity) hq]
      _ = (G.cliqueNum : ℝ) * (P.C i).card := by norm_cast
  calc
    ∑ i : Fin P.s, ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹) ≤
        ∑ i : Fin P.s, (G.cliqueNum : ℝ) * (P.C i).card :=
      Finset.sum_le_sum fun i _ ↦ hone i
    _ = (G.cliqueNum : ℝ) * ∑ i : Fin P.s, ((P.C i).card : ℝ) := by
      rw [Finset.mul_sum]
    _ = (G.cliqueNum : ℝ) * (∑ i : Fin P.s, (P.C i).card : ℕ) := by
      norm_cast
    _ ≤ (G.cliqueNum : ℝ) * G.indepNum := by
      gcongr
      exact_mod_cast P.sum_C_le_indepNum G
    _ = (kappa G : ℝ) := by norm_cast

/-- The integral ceiling used as `Γ` in the bipartite lemma. -/
def gammaParameter (E x : ℕ) : ℕ :=
  (E * x) ⌈/⌉ keyCombConstant

lemma keyCombConstant_pos : 0 < keyCombConstant := by
  norm_num [keyCombConstant]

lemma gammaParameter_pos {E x : ℕ} (hE : 0 < E) (hx : 0 < x) :
    0 < gammaParameter E x := by
  have hK := keyCombConstant_pos
  have hle : E * x ≤ keyCombConstant * gammaParameter E x := by
    unfold gammaParameter
    exact (ceilDiv_le_iff_le_mul hK).mp le_rfl
  by_contra h
  have : gammaParameter E x = 0 := Nat.eq_zero_of_not_pos h
  rw [this] at hle
  have hzero : E * x = 0 := by simpa using hle
  exact (Nat.mul_pos hE hx).ne' hzero

lemma le_mul_gammaParameter (E x : ℕ) :
    E * x ≤ keyCombConstant * gammaParameter E x := by
  have hK := keyCombConstant_pos
  unfold gammaParameter
  exact (ceilDiv_le_iff_le_mul hK).mp le_rfl

lemma mul_gammaParameter_le_two_mul {E x : ℕ}
    (hK_E : keyCombConstant ≤ E) (hx : 0 < x) :
    keyCombConstant * gammaParameter E x ≤ 2 * E * x := by
  have hK := keyCombConstant_pos
  have hKa : keyCombConstant ≤ E * x := by
    exact hK_E.trans (Nat.le_mul_of_pos_right E hx)
  have hceil : gammaParameter E x ≤ E * x / keyCombConstant + 1 := by
    unfold gammaParameter
    rw [Nat.ceilDiv_eq_add_pred_div]
    calc
      (E * x + keyCombConstant - 1) / keyCombConstant ≤
          (E * x + keyCombConstant) / keyCombConstant :=
        Nat.div_le_div_right (Nat.sub_le _ _)
      _ = E * x / keyCombConstant + 1 := by
        simpa [add_comm] using Nat.add_mul_div_left (E * x) 1 hK
  calc
    keyCombConstant * gammaParameter E x ≤
        keyCombConstant * (E * x / keyCombConstant + 1) :=
      Nat.mul_le_mul_left _ hceil
    _ = keyCombConstant * (E * x / keyCombConstant) + keyCombConstant := by ring
    _ ≤ E * x + keyCombConstant :=
      Nat.add_le_add_right (Nat.mul_div_le _ _) _
    _ ≤ 2 * E * x := by
      calc
        E * x + keyCombConstant ≤ E * x + E * x :=
          Nat.add_le_add_left hKa _
        _ = 2 * E * x := by ring

/-- A comb returned in one layer, equipped with that layer's stable teeth and hub. -/
def CriticalPartition.stableHubCombOfBetween {q : ℕ} {X : Finset V}
    (P : CriticalPartition G q X) (i : Fin P.s) {t : ℕ}
    (Cmb : CombBetween G (P.C i) (P.D i) t) : StableHubComb G t where
  tooth := Cmb.tooth
  block := Cmb.block
  hub := P.hub i
  tooth_injective := Cmb.tooth_injective
  blocks_disjoint := Cmb.blocks_disjoint
  tooth_not_mem j k hx :=
    Finset.disjoint_left.mp (P.C_D_disjoint i) (Cmb.tooth_mem j)
      (Cmb.block_subset k hx)
  hub_not_mem j hx := P.hub_not_mem_D i (Cmb.block_subset j hx)
  tooth_adj_block := Cmb.tooth_adj_block
  tooth_nonadj_other := Cmb.tooth_nonadj_other
  teeth_stable hij := P.C_stable (Cmb.tooth_mem _) (Cmb.tooth_mem _)
    (Cmb.tooth_injective.ne hij)
  hub_adj_tooth j := P.hub_adj_C i _ (Cmb.tooth_mem j)
  hub_nonadj_block j x hx := P.hub_nonadj_D i x (Cmb.block_subset j hx)

/-- Disjoint comb blocks imply the required lower bound on the number of teeth. -/
lemma teeth_large_of_blocks {q : ℕ} {X : Finset V}
    (P : CriticalPartition G q X) (i : Fin P.s) {E t : ℕ}
    (hxpos : 0 < X.card) (ht : 0 < t)
    (Cmb : CombBetween G (P.C i) (P.D i) t)
    (hblocks : ∀ j : Fin t,
      gammaParameter E X.card ≤ t ^ 2 * (Cmb.block j).card) :
    E ≤ keyCombConstant * t := by
  have hblocksum : ∑ j : Fin t, (Cmb.block j).card ≤ X.card := by
    let U : Finset V := Finset.univ.biUnion Cmb.block
    have hpair : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)) Cmb.block := by
      intro a _ b _ hab
      exact Cmb.blocks_disjoint hab
    have hUsub : U ⊆ X := by
      intro x hx
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      exact P.D_subset i (Cmb.block_subset j hxj)
    calc
      ∑ j : Fin t, (Cmb.block j).card = U.card := by
        symm
        simpa [U] using Finset.card_biUnion hpair
      _ ≤ X.card := Finset.card_le_card hUsub
  have hsum : t * gammaParameter E X.card ≤
      t ^ 2 * ∑ j : Fin t, (Cmb.block j).card := by
    calc
      t * gammaParameter E X.card =
          ∑ _j : Fin t, gammaParameter E X.card := by simp
      _ ≤ ∑ j : Fin t, t ^ 2 * (Cmb.block j).card :=
        Finset.sum_le_sum fun j _ ↦ hblocks j
      _ = t ^ 2 * ∑ j : Fin t, (Cmb.block j).card := by
        rw [Finset.mul_sum]
  have hmain : t * (E * X.card) ≤ t ^ 2 * (keyCombConstant * X.card) := by
    calc
      t * (E * X.card) ≤
          t * (keyCombConstant * gammaParameter E X.card) :=
        Nat.mul_le_mul_left t (le_mul_gammaParameter E X.card)
      _ = keyCombConstant *
          (t * gammaParameter E X.card) := by ring
      _ ≤ keyCombConstant *
          (t ^ 2 * ∑ j : Fin t, (Cmb.block j).card) :=
        Nat.mul_le_mul_left keyCombConstant hsum
      _ ≤ keyCombConstant * (t ^ 2 * X.card) :=
        Nat.mul_le_mul_left keyCombConstant
          (Nat.mul_le_mul_left (t ^ 2) hblocksum)
      _ = t ^ 2 * (keyCombConstant * X.card) := by ring
  have hcancelX : t * E ≤ t ^ 2 * keyCombConstant := by
    apply Nat.le_of_mul_le_mul_right (c := X.card) (hc := hxpos)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmain
  apply Nat.le_of_mul_le_mul_left (c := t) (hc := ht)
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hcancelX

/-- Normalize the critical layer bounds by the size of `X`. -/
lemma CriticalPartition.sum_normalized_A_rpow_le {q D : ℕ} {X : Finset V}
    (hq : 0 < q) (P : CriticalPartition G q X)
    (hcritical : IsQCritical q G) (hX : 0 < X.card)
    (hdense : Fintype.card V ≤ D * X.card) :
    ∑ i : Fin P.s,
        (((P.A i).card : ℝ) / X.card) ^ ((q : ℝ)⁻¹) ≤
      (D : ℝ) ^ ((q : ℝ)⁻¹) := by
  have hsum : ∑ i : Fin P.s, ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹) ≤
      (kappa G : ℝ) := P.sum_A_rpow_le_kappa G hq.ne'
  have hXrpos : 0 < (X.card : ℝ) ^ ((q : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hnormalized :
      ∑ i : Fin P.s,
          (((P.A i).card : ℝ) / X.card) ^ ((q : ℝ)⁻¹) =
        (∑ i : Fin P.s, ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹)) /
          (X.card : ℝ) ^ ((q : ℝ)⁻¹) := by
    simp_rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    simpa using (Finset.sum_div
      (s := (Finset.univ : Finset (Fin P.s)))
      (f := fun i ↦ ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹))
      (a := (X.card : ℝ) ^ ((q : ℝ)⁻¹))).symm
  rw [hnormalized]
  apply (div_le_iff₀ hXrpos).mpr
  calc
    ∑ i : Fin P.s, ((P.A i).card : ℝ) ^ ((q : ℝ)⁻¹) ≤
        (kappa G : ℝ) := hsum
    _ ≤ (Fintype.card V : ℝ) ^ ((q : ℝ)⁻¹) := by
      have hpow : ((kappa G : ℝ) ^ q) < Fintype.card V := by
        exact_mod_cast hcritical.1
      calc
        (kappa G : ℝ) = ((kappa G : ℝ) ^ q) ^ ((q : ℝ)⁻¹) := by
          rw [Real.pow_rpow_inv_natCast (by positivity) hq.ne']
        _ ≤ (Fintype.card V : ℝ) ^ ((q : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hpow.le (by positivity)
    _ ≤ ((D * X.card : ℕ) : ℝ) ^ ((q : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdense) (by positivity)
    _ = (D : ℝ) ^ ((q : ℝ)⁻¹) *
        (X.card : ℝ) ^ ((q : ℝ)⁻¹) := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

/-- Elementary interpolation between the `1/q` moment and a larger moment. -/
lemma sum_rpow_le_of_le {ι : Type*} [Fintype ι]
    (f : ι → ℝ) {q : ℕ} (hq : 2 ≤ q) {M B : ℝ}
    (hM : 0 < M) (hf0 : ∀ i, 0 ≤ f i) (hfM : ∀ i, f i ≤ M)
    (hsum : ∑ i, f i ^ ((q : ℝ)⁻¹) ≤ B)
    {r : ℝ} (hr : (q : ℝ)⁻¹ ≤ r) :
    ∑ i, f i ^ r ≤ M ^ (r - (q : ℝ)⁻¹) * B := by
  have hexp : 0 ≤ r - (q : ℝ)⁻¹ := sub_nonneg.mpr hr
  have hqinvpos : 0 < (q : ℝ)⁻¹ := by positivity
  have hrpos : 0 < r := hqinvpos.trans_le hr
  calc
    ∑ i, f i ^ r = ∑ i, f i ^ ((q : ℝ)⁻¹) *
        f i ^ (r - (q : ℝ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hfi : f i = 0
      · rw [hfi, Real.zero_rpow hrpos.ne', Real.zero_rpow hqinvpos.ne']
        simp
      · rw [← Real.rpow_add (lt_of_le_of_ne (hf0 i) (Ne.symm hfi))]
        congr 1
        ring
    _ ≤ ∑ i, f i ^ ((q : ℝ)⁻¹) * M ^ (r - (q : ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hf0 i) (hfM i) hexp)
        (Real.rpow_nonneg (hf0 i) _)
    _ = M ^ (r - (q : ℝ)⁻¹) * ∑ i, f i ^ ((q : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ M ^ (r - (q : ℝ)⁻¹) * B := by
      gcongr

/-- A power-of-two bound for the root that occurs in Section 3. -/
lemma product_root_le_two {q E D : ℕ} (hq : 0 < q)
    (hED : E * D ≤ 2 ^ q) :
    (((E : ℝ) * D) ^ (q : ℝ)⁻¹ ≤ 2) := by
  have hcast : (E : ℝ) * D ≤ (2 : ℝ) ^ q := by
    exact_mod_cast hED
  calc
    ((E : ℝ) * D) ^ (q : ℝ)⁻¹ ≤
        ((2 : ℝ) ^ q) ^ (q : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = 2 := Real.pow_rpow_inv_natCast (by positivity) hq.ne'

/-- Algebraic cancellation in the estimate for the `A_i` layers. -/
lemma inv_rpow_factor_one {q : ℕ} {E D : ℝ}
    (hE : 0 < E) (hD : 0 < D) :
    E⁻¹ ^ (1 - (q : ℝ)⁻¹) * D ^ (q : ℝ)⁻¹ =
      (E * D) ^ (q : ℝ)⁻¹ / E := by
  rw [Real.inv_rpow hE.le, ← Real.rpow_neg hE.le]
  rw [show -(1 - (q : ℝ)⁻¹) = (q : ℝ)⁻¹ - 1 by ring]
  rw [Real.rpow_sub hE, Real.mul_rpow hE.le hD.le, Real.rpow_one]
  ring

/-- Algebraic cancellation in the square-root estimate for the `D_i` layers. -/
lemma sqrt_inv_rpow_factor {q : ℕ} {E D K : ℝ}
    (hE : 0 < E) (hD : 0 < D) (hK : 0 < K) :
    √(2 * E / K) *
        (E⁻¹ ^ ((1 / 2 : ℝ) - (q : ℝ)⁻¹) * D ^ (q : ℝ)⁻¹) =
      √(2 / K) * (E * D) ^ (q : ℝ)⁻¹ := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [Real.div_rpow (by positivity : 0 ≤ (2 : ℝ) * E) hK.le]
  rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)) hE.le]
  rw [Real.inv_rpow hE.le, ← Real.rpow_neg hE.le]
  rw [show -((1 / 2 : ℝ) - (q : ℝ)⁻¹) =
      (q : ℝ)⁻¹ - (1 / 2 : ℝ) by ring]
  rw [Real.mul_rpow hE.le hD.le]
  rw [Real.div_rpow (by positivity : 0 ≤ (2 : ℝ)) hK.le]
  have hcombine : E ^ (1 / 2 : ℝ) *
      E ^ ((q : ℝ)⁻¹ - (1 / 2 : ℝ)) = E ^ (q : ℝ)⁻¹ := by
    rw [← Real.rpow_add hE]
    congr 1
    ring
  calc
    (2 ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) / K ^ (1 / 2 : ℝ)) *
          (E ^ ((q : ℝ)⁻¹ - (1 / 2 : ℝ)) * D ^ (q : ℝ)⁻¹) =
        (2 ^ (1 / 2 : ℝ) / K ^ (1 / 2 : ℝ)) *
          ((E ^ (1 / 2 : ℝ) * E ^ ((q : ℝ)⁻¹ - (1 / 2 : ℝ))) *
            D ^ (q : ℝ)⁻¹) := by ring
    _ = (2 ^ (1 / 2 : ℝ) / K ^ (1 / 2 : ℝ)) *
          (E ^ (q : ℝ)⁻¹ * D ^ (q : ℝ)⁻¹) := by rw [hcombine]

/-- The cleared-square alternative, normalized by `|X|`. -/
lemma normalized_small_side {d gamma a E X K : ℕ}
    (hX : 0 < X) (hK : 0 < K)
    (hsmall : d ^ 2 ≤ 128 ^ 2 * gamma * a)
    (hgamma : K * gamma ≤ 2 * E * X) :
    (d : ℝ) / X ≤
      128 * √((2 * (E : ℝ) / K) * ((a : ℝ) / X)) := by
  have hcombined : K * d ^ 2 ≤ 128 ^ 2 * (2 * E * X) * a := by
    calc
      K * d ^ 2 ≤ K * (128 ^ 2 * gamma * a) := Nat.mul_le_mul_left K hsmall
      _ = 128 ^ 2 * (K * gamma) * a := by ring
      _ ≤ 128 ^ 2 * (2 * E * X) * a := by gcongr
  have hcombinedR : (K : ℝ) * (d : ℝ) ^ 2 ≤
      128 ^ 2 * (2 * (E : ℝ) * X) * a := by
    exact_mod_cast hcombined
  have hz : 0 ≤ (2 * (E : ℝ) / K) * ((a : ℝ) / X) := by positivity
  have hsq : ((d : ℝ) / X) ^ 2 ≤
      128 ^ 2 * ((2 * (E : ℝ) / K) * ((a : ℝ) / X)) := by
    field_simp
    nlinarith
  have hsqrt := Real.sq_sqrt hz
  have hleft : 0 ≤ (d : ℝ) / X := by positivity
  have hright : 0 ≤
      128 * √((2 * (E : ℝ) / K) * ((a : ℝ) / X)) := by positivity
  rw [← sq_le_sq₀ hleft hright]
  nlinarith

/-- A critical finite graph with positive exponent has `κ(G) ≥ 2`. -/
lemma two_le_kappa_of_critical {q : ℕ} (hq : 0 < q)
    (hcritical : IsQCritical q G) : 2 ≤ kappa G := by
  have hVpos : 0 < Fintype.card V := Nat.zero_lt_of_lt hcritical.1
  let v : V := Classical.choice (Fintype.card_pos_iff.mp hVpos)
  have hclique : 1 ≤ G.cliqueNum := by
    have hs : G.IsClique ({v} : Finset V) := by simp
    simpa using hs.card_le_cliqueNum
  have hindep : 1 ≤ G.indepNum := by
    have hs : G.IsIndepSet ({v} : Finset V) := by simp
    simpa using hs.card_le_indepNum
  have hkappa : 1 ≤ kappa G := by
    simpa [kappa] using Nat.mul_le_mul hclique hindep
  have hVtwo : 1 < Fintype.card V := by
    have hpow : 1 ≤ kappa G ^ q := Nat.one_le_pow q _ hkappa
    exact lt_of_le_of_lt hpow hcritical.1
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hVtwo
  by_cases hadj : G.Adj a b
  · have hpair : G.IsClique ({a, b} : Finset V) := by
      simpa [SimpleGraph.isClique_pair, hab] using hadj
    have htwo : 2 ≤ G.cliqueNum := by
      simpa [Finset.card_pair hab] using hpair.card_le_cliqueNum
    simpa [kappa] using Nat.mul_le_mul htwo hindep
  · have hpair : G.IsIndepSet ({a, b} : Finset V) := by
      intro x hx y hy hxy hxyadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hadj hxyadj
      · exact hadj (G.adj_comm _ _ |>.mp hxyadj)
      · exact hxy rfl
    have htwo : 2 ≤ G.indepNum := by
      simpa [Finset.card_pair hab] using hpair.card_le_indepNum
    simpa [kappa] using Nat.mul_le_mul hclique htwo

/-- The stable hubs occupy less than one eighth of `X` for the chosen exponent. -/
lemma CriticalPartition.eight_mul_s_lt {q D : ℕ} {X : Finset V}
    (hq : 1 ≤ q) (P : CriticalPartition G q X)
    (hcritical : IsQCritical q G) (hD : 0 < D)
    (hdense : Fintype.card V ≤ D * X.card)
    (hpow : 16 * D ≤ 2 ^ q) : 8 * P.s < X.card := by
  have hkappa : 2 ≤ kappa G := two_le_kappa_of_critical G (by omega) hcritical
  have hclique : 1 ≤ G.cliqueNum := by
    rw [kappa] at hkappa
    by_contra h
    have : G.cliqueNum = 0 := by omega
    simp [this] at hkappa
  have hsK : P.s ≤ kappa G := by
    calc
      P.s ≤ G.indepNum := P.s_le_indepNum G
      _ = 1 * G.indepNum := by simp
      _ ≤ G.cliqueNum * G.indepNum := Nat.mul_le_mul_right _ hclique
      _ = kappa G := rfl
  have hqsplit : q - 1 + 1 = q := by omega
  have hpowK : kappa G * 2 ^ (q - 1) ≤ kappa G ^ q := by
    calc
      kappa G * 2 ^ (q - 1) ≤ kappa G * kappa G ^ (q - 1) := by
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkappa (q - 1))
      _ = kappa G ^ ((q - 1) + 1) := by rw [pow_succ']
      _ = kappa G ^ q := by rw [hqsplit]
  have hhalf : 8 * D ≤ 2 ^ (q - 1) := by
    have hrewrite : 2 ^ q = 2 * 2 ^ (q - 1) := by
      conv_lhs => rw [← hqsplit]
      rw [pow_succ']
    rw [hrewrite] at hpow
    omega
  have hmul : D * (8 * P.s) < D * X.card := by
    calc
      D * (8 * P.s) = P.s * (8 * D) := by ring
      _ ≤ P.s * 2 ^ (q - 1) := Nat.mul_le_mul_left P.s hhalf
      _ ≤ kappa G * 2 ^ (q - 1) := Nat.mul_le_mul_right _ hsK
      _ ≤ kappa G ^ q := hpowK
      _ < Fintype.card V := hcritical.1
      _ ≤ D * X.card := hdense
  exact Nat.lt_of_mul_lt_mul_left hmul

end KeyComb

open KeyComb

/--
Proof of Lemma 3.1. Decompose the prescribed vertex set into the critical
layers used in the paper and apply the $d=1/2$ bipartite comb lemma to each
layer. If no layer yields a comb, normalized estimates for the hubs, their
neighborhoods, and the covered residual sets contradict the partition
identity.
-/
theorem key_comb_lemma :
    ∀ E D Q : ℕ, keySparsityThreshold ≤ E → 0 < D →
      ∃ q : ℕ, 3 ≤ q ∧ Q ≤ q ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V),
          IsQCritical q G →
          Fintype.card V ≤ D * X.card →
          (∀ x : {v : V // v ∈ X},
            E * (G.induce (X : Set V)).degree x < X.card) →
          ∃ (t : ℕ) (C : StableHubComb G t),
            E ≤ keyCombConstant * t ∧
              ∀ i : Fin t,
                E * X.card ≤ keyCombConstant * t ^ 2 * (C.block i).card := by
  intro E D Q hEthresh hD
  let N := max (E * D) (16 * D)
  obtain ⟨q₀, hq₀⟩ :=
    pow_unbounded_of_one_lt N (by norm_num : (1 : ℕ) < 2)
  let q := max (max 3 Q) q₀
  have hq₀q : q₀ ≤ q := le_max_right _ _
  have hNpow : N ≤ 2 ^ q := by
    exact hq₀.le.trans (Nat.pow_le_pow_right (by omega) hq₀q)
  have hEDpow : E * D ≤ 2 ^ q := (le_max_left _ _).trans hNpow
  have hDpow : 16 * D ≤ 2 ^ q := (le_max_right _ _).trans hNpow
  have hq3 : 3 ≤ q := le_max_left 3 Q |>.trans (le_max_left _ _)
  have hQq : Q ≤ q := le_max_right 3 Q |>.trans (le_max_left _ _)
  refine ⟨q, hq3, hQq, ?_⟩
  intro V _ _ G _ X hcritical hdense hdegree
  have hX : 0 < X.card := by
    have hV : 0 < Fintype.card V := Nat.zero_lt_of_lt hcritical.1
    by_contra hn
    have hx0 : X.card = 0 := Nat.eq_zero_of_not_pos hn
    rw [hx0] at hdense
    simp at hdense
    omega
  let P : CriticalPartition G q X :=
    Classical.choice (exists_criticalPartition G q hcritical X)
  have hGamma : 0 < gammaParameter E X.card := by
    apply gammaParameter_pos
    · have : 0 < keySparsityThreshold := by
        norm_num [keySparsityThreshold, keyCombConstant]
      omega
    · exact hX
  by_cases hcomb : ∃ i : Fin P.s, ∃ (t : ℕ)
      (Cmb : CombBetween G (P.C i) (P.D i) t),
      0 < t ∧ ∀ j : Fin t,
        gammaParameter E X.card ≤ t ^ 2 * (Cmb.block j).card
  · obtain ⟨i, t, Cmb, ht, hblocks⟩ := hcomb
    let C : StableHubComb G t := P.stableHubCombOfBetween G i Cmb
    refine ⟨t, C, teeth_large_of_blocks G P i hX ht Cmb hblocks, ?_⟩
    intro j
    calc
      E * X.card ≤ keyCombConstant * gammaParameter E X.card :=
        le_mul_gammaParameter E X.card
      _ ≤ keyCombConstant * (t ^ 2 * (Cmb.block j).card) :=
        Nat.mul_le_mul_left _ (hblocks j)
      _ = keyCombConstant * t ^ 2 * (C.block j).card := by
        simp [C, CriticalPartition.stableHubCombOfBetween]
        ring
  have hsmall : ∀ i : Fin P.s,
      (P.D i).card ^ 2 ≤
        128 ^ 2 * gammaParameter E X.card * (P.A i).card := by
    intro i
    rcases Lax54Proofs.bipartite_comb_lemma G (P.C i) (P.D i)
        (gammaParameter E X.card) (P.A i).card
        (P.C_D_disjoint i) hGamma (P.D_covered i) (P.C_degree_D i) with
      h | h
    · exact (hcomb ⟨i, h⟩).elim
    · exact h
  have hE : 0 < E := by
    have : 0 < keySparsityThreshold := by
      norm_num [keySparsityThreshold, keyCombConstant]
    omega
  have hKleE : keyCombConstant ≤ E := by
    exact (by norm_num [keySparsityThreshold, keyCombConstant] :
      keyCombConstant ≤ keySparsityThreshold) |>.trans hEthresh
  have hE16 : 16 ≤ E := by
    exact (by norm_num [keySparsityThreshold, keyCombConstant] :
      16 ≤ keySparsityThreshold) |>.trans hEthresh
  let f : Fin P.s → ℝ := fun i ↦ ((P.A i).card : ℝ) / X.card
  have hf0 : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    positivity
  have hfM : ∀ i, f i ≤ (E : ℝ)⁻¹ := by
    intro i
    have hAcard : (P.A i).card ≤
        (neighborsWithin G X (P.hub i)).card :=
      Finset.card_le_card (P.A_subset_neighbors i)
    have hhubDegree := hdegree ⟨P.hub i, P.hub_mem i⟩
    rw [← neighborsWithin_card_eq_degree G X (P.hub_mem i)] at hhubDegree
    have hmul : E * (P.A i).card < X.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_left E hAcard) hhubDegree
    have hmulR : (E : ℝ) * (P.A i).card < X.card := by
      exact_mod_cast hmul
    have hratio : ((P.A i).card : ℝ) / X.card < 1 / (E : ℝ) := by
      apply (div_lt_div_iff₀ (by positivity : (0 : ℝ) < X.card)
        (by positivity : (0 : ℝ) < E)).mpr
      nlinarith
    simpa [f, one_div] using hratio.le
  have hmoment : ∑ i : Fin P.s, f i ^ (q : ℝ)⁻¹ ≤
      (D : ℝ) ^ (q : ℝ)⁻¹ := by
    simpa [f] using P.sum_normalized_A_rpow_le G (by omega : 0 < q)
      hcritical hX hdense
  have hqinv_one : (q : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity : (0 : ℝ) < q)]
    exact_mod_cast (show 1 ≤ q by omega)
  have hAsumRaw : ∑ i : Fin P.s, f i ≤
      (E : ℝ)⁻¹ ^ (1 - (q : ℝ)⁻¹) *
        (D : ℝ) ^ (q : ℝ)⁻¹ := by
    simpa using sum_rpow_le_of_le f (show 2 ≤ q by omega)
      (by positivity : (0 : ℝ) < (E : ℝ)⁻¹) hf0 hfM hmoment hqinv_one
  have hroot : (((E : ℝ) * D) ^ (q : ℝ)⁻¹ ≤ 2) :=
    product_root_le_two (by omega) hEDpow
  have hAsum : ∑ i : Fin P.s, f i ≤ (1 / 8 : ℝ) := by
    calc
      ∑ i : Fin P.s, f i ≤
          (E : ℝ)⁻¹ ^ (1 - (q : ℝ)⁻¹) *
            (D : ℝ) ^ (q : ℝ)⁻¹ := hAsumRaw
      _ = ((E : ℝ) * D) ^ (q : ℝ)⁻¹ / E :=
        inv_rpow_factor_one (by positivity) (by positivity)
      _ ≤ 2 / (E : ℝ) := div_le_div_of_nonneg_right hroot (by positivity)
      _ ≤ 1 / 8 := by
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < E)).mpr
        have hE16R : (16 : ℝ) ≤ E := by exact_mod_cast hE16
        nlinarith
  have hqinv_half : (q : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (show 2 ≤ q by omega))
  have hgammaUpper : keyCombConstant * gammaParameter E X.card ≤
      2 * E * X.card := mul_gammaParameter_le_two_mul hKleE hX
  have hDpoint : ∀ i : Fin P.s,
      ((P.D i).card : ℝ) / X.card ≤
        128 * √(2 * (E : ℝ) / keyCombConstant) *
          f i ^ (1 / 2 : ℝ) := by
    intro i
    calc
      ((P.D i).card : ℝ) / X.card ≤
          128 * √((2 * (E : ℝ) / keyCombConstant) *
            (((P.A i).card : ℝ) / X.card)) :=
        normalized_small_side hX keyCombConstant_pos (hsmall i) hgammaUpper
      _ = 128 * √(2 * (E : ℝ) / keyCombConstant) *
          f i ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity :
          (0 : ℝ) ≤ 2 * (E : ℝ) / keyCombConstant)]
        simp_rw [Real.sqrt_eq_rpow]
        dsimp [f]
        ring
  have hsqrtRaw : ∑ i : Fin P.s, f i ^ (1 / 2 : ℝ) ≤
      (E : ℝ)⁻¹ ^ ((1 / 2 : ℝ) - (q : ℝ)⁻¹) *
        (D : ℝ) ^ (q : ℝ)⁻¹ := by
    exact sum_rpow_le_of_le f (show 2 ≤ q by omega)
      (by positivity : (0 : ℝ) < (E : ℝ)⁻¹) hf0 hfM hmoment hqinv_half
  have hsqrtK : √(2 / (keyCombConstant : ℝ)) ≤ (1 / 512 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · norm_num [keyCombConstant]
  have hDsum : ∑ i : Fin P.s, ((P.D i).card : ℝ) / X.card ≤
      (1 / 2 : ℝ) := by
    calc
      ∑ i : Fin P.s, ((P.D i).card : ℝ) / X.card ≤
          ∑ i : Fin P.s,
            128 * √(2 * (E : ℝ) / keyCombConstant) *
              f i ^ (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hDpoint i
      _ = 128 * √(2 * (E : ℝ) / keyCombConstant) *
          ∑ i : Fin P.s, f i ^ (1 / 2 : ℝ) := by
        rw [Finset.mul_sum]
      _ ≤ 128 * √(2 * (E : ℝ) / keyCombConstant) *
          ((E : ℝ)⁻¹ ^ ((1 / 2 : ℝ) - (q : ℝ)⁻¹) *
            (D : ℝ) ^ (q : ℝ)⁻¹) := by
        gcongr
      _ = 128 * (√(2 / (keyCombConstant : ℝ)) *
          ((E : ℝ) * D) ^ (q : ℝ)⁻¹) := by
        rw [mul_assoc]
        rw [sqrt_inv_rpow_factor (by positivity) (by positivity)
          (by exact_mod_cast keyCombConstant_pos)]
      _ ≤ 128 * ((1 / 512 : ℝ) * 2) := by
        gcongr
      _ = 1 / 2 := by norm_num
  have hsNat : 8 * P.s < X.card :=
    P.eight_mul_s_lt G (show 1 ≤ q by omega) hcritical hD hdense hDpow
  have hs : (P.s : ℝ) / X.card ≤ (1 / 8 : ℝ) := by
    have hsR : 8 * (P.s : ℝ) < X.card := by exact_mod_cast hsNat
    apply le_of_lt
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < X.card)).mpr
    nlinarith
  have hAsum' : ∑ i : Fin P.s, ((P.A i).card : ℝ) / X.card ≤
      (1 / 8 : ℝ) := by
    simpa [f] using hAsum
  have hpartR : (X.card : ℝ) = (P.s : ℝ) +
      ∑ i : Fin P.s, (((P.A i).card : ℝ) + (P.D i).card) := by
    exact_mod_cast P.card_partition
  rw [Finset.sum_add_distrib] at hpartR
  have hidentity : (P.s : ℝ) / X.card +
      ∑ i : Fin P.s, ((P.A i).card : ℝ) / X.card +
      ∑ i : Fin P.s, ((P.D i).card : ℝ) / X.card = 1 := by
    rw [← Finset.sum_div, ← Finset.sum_div]
    field_simp
    linarith
  exfalso
  nlinarith

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/CriticalCombInput.lean -/

namespace Lax54Proofs

open Finset
open scoped SimpleGraph
open Lax54.GraphDefinitions
open Lax54.KeyCombLemma

universe u

namespace CriticalCombInput

/-- The block-size normalization used when applying Lemma 3.1 in Section 4. -/
lemma package_key_comb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {D : ℕ} [DecidableRel G.Adj]
    (X : Finset V) (hdense : Fintype.card V ≤ D * X.card)
    {t : ℕ} (C : StableHubComb G t)
    (hteeth : keySparsityThreshold ≤ keyCombConstant * t)
    (hblocks : ∀ i : Fin t,
      keySparsityThreshold * X.card ≤
        keyCombConstant * t ^ 2 * (C.block i).card) :
    2 ≤ t ∧
      ∀ i : Fin t, Fintype.card V ≤ D * t ^ 2 * (C.block i).card := by
  have hK : 0 < keyCombConstant := by
    norm_num [keyCombConstant]
  have ht : 2 ≤ t := by
    have hmul : keyCombConstant * 2 ≤ keyCombConstant * t := by
      simpa [keySparsityThreshold, mul_comm] using hteeth
    exact Nat.le_of_mul_le_mul_left hmul hK
  refine ⟨ht, ?_⟩
  intro i
  have hmul : keyCombConstant * (2 * X.card) ≤
      keyCombConstant * (t ^ 2 * (C.block i).card) := by
    simpa [keySparsityThreshold, mul_assoc, mul_left_comm, mul_comm] using hblocks i
  have htwoX : 2 * X.card ≤ t ^ 2 * (C.block i).card :=
    Nat.le_of_mul_le_mul_left hmul hK
  have hXblock : X.card ≤ t ^ 2 * (C.block i).card := by omega
  calc
    Fintype.card V ≤ D * X.card := hdense
    _ ≤ D * (t ^ 2 * (C.block i).card) := Nat.mul_le_mul_left D hXblock
    _ = D * t ^ 2 * (C.block i).card := by ring

/--
Choose the critical exponent large enough to absorb the linear-size constant
from Lemma 4.3. Apply the maximum-degree reduction and then Lemma 3.1 in the
sparse orientation. Complement invariance gives the second alternative.
-/
theorem exists_critical_comb_parameters :
    ∃ q A : ℕ, 3 ≤ q ∧ A ≤ 2 ^ (q - 2) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        IsC5Free G → IsQCritical q G →
          (∃ (t : ℕ) (C : StableHubComb G t),
              2 ≤ t ∧
                ∀ i : Fin t, Fintype.card V ≤ A * t ^ 2 * (C.block i).card) ∨
          (∃ (t : ℕ) (C : StableHubComb Gᶜ t),
              2 ≤ t ∧
                ∀ i : Fin t, Fintype.card V ≤ A * t ^ 2 * (C.block i).card) := by
  let E := keySparsityThreshold
  have hE : 0 < E := by
    norm_num [E, keySparsityThreshold, keyCombConstant]
  obtain ⟨D, hD, hmax⟩ :=
    Lax54Proofs.maximum_degree_reduction C5 E hE
  obtain ⟨Q, hQ⟩ :=
    pow_unbounded_of_one_lt (4 * D) (by norm_num : (1 : ℕ) < 2)
  obtain ⟨q, hq3, hQq, hkey⟩ :=
    Lax54Proofs.key_comb_lemma E D Q (by rfl) hD
  have h4Dpow : 4 * D ≤ 2 ^ q := by
    exact hQ.le.trans (Nat.pow_le_pow_right (by omega) hQq)
  have hqsplit : q - 2 + 2 = q := by omega
  have hpowRewrite : 2 ^ q = 4 * 2 ^ (q - 2) := by
    conv_lhs => rw [← hqsplit]
    rw [pow_add]
    norm_num
    ring
  have hDpow : D ≤ 2 ^ (q - 2) := by
    rw [hpowRewrite] at h4Dpow
    exact Nat.le_of_mul_le_mul_left h4Dpow (by omega)
  refine ⟨q, D, hq3, hDpow, ?_⟩
  intro V _ _ G hfree hcritical
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨X, hdense, hside⟩ := hmax G hfree
  rcases hside with hlow | hlow
  · obtain ⟨t, C, hteeth, hblocks⟩ := hkey G X hcritical hdense hlow
    exact Or.inl ⟨t, C,
      package_key_comb G X hdense C hteeth hblocks⟩
  · obtain ⟨t, C, hteeth, hblocks⟩ :=
      hkey Gᶜ X (Lax54Proofs.IsQCritical.compl hcritical) hdense hlow
    exact Or.inr ⟨t, C,
      package_key_comb Gᶜ X hdense C hteeth hblocks⟩

end CriticalCombInput

end Lax54Proofs
end

section
/- Source module: Lax54Proofs/Main.lean -/

namespace Lax54Proofs

open Finset
open scoped BigOperators SimpleGraph
open Lax54.GraphDefinitions

universe u

/-- Induced subgraphs of induced-`C₅`-free graphs are induced-`C₅`-free. -/
theorem IsC5Free.induce_finset
    {V : Type u} {G : SimpleGraph V} (hfree : IsC5Free G) (S : Finset V) :
    IsC5Free (G.induce (S : Set V)) := by
  intro hC5
  apply hfree
  exact hC5.trans ⟨SimpleGraph.Embedding.induce (G := G) (S : Set V)⟩

/-- `κ(G)` is at most the square of the largest homogeneous-set size. -/
theorem kappa_le_homogeneousNumber_sq
    {V : Type u} (G : SimpleGraph V) :
    kappa G ≤ homogeneousNumber G ^ 2 := by
  unfold kappa homogeneousNumber
  calc
    G.cliqueNum * G.indepNum ≤
        max G.cliqueNum G.indepNum * max G.cliqueNum G.indepNum :=
      Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
    _ = max G.cliqueNum G.indepNum ^ 2 := by simp [pow_two]

/--
The critical-comb conclusion is incompatible with `q`-criticality in an
induced-`C₅`-free graph. This is the final contradiction in Theorem 4.4,
expressed without real roots.
-/
theorem not_isQCritical_of_critical_comb
    (q A : ℕ) (hq : 3 ≤ q) (hA : A ≤ 2 ^ (q - 2))
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hfree : IsC5Free G)
    (hcomb : ∃ (t : ℕ) (C : StableHubComb G t),
      2 ≤ t ∧
        ∀ i : Fin t, Fintype.card V ≤ A * t ^ 2 * (C.block i).card) :
    ¬ IsQCritical q G := by
  classical
  intro hcritical
  obtain ⟨t, C, ht, hlarge⟩ := hcomb
  have htpos : 0 < t := by omega
  have hanti : ∀ {i j : Fin t}, i ≠ j →
      ∀ x ∈ C.block i, ∀ y ∈ C.block j, ¬ G.Adj x y :=
    Lax54Proofs.StableHubComb.blocks_anticomplete_of_c5Free C hfree
  have hsum :
      ∑ i : Fin t, kappa (G.induce (C.block i : Set V)) ≤ kappa G :=
    sum_kappa_induce_le C.block C.blocks_disjoint hanti
  let k : Fin t → ℕ := fun i ↦ kappa (G.induce (C.block i : Set V))
  have huniv : (Finset.univ : Finset (Fin t)).Nonempty :=
    ⟨⟨0, htpos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin t)) k huniv
  let r : ℕ := k i₀
  have hr_le (i : Fin t) : r ≤ k i := hi₀ i (Finset.mem_univ i)
  have htr_le_sum : t * r ≤ ∑ i : Fin t, k i := by
    calc
      t * r = ∑ _i : Fin t, r := by simp
      _ ≤ ∑ i : Fin t, k i :=
        Finset.sum_le_sum fun i _ ↦ hr_le i
  have htr_le_kappa : t * r ≤ kappa G := by
    exact htr_le_sum.trans (by simpa [k] using hsum)
  have hblock_proper : (C.block i₀).card < Fintype.card V := by
    rw [← Finset.card_univ]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have : C.tooth i₀ ∈ C.block i₀ := by
      rw [heq]
      exact Finset.mem_univ _
    exact C.tooth_not_mem i₀ i₀ this
  have hblock_critical : (C.block i₀).card ≤ r ^ q := by
    simpa [r, k] using hcritical.2 (C.block i₀) hblock_proper
  have hn_le : Fintype.card V ≤ A * t ^ 2 * r ^ q :=
    (hlarge i₀).trans (Nat.mul_le_mul_left (A * t ^ 2) hblock_critical)
  have hA_le_t : A ≤ t ^ (q - 2) :=
    hA.trans (Nat.pow_le_pow_left ht (q - 2))
  have hcoeff : A * t ^ 2 * r ^ q ≤ t ^ (q - 2) * t ^ 2 * r ^ q := by
    exact Nat.mul_le_mul_right (r ^ q)
      (Nat.mul_le_mul_right (t ^ 2) hA_le_t)
  have hpower_eq : t ^ (q - 2) * t ^ 2 * r ^ q = (t * r) ^ q := by
    calc
      t ^ (q - 2) * t ^ 2 * r ^ q = t ^ q * r ^ q := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = (t * r) ^ q := (Nat.mul_pow t r q).symm
  have hpow_le : (t * r) ^ q ≤ kappa G ^ q :=
    Nat.pow_le_pow_left htr_le_kappa q
  have : Fintype.card V < Fintype.card V :=
    hn_le.trans_lt <| hcoeff.trans_lt <| hpower_eq.le.trans_lt <|
      hpow_le.trans_lt hcritical.1
  exact this.false

/--
Strong induction on the number of vertices. A noncritical counterexample has
a smaller induced counterexample; a critical counterexample is excluded by
the comb argument.
-/
theorem kappa_pow_bound_of_critical_comb
    (q A : ℕ) (hq : 3 ≤ q) (hA : A ≤ 2 ^ (q - 2))
    (hcomb : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), IsC5Free G → IsQCritical q G →
        (∃ (t : ℕ) (C : StableHubComb G t),
            2 ≤ t ∧
              ∀ i : Fin t, Fintype.card V ≤ A * t ^ 2 * (C.block i).card) ∨
        (∃ (t : ℕ) (C : StableHubComb Gᶜ t),
            2 ≤ t ∧
              ∀ i : Fin t, Fintype.card V ≤ A * t ^ 2 * (C.block i).card)) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsC5Free G → Fintype.card V ≤ kappa G ^ q := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsC5Free G → Fintype.card V ≤ kappa G ^ q
  have hP : ∀ n : ℕ, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro V _ G hcard hfree
        by_contra hbound
        have hbad : kappa G ^ q < Fintype.card V := Nat.lt_of_not_ge hbound
        have hproper : ∀ S : Finset V, S.card < Fintype.card V →
            S.card ≤ kappa (G.induce (S : Set V)) ^ q := by
          intro S hS
          have hSn : S.card < n := by simpa [hcard] using hS
          have hsub := ih S.card hSn
          simpa only [Fintype.card_coe] using
            hsub {x : V // x ∈ S} (G.induce (S : Set V))
              (by simp) (Lax54Proofs.IsC5Free.induce_finset hfree S)
        have hcrit : IsQCritical q G := ⟨hbad, hproper⟩
        rcases hcomb G hfree hcrit with hdirect | hcompl
        · exact (not_isQCritical_of_critical_comb q A hq hA G hfree hdirect) hcrit
        · exact (not_isQCritical_of_critical_comb q A hq hA Gᶜ
            (Lax54Proofs.IsC5Free.compl hfree) hcompl)
            (Lax54Proofs.IsQCritical.compl hcrit)
  intro V _ G hfree
  exact hP (Fintype.card V) V G rfl hfree

/--
Proof of Theorem 4.4. Strong induction reduces the result to a critical
counterexample. The critical-comb statement and the induced-$C_5$ obstruction
between distinct blocks exclude that case. Finally,
$\kappa(G)=\alpha(G)\omega(G)\leq h(G)^2$ gives the asserted exponent.
-/
theorem erdos_hajnal_C5 :
    ∃ q : ℕ, 0 < q ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        IsC5Free G → Fintype.card V ≤ homogeneousNumber G ^ q := by
  obtain ⟨q, A, hq, hA, hcomb⟩ :=
    Lax54Proofs.CriticalCombInput.exists_critical_comb_parameters
  refine ⟨2 * q, by omega, ?_⟩
  intro V _ G hfree
  have hkappa : Fintype.card V ≤ kappa G ^ q :=
    kappa_pow_bound_of_critical_comb q A hq hA hcomb G hfree
  calc
    Fintype.card V ≤ kappa G ^ q := hkappa
    _ ≤ (homogeneousNumber G ^ 2) ^ q :=
      Nat.pow_le_pow_left (kappa_le_homogeneousNumber_sq G) q
    _ = homogeneousNumber G ^ (2 * q) := by rw [pow_mul]

end Lax54Proofs
end

section
/- Source module: Solution.lean -/

open SimpleGraph
open scoped SimpleGraph

/-- The integer power bound used by Bonnet implies Prove2Me's real exponent
formulation. The integer power bound is an explicit premise. -/
theorem erdosHajnal_of_integer_exponent {W : Type} (H : SimpleGraph W)
    (hb : ∃ q : ℕ, 0 < q ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), ¬ H ⊴ G →
        Fintype.card V ≤ (max G.cliqueNum G.indepNum) ^ q) :
    ErdosHajnalConjectureFor H := by
  obtain ⟨q, hq, hb⟩ := hb
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨(q : ℝ)⁻¹, inv_pos.mpr hqr, ?_⟩
  intro V _ G hfree
  have hr : (Fintype.card V : ℝ) ≤ (max G.cliqueNum G.indepNum : ℕ) ^ q := by
    exact_mod_cast hb G hfree
  have hroot : (Fintype.card V : ℝ) ^ ((q : ℝ)⁻¹) ≤ (max G.cliqueNum G.indepNum : ℕ) := by
    simpa only [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hq.ne'] using
      Real.rpow_le_rpow (Nat.cast_nonneg _) hr (inv_nonneg.mpr hqr.le)
  by_cases hc : G.indepNum ≤ G.cliqueNum
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    exact ⟨s, Or.inl hs.isClique, by rwa [hs.card_eq, ← max_eq_left hc]⟩
  · have hi : G.cliqueNum ≤ G.indepNum := le_of_lt (not_le.mp hc)
    obtain ⟨s, hs⟩ := (Gᶜ).exists_isNClique_cliqueNum
    exact ⟨s, Or.inr hs.isClique, by rwa [hs.card_eq, cliqueNum_compl, ← max_eq_right hi]⟩

theorem solution : ErdosHajnalConjectureFor (cycleGraph 5) := by
  apply erdosHajnal_of_integer_exponent
  exact Lax54Proofs.erdos_hajnal_C5

#print axioms solution
end

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
