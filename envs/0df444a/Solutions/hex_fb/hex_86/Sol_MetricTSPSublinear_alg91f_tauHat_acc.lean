-- Prove2me | solution 1 for MetricTSPSublinear.alg91f_tauHat_acc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:57:28.297879+00:00
-- url     : https://prove2.me/submissions/1fb8ed57-b91f-4f2e-98af-dabe9ede49c8

import Mathlib
import Definitions.hex_16.hex_d6.Def_CombOpt_SpanningTree_Graph
import Definitions.hex_c7.hex_61.Def_CombOpt_SpanningTree_Graph_IsCircuit
import Definitions.hex_a7.hex_49.Def_CombOpt_SpanningTree_Graph_IsForest
import Definitions.hex_98.hex_d3.Def_CombOpt_SpanningTree_Graph_IsSpanningTree
import Definitions.hex_fa.hex_6c.Def_CombOpt_SpanningTree_Graph_SpanConnected
import Definitions.hex_e9.hex_c5.Def_CombOpt_SpanningTree_Graph_Walk
import Definitions.hex_f3.hex_67.Def_CombOpt_SpanningTree_Graph_Walk_edges
import Definitions.hex_c2.hex_cd.Def_CombOpt_SpanningTree_Graph_Walk_support
import Definitions.hex_d9.hex_01.Def_DoublingMST_IsMSTOf
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_04.hex_18.Def_DoublingMST_completeGraph
import Definitions.hex_43.hex_fc.Def_DoublingMST_edgeCost
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_82.hex_40.Def_DoublingMST_treeWeight
import Definitions.hex_de.hex_56.Def_GraphMatching_basic
import Definitions.hex_21.hex_40.Def_KServer_tree_metric
import Definitions.hex_64.hex_e0.Def_MetricTSPSublinear_IsDominatedShortening
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible
import Definitions.hex_01.hex_59.Def_MetricTSPSublinear_IsRootedMSF
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull
import Definitions.hex_96.hex_4c.Def_MetricTSPSublinear_rootedKruskalE
import Definitions.hex_44.hex_ba.Def_MetricTSPSublinear_runWithEstimate
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_12.hex_c5.Def_MetricTSP_graph_cost
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_46.hex_d3.Def_RandomGreedyMIS_basic
import Definitions.hex_d2.hex_15.Def_RandomGreedyMIS_matching
import Definitions.hex_7e.hex_47.Def_SublinearSteiner_Machine
import Definitions.hex_1f.hex_4d.Def_TreeCoverLB_WeightedTree
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Theorems.hex_fe.hex_62.Thm_MetricTSPSublinear_corollary_5_4
import Theorems.hex_31.hex_0f.Thm_MetricTSPSublinear_cutLP_weak_duality
import Theorems.hex_51.hex_4a.Thm_MetricTSPSublinear_lemma_4_3
import Theorems.hex_cd.hex_1f.Thm_MetricTSPSublinear_lemma_5_2
import Theorems.hex_92.hex_3b.Thm_MetricTSPSublinear_lemma_5_5
import Theorems.hex_a1.hex_36.Thm_MetricTSPSublinear_net_size_bound
import Theorems.hex_ee.hex_dc.Thm_MetricTSP_tour_of_connected
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be
import Definitions.hex_8c.hex_4e.Def_MetricTSPSublinear_alg91f
import Theorems.hex_6c.hex_d7.Thm_MetricTSPSublinear_alg91f_xp_num

section ASM0
-- from Solutions.C813.Tree

open scoped Classical

namespace MTSP813
open SimpleGraph MetricTSPSublinear

variable {n : ℕ}

abbrev graphOf (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))












end MTSP813

end ASM0


section ASM1
-- from Solutions.C813.Correct

open scoped Classical

namespace MTSP813



end MTSP813

end ASM1


section ASM2
-- from Solutions.C813.Main

open scoped Classical

namespace MTSP813
open MetricTSPSublinear

variable {n : ℕ}

def insideEdges (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  E.filter (fun e => ∀ z ∈ e, z ∈ F)

def crossPairs (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => s(p.1, p.2) ∈ E ∧ p.1 ∈ F ∧ p.2 ∉ F)

def Admissible (d : Fin n → Fin n → ℝ) (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n)
    (lam r : ℝ) (t : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e, e ∉ insideEdges E F → t e = 0) ∧
  (∀ e ∈ E, 0 ≤ t e ∧ t e ≤ DoublingMST.edgeCost d e) ∧
  (∀ u ∈ F, ∀ v ∈ F, treeDist E t u v ≤ d u v) ∧
  (∀ v ∈ F, ∀ x ∉ F, treeDist E t v o ≤ d v x) ∧
  (∀ v ∈ F, treeDist E t v o ≤ lam * r)





end MTSP813

end ASM2


section ASM3
-- from Solutions.C814.Tree

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]

namespace RTree

variable (T : RTree V)

noncomputable def dist (m : V → ℕ) (u v : V) : ℕ := ∑ x ∈ symmDiff (T.anc u) (T.anc v), m x

variable {T}
























noncomputable def att (T : RTree V) (H : Finset V) (u : V) : V :=
  T.par^[Nat.find (show ∃ k, T.par^[k] u ∈ H ∨ T.par^[k] u = T.root from
    ⟨_, Or.inr (T.reach u).choose_spec⟩)] u





end RTree

end MTSP814E

end ASM3


section ASM4
-- from Solutions.C814.Union

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]




namespace RTree

variable (T : RTree V)

variable {T}





end RTree

end MTSP814E

end ASM4


section ASM5
-- from Solutions.C814.Correct

open scoped Classical

namespace MTSP814E



end MTSP814E

end ASM5


section ASM6
-- from Solutions.C814.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E
open RTree

variable {V ι : Type*} [Fintype V] [Fintype ι]




def InD1 (T : RTree V) (F : ι → Finset V) (o : ι → V) (N c : ι → V → ℕ) (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (o s.1) u ∧
    ∑ y ∈ T.up (o s.1) u, c s.1 y < T.segIdx (N s.1) u s.2.1 s.2.2

def InD2 (T : RTree V) (H : Finset V) (F : ι → Finset V) (N : ι → V → ℕ) (m : V → ℕ)
    (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (T.att H u) u ∧
    ∑ y ∈ T.up (T.att H u) u, min (N s.1 y) (m y) < T.segIdx (N s.1) u s.2.1 s.2.2




section Frag

variable {T : RTree V} {F : ι → Finset V} {o : ι → V} {H : Finset V}


end Frag

end MTSP814E

end ASM6


section ASM7
-- from Solutions.L811.Bridge

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree SimpleGraph

variable {n : ℕ}

def edgeOf (T : RTree (Fin n)) (x : Fin n) : Sym2 (Fin n) := s(x, T.par x)

noncomputable def edges (T : RTree (Fin n)) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase T.root).image (edgeOf T)

noncomputable def liftE (T : RTree (Fin n)) (f : Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ≠ T.root ∧ edgeOf T x = e), f x

variable {T : RTree (Fin n)}






















end MTSP811E

end ASM7


section ASM8
-- from Solutions.L811.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {ι : Type*} [Fintype ι]





end MTSP811E

end ASM8


section ASM9
-- from Solutions.GL.Tree

open scoped Classical

namespace MTSPGLE
open SimpleGraph

section TreeLem
variable {V : Type*} {G : SimpleGraph V}







end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)









end WT

end MTSPGLE

end ASM9


section ASM10
-- from Solutions.CC.CellTree

open scoped Classical

namespace MTSPCC
open SimpleGraph TreeCoverLB


section PTree
variable {N : ℕ} (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)

def graph : SimpleGraph (Fin (N + 1)) := SimpleGraph.fromRel (fun a b => a ≠ 0 ∧ par a = b)

noncomputable def wt (c : Fin (N + 1) → ℝ) (e : Sym2 (Fin (N + 1))) : ℝ :=
  ∑ x, if x ≠ 0 ∧ s(x, par x) = e then c x else 0

def anc (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (x : Fin (N + 1)) :
    List (Fin (N + 1)) :=
  if h : x = 0 then [] else x :: anc par hpar (par x)
termination_by x.val
decreasing_by exact hpar x h

include hpar




lemma adj_iff (a b : Fin (N + 1)) :
    (graph par).Adj a b ↔ (a ≠ 0 ∧ par a = b) ∨ (b ≠ 0 ∧ par b = a) := by
  simp only [graph, fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (lt_irrefl a) (by have := hpar a h1; rwa [h2] at this)

lemma adj_par {x : Fin (N + 1)} (hx : x ≠ 0) : (graph par).Adj x (par x) :=
  (adj_iff par hpar _ _).mpr (Or.inl ⟨hx, rfl⟩)

lemma reach_zero (x : Fin (N + 1)) : (graph par).Reachable x 0 := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases hx : x = 0
  · rw [hx]
  · exact (adj_par par hpar hx).reachable.trans (ih _ (hpar x hx))

lemma s_ne {x z : Fin (N + 1)} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) :
    s(x, par x) ≠ s(z, par z) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hxz h1
  · have a := hpar x hx
    have b := hpar z hz
    rw [h2] at a
    rw [← h1] at b
    exact lt_asymm a b

lemma edgeFinset_eq : (graph par).edgeFinset =
    (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).image (fun x => s(x, par x)) := by
  ext e
  induction e with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, adj_iff par hpar, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact ⟨a, h1, rfl⟩
      · exact ⟨b, h1, Sym2.eq_swap⟩
    · rintro ⟨x, hx, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩

lemma card_edgeSet : Nat.card (graph par).edgeSet = N := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_eq par hpar, Finset.card_image_of_injOn]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  · intro x hx z hz h
    by_contra hxz
    exact s_ne par hpar (by simpa using hx) (by simpa using hz) hxz h

lemma isTree : (graph par).IsTree :=
  isTree_iff_connected_and_card.mpr
    ⟨⟨fun a b => (reach_zero par hpar a).trans (reach_zero par hpar b).symm⟩, by
      rw [card_edgeSet par hpar]; simp⟩

noncomputable def ptree (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x) : WeightedTree (Fin (N + 1)) where
  G := graph par
  isTree := isTree par hpar
  w := wt par c
  w_nonneg := fun e _ => Finset.sum_nonneg (fun x _ => by
    split_ifs
    · exact hc x
    · exact le_refl 0)





variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)





end PTree

end MTSPCC

end ASM10


section ASM11
-- from Solutions.GL.Core

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB

variable {m : ℕ} (K : WeightedTree (Fin m)) {ι : Type*} (cellNodes : ι → Finset (Fin m))

def IsProj (P : ι) (x p : Fin m) : Prop :=
  p ∈ cellNodes P ∧ ∃ W : K.G.Walk x p, ∀ e ∈ W.edges, ¬ Inside cellNodes P e

noncomputable def proj (P : ι) (x : Fin m) : Fin m :=
  if h : ∃ p, IsProj K cellNodes P x p then h.choose else x

section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
variable (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)













end Hyp

end MTSPGLE

end ASM11


section ASM12
-- from Solutions.GL.Glue

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) {mm : ι → ℕ}
  (t : ∀ P, WeightedTree (Fin (mm P))) (ev : ∀ P, Fin n → Fin (mm P)) (ep : ∀ P, Fin m → Fin (mm P))

noncomputable def anchor (P : ι) (v : Fin n) : Fin (mm P) :=
  if cell v = P then ev P v else ep P (proj K cellNodes P (q v))

noncomputable def sideCut (v₀ : Fin n) (P : ι) (f : Sym2 (Fin (mm P))) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ¬ ((t P).G.deleteEdges {f}).Reachable
    (anchor K q cellNodes cell ev ep P v₀) (anchor K q cellNodes cell ev ep P v))

noncomputable def dualY [Fintype ι] (v₀ : Fin n) (A : Finset (Fin n)) : ℝ :=
  ∑ P, ∑ f ∈ (t P).G.edgeFinset, if sideCut K q cellNodes cell t ev ep v₀ P f = A then (t P).w f else 0



section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
  (hleafT : ∀ P c, (∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, cell v = P ∧ ev P v = c) ∨ (∃ p, IsPort cellNodes P p ∧ ep P p = c))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
  (h9a : ∀ P u v, cell u = P → cell v = P → (t P).dist (ev P u) (ev P v) ≤ d u v)
  (h9b : ∀ P v p, cell v = P → IsPort cellNodes P p → (t P).dist (ev P v) (ep P p) ≤ K.dist (q v) p)
  (h9c : ∀ P p p', IsPort cellNodes P p → IsPort cellNodes P p' →
      (t P).dist (ep P p) (ep P p') ≤ K.dist p p')





end Hyp


end MTSPGLE

end ASM12


section ASM13
-- from Solutions.RC.CoreCell

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSPGLE

section Pull
variable {X Y : Type*} (K : WeightedTree X) (f : Y ↪ X)
  (hc : (K.G.comap f).Connected)

noncomputable def pullTree : WeightedTree Y where
  G := K.G.comap f
  isTree := ⟨hc, IsAcyclic.of_comap f K.isTree.isAcyclic⟩
  w := fun e => K.w (Sym2.map f e)
  w_nonneg := fun e he => by
    induction e with
    | _ a b => exact K.w_nonneg _ (by simpa using he)



end Pull

section Cell
variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)


def IsInterval (P : ι) (p₁ p₂ : Fin m) : Prop :=
  cellNodes P = (K.path p₁ p₂).support.toFinset



end Cell

end MTSPRCE

end ASM13


section ASM14
-- from Solutions.RC.Undamaged

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MTSPCC MTSPGLE

section Prefix
variable {N : ℕ}

def sp (N i : ℕ) : Finset (Fin (N + 1)) := Finset.univ.filter (fun z => z ≠ 0 ∧ z.val ≤ i)

noncomputable def ps (g : Fin (N + 1) → ℝ) (i : ℕ) : ℝ := ∑ z ∈ sp N i, g z













end Prefix

section Spine
variable {N : ℕ} (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (L : ℕ)

def foot (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (L : ℕ)
    (x : Fin (N + 1)) : Fin (N + 1) :=
  if h : x.val ≤ L then x else foot par hpar L (par x)
termination_by x.val
decreasing_by exact hpar x (fun h0 => h (by rw [h0]; exact Nat.zero_le _))

noncomputable def hang (x : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  (anc par hpar x).toFinset.filter (fun z => L < z.val)

noncomputable def depth (hw : Fin (N + 1) → ℝ) (x : Fin (N + 1)) : ℝ :=
  ∑ z ∈ hang par hpar L x, hw z





variable (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)


variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)



end Spine

section Regular
variable {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)

noncomputable def regW (z : Fin (N + 1)) : ℝ :=
  if z.val ≤ L then (if z.val ≤ g₁ ∨ g₂ < z.val then 0 else b z) else hw z

variable {L b hw g₁ g₂}

lemma regW_nonneg (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (z : Fin (N + 1)) :
    0 ≤ regW L b hw g₁ g₂ z := by
  unfold regW; split_ifs <;> first | exact le_refl 0 | exact hb0 z | exact hw0 z








variable (L b hw g₁ g₂) (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
  (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z)

noncomputable def regTree : WeightedTree (Fin (N + 1)) :=
  ptree par hpar (regW L b hw g₁ g₂) (regW_nonneg hb0 hw0)

variable (hL : L ≤ N) (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)

def lnode {l k : ℕ} (h : l ≤ k) : Fin (k + 1) := ⟨l, Nat.lt_succ_of_le h⟩









end Regular

end MTSPRCE

end ASM14


section ASM15
-- from Solutions.RC.IntervalPos

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MTSPGLE

variable {m : ℕ} (K : WeightedTree (Fin m)) (p₁ p₂ : Fin m)

noncomputable def pathW : List ℝ :=
  (K.path p₁ p₂).darts.map (fun d => K.w s(d.toProd.1, d.toProd.2))




noncomputable def pathA (N : ℕ) (z : Fin (N + 1)) : ℝ :=
  if h : 0 < z.val ∧ z.val ≤ (pathW K p₁ p₂).length then (pathW K p₁ p₂)[z.val - 1] else 0






end MTSPRCE

end ASM15


section ASM16
-- from Solutions.AL.Tree

open scoped Classical

namespace MTSPAL
open SimpleGraph
section TreeLem
variable {V : Type*} {G : SimpleGraph V}


end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)





end WT

end MTSPAL

end ASM16


section ASM17
-- from Solutions.AL.Paths

open scoped Classical

namespace MTSPAL
open SimpleGraph TreeCoverLB MetricTSPSublinear

section KSide
variable {m : ℕ}

noncomputable def Pk (K : WeightedTree (Fin m)) (x y : Fin m) : Finset (Sym2 (Fin m)) :=
  K.G.edgeFinset.filter (fun f => ¬ (K.G.deleteEdges {f}).Reachable x y)

variable (K : WeightedTree (Fin m))




end KSide

end MTSPAL

end ASM17


section ASM20
-- from Solutions.AL.CoreAlignment

open scoped Classical

namespace MTSPAL
open SimpleGraph TreeCoverLB MetricTSPSublinear

def reweight {X : Type*} (K : WeightedTree X) (w' : Sym2 X → ℝ) (h : ∀ e ∈ K.G.edgeSet, 0 ≤ w' e) :
    WeightedTree X :=
  { G := K.G, isTree := K.isTree, w := w', w_nonneg := h }

end MTSPAL

end ASM20


section ASM21
-- from Solutions.PM.PortForest

open scoped Classical

namespace MTSPPME
open SimpleGraph TreeCoverLB MTSPGLE

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)



section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)








end Hyp

end MTSPPME

end ASM21


section ASM23
-- from Solutions.FR.Fragments

namespace MTSPFRE

open Finset

noncomputable section
open Classical

variable {n : ℕ}

def sub (par : Fin n → Fin n) (v : Fin n) : Finset (Fin n) := univ.filter (fun u => Anc par u v)

def top (par : Fin n → Fin n) (F : Finset (Fin n)) (u : Fin n) : Fin n :=
  if h : ∃ j, par (par^[j] u) ∈ F then par^[Nat.find h] u else u



section Forest

variable (par : Fin n → Fin n) (rank : Fin n → ℕ) (R : Finset (Fin n))
  (hR : ∀ r ∈ R, par r = r) (hrank : ∀ v, v ∉ R → rank (par v) < rank v)
include hR











end Forest

end

end MTSPFRE

end ASM23


section ASM24
-- from Solutions.S8.Model

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear







structure Inst (n : ℕ) where
  d : Fin n → Fin n → ℝ
  hd : DoublingMST.IsMetric d
  hn : 2 ≤ n
  E : Finset (Sym2 (Fin n))
  hE : DoublingMST.IsMSTOf d Finset.univ E
  T : MTSP814E.RTree (Fin n)
  hTE : MTSP811E.edges T = E

namespace Inst
variable {n : ℕ} (I : Inst n)

noncomputable def M : ℝ := DoublingMST.mstWeight I.d

noncomputable def Kv : ℝ := cutLP I.d Finset.univ

noncomputable def D : ℝ := I.M - I.Kv

noncomputable def nr : Finset (Fin n) := Finset.univ.erase I.T.root

noncomputable def vw (w : Sym2 (Fin n) → ℝ) (x : Fin n) : ℝ := w (MTSP811E.edgeOf I.T x)

lemma symm (u v : Fin n) : I.d u v = I.d v u := I.hd.2.1 u v


end Inst

structure Core {n : ℕ} (I : Inst n) where
  S : Finset (Fin n)
  N : Finset (Fin n)

  hroot : I.T.root ∈ S
  r : ℝ
  hr : 0 < r

  hnet : ∀ v, ∃ u ∈ S ∪ N, I.d v u ≤ r
  θ : ℝ

  hstop : cutLP I.d (S ∪ N) - cutLP I.d S ≤ θ
  m : ℕ
  C : WeightedTree (Fin m)
  q : Fin n → Fin m
  hq : ∀ u v, C.dist (q u) (q v) ≤ I.d u v
  hleaf : ∀ c, (∀ y₁ y₂, C.G.Adj c y₁ → C.G.Adj c y₂ → y₁ = y₂) → ∃ s ∈ S, q s = c

  hCw : ∑ f ∈ C.G.edgeFinset, C.w f = cutLP I.d S

  μ : ℝ
  hmesh : ∀ f ∈ C.G.edgeSet, C.w f ≤ μ

namespace Core
variable {n : ℕ} {I : Inst n} (Co : Core I)

noncomputable def hullV : Finset (Fin n) :=
  I.nr.filter (fun x => MTSP811E.edgeOf I.T x ∈ hull I.E (Co.S ∪ Co.N))

noncomputable def att (v : Fin n) : Fin n := I.T.att Co.hullV v

def Hanging (x : Fin n) : Prop := x ≠ I.T.root ∧ x ∉ Co.hullV

def CoreVertex (u : Fin n) : Prop := u ∈ Co.S ∨ ∃ e ∈ hull I.E Co.S, u ∈ e

end Core

structure Cmp {n : ℕ} (I : Inst n) (Co : Core I) where
  w0 : Sym2 (Fin n) → ℝ
  h0 : IsDominatedShortening I.d I.E w0
  h0w : I.Kv - I.D ≤ ∑ e ∈ I.E, w0 e
  w1 : Sym2 (Fin n) → ℝ
  h1def : w1 = fun e => if e ∈ hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S then 0 else w0 e
  h1 : IsDominatedShortening I.d I.E w1
  h1w : I.Kv - 3 * I.D - Co.θ ≤ ∑ e ∈ I.E, w1 e
  Cs : WeightedTree (Fin Co.m)
  wS : Sym2 (Fin n) → ℝ
  hCsG : Cs.G = Co.C.G
  hCsle : ∀ f ∈ Co.C.G.edgeSet, Cs.w f ≤ Co.C.w f
  hS1 : ∀ e ∈ I.E, 0 ≤ wS e ∧ wS e ≤ w1 e
  hS3 : ∀ e ∈ I.E, e ∉ hull I.E Co.S → wS e = w1 e
  hShull : ∀ u v, s(u, v) ∈ hull I.E Co.S → wS s(u, v) = Cs.dist (Co.q u) (Co.q v)
  hSw : ∑ e ∈ hull I.E Co.S, wS e = ∑ f ∈ Co.C.G.edgeFinset, Cs.w f
  hdomC : ∀ u v, Cs.dist (Co.q u) (Co.q v) ≤ treeDist I.E wS u v
  heqC : ∀ u v, Co.CoreVertex u → Co.CoreVertex v → Cs.dist (Co.q u) (Co.q v) = treeDist I.E wS u v
  hB : ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - ∑ f ∈ Co.C.G.edgeFinset, Cs.w f ≤ 6 * I.D + Co.θ
  hT1S : ∑ e ∈ I.E, (w1 e - wS e) ≤ 8 * I.D + Co.θ
  hS : IsDominatedShortening I.d I.E wS

namespace Cmp
variable {n : ℕ} {I : Inst n} {Co : Core I} (Cm : Cmp I Co)

noncomputable def wTot : ℝ := ∑ e ∈ I.E, Cm.wS e

noncomputable def wB : ℝ := ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f

noncomputable def ws (x : Fin n) : ℝ := I.vw Cm.wS x

noncomputable def Udisc (σ : ℝ) (x : Fin n) : ℕ := ⌊Cm.ws x / σ⌋₊

end Cmp


structure CellDec {n : ℕ} {I : Inst n} (Co : Core I) where
  cells : Finset (Finset (Fin Co.m))
  buffer : Finset (Finset (Fin Co.m))
  hbuf : buffer ⊆ cells
  hconn : ∀ P ∈ cells, (Co.C.G.induce (P : Set (Fin Co.m))).Preconnected
  hedge : ∀ a b, Co.C.G.Adj a b → ∃! P, P ∈ cells ∧ a ∈ P ∧ b ∈ P
  hcellEdge : ∀ P ∈ cells, ∃ a b, Co.C.G.Adj a b ∧ a ∈ P ∧ b ∈ P

  cellOf : Fin n → Finset (Fin Co.m)
  hcellOf : ∀ v, cellOf v ∈ cells ∧ Co.q v ∈ cellOf v

  hint : ∀ P ∈ cells, P ∉ buffer → ∃ p₁ p₂, p₁ ≠ p₂ ∧ P = (Co.C.path p₁ p₂).support.toFinset ∧
    ∀ p, (p ∈ P ∧ ∃ R ∈ cells, R ≠ P ∧ p ∈ R) ↔ (p = p₁ ∨ p = p₂)

namespace CellDec
variable {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co)

abbrev Idx : Type := {P : Finset (Fin Co.m) // P ∈ Δ.cells}

def nodes : Δ.Idx → Finset (Fin Co.m) := Subtype.val

def cell (v : Fin n) : Δ.Idx := ⟨Δ.cellOf v, (Δ.hcellOf v).1⟩

noncomputable def ports : Finset (Fin Co.m) :=
  Finset.univ.filter (fun p => ∃ P ∈ Δ.cells, ∃ R ∈ Δ.cells, P ≠ R ∧ p ∈ P ∧ p ∈ R)

def Port (P : Δ.Idx) (p : Fin Co.m) : Prop := MTSPGLE.IsPort Δ.nodes P p

noncomputable def wP (P : Δ.Idx) : ℝ := MTSPRCE.cellWeight Co.C Δ.nodes P

noncomputable def VP (P : Δ.Idx) : Finset (Fin n) := Finset.univ.filter (fun v => Δ.cell v = P)







end CellDec

structure PortDensity {n : ℕ} {I : Inst n} (Co : Core I) {Ω : Type*} [Fintype Ω] (dec : Ω → CellDec Co)
    (ℓ δ βbuf κ : ℝ) : Prop where

  pd_path : ∀ x y : Fin Co.m,
    avg (fun ω => (((dec ω).ports.filter (fun p => p ∈ (Co.C.path x y).support)).card : ℝ)) ≤
      3 * Co.C.dist x y / ℓ + δ

  pd_ball : ∀ (x : Fin Co.m) (ρ : ℝ), 0 ≤ ρ → 2 * ρ < ℓ →
    avg (fun ω => (((dec ω).ports.filter (fun p => Co.C.dist x p ≤ ρ)).card : ℝ)) ≤ 6 * ρ / ℓ + δ

  int_len : ∀ ω (P : (dec ω).Idx), P.1 ∉ (dec ω).buffer → (dec ω).wP P ≤ ℓ

  buf_len : ∀ ω, ∑ P ∈ Finset.univ.filter (fun P : (dec ω).Idx => P.1 ∈ (dec ω).buffer), (dec ω).wP P ≤ βbuf

  int_count : ∀ ω, ((Finset.univ.filter (fun P : (dec ω).Idx => P.1 ∉ (dec ω).buffer)).card : ℝ) ≤
    cutLP I.d Co.S / ℓ + κ

structure Par where
  ℓ : ℝ
  Q : ℝ
  lam : ℝ
  na : ℝ
  σ : ℝ

structure ParOK {n : ℕ} {I : Inst n} (Co : Core I) (pr : Par) (δ : ℝ) : Prop where
  hℓ : 0 < pr.ℓ
  hQ : 0 < pr.Q
  hlam : 1 ≤ pr.lam
  hna : 0 < pr.na
  hnan : pr.na ≤ n
  hσ : 0 < pr.σ
  hδ : 0 ≤ δ
  h12 : 12 * Co.r < pr.ℓ
  h2lam : 2 * pr.lam * Co.r < pr.ℓ
  hμ : Co.μ < 3 * Co.r

namespace CellDec
variable {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co) (pr : Par)

noncomputable def pop (P : Δ.Idx) : ℕ := (Δ.VP P).card

noncomputable def mPc (P : Δ.Idx) : ℝ := MTSPPME.mP I.d Co.C Co.q Δ.nodes Δ.cell P

def Contracted (P : Δ.Idx) : Prop :=
  P.1 ∈ Δ.buffer ∨ pr.na ≤ (Δ.pop P : ℝ) ∨ pr.Q * pr.ℓ < Δ.mPc P

def GuardedReg (v : Fin n) : Prop :=
  ¬ Δ.Contracted pr (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ 6 * Co.r

def GuardedCon (v : Fin n) : Prop :=
  Δ.Contracted pr (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ pr.lam * Co.r

def Crossing (x : Fin n) : Prop := Co.Hanging x ∧ Δ.cellOf x ≠ Δ.cellOf (I.T.par x)

noncomputable def Zc : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ x, Δ.Crossing x ∧ y ∈ I.T.up (Co.att x) x)

noncomputable def Zg : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, Δ.GuardedReg pr v ∧ y ∈ I.T.up (Co.att v) v)

noncomputable def Zg' : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, Δ.GuardedCon pr v ∧
    (y ∈ I.T.up (Co.att v) v ∨ (Co.Hanging y ∧ (y = v ∨ I.T.par y = v))))

noncomputable def Zreg : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, ¬ Δ.Contracted pr (Δ.cell v) ∧ y ∈ I.T.up (Co.att v) v)

noncomputable def H : Finset (Fin n) := Co.hullV ∪ Δ.Zc ∪ Δ.Zg' pr ∪ Δ.Zreg pr

variable {Δ} (Cm : Cmp I Co)

noncomputable def RP (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P), Cm.ws x

noncomputable def GPreg (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr ∧ Δ.cell x = P), Cm.ws x

noncomputable def GPcon (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr ∧ Δ.cell x = P), Cm.ws x

noncomputable def wBP (P : Δ.Idx) : ℝ :=
  ∑ g ∈ Co.C.G.edgeFinset.filter (MTSPGLE.Inside Δ.nodes P), (Co.C.w g - Cm.Cs.w g)

noncomputable def guardSeg (P : Δ.Idx) (p : Fin Co.m) : Finset (Sym2 (Fin Co.m)) :=
  Co.C.G.edgeFinset.filter (fun f => MTSPGLE.Inside Δ.nodes P f ∧ ∀ z ∈ f, Co.C.dist z p ≤ 6 * Co.r)

def Damaged (P : Δ.Idx) : Prop :=
  ¬ Δ.Contracted pr P ∧ ∃ p, Δ.Port P p ∧ ∑ f ∈ Δ.guardSeg P p, Cm.Cs.w f < 3 * Co.r

def Feasible (P : Δ.Idx) {k : ℕ} (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k) :
    Prop :=
  MTSPRCE.Feasible I.d Co.C Co.q Δ.nodes Δ.cell P t ev ep

def IsKPBound (P : Δ.Idx) (KP : ℝ) : Prop :=
  ∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k),
    Δ.Feasible P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP

end CellDec


structure Frags {n : ℕ} (I : Inst n) (Co : Core I) where
  Sroot : Finset (Fin n)
  Ssplit : Finset (Fin n)
  parR : Fin n → Fin n
  rank : Fin n → ℕ
  hR : ∀ r ∈ Sroot, parR r = r
  hrank : ∀ v, v ∉ Sroot → rank (parR v) < rank v

  hsubT : ∀ v, v ∉ Sroot → s(v, parR v) ∈ I.E

  hbase : Sroot ∪ Ssplit ⊆ Co.S

  hcompat : ∀ v, v ∉ MTSPFRE.Fsplit parR Sroot Ssplit → parR v = I.T.par v

noncomputable def cDam (r ℓ δ μ : ℝ) : ℝ := (36 * r / ℓ + δ) * ℓ / (3 * r - μ)

noncomputable def errBudget (n : ℕ) (M KS r ℓ lam na δ βbuf κ : ℝ) : ℝ :=
  r * (3 * M / ℓ + n * δ) + n * r * (36 * r / ℓ + δ) + 3 * n * r * (6 * lam * r / ℓ + δ) +
    12 * r * (KS / ℓ + κ) + βbuf + n * ℓ / na

end MTSPS8E

end ASM24


section ASM25
-- from Solutions.Sol_GM_maximal_matching_half

namespace MTSPKV

open Finset GraphMatching

section Matching

variable {W : Type*}

theorem isMatching_empty (H : SimpleGraph W) : IsMatching H ∅ := by
  simp [IsMatching]

variable [Fintype W] {H : SimpleGraph W}

theorem card_le_matchingNumber {M : Finset (Sym2 W)} (hM : IsMatching H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ _, hM⟩)

theorem exists_matching_card (H : SimpleGraph W) :
    ∃ M, IsMatching H M ∧ M.card = matchingNumber H := by
  classical
  unfold matchingNumber
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 W))).filter (IsMatching H))
    ⟨∅, mem_filter.2 ⟨mem_univ _, isMatching_empty H⟩⟩ Finset.card
  exact ⟨M, (mem_filter.1 hM).2, h.symm⟩

theorem vcNumber_le {C : Finset W} (hC : IsVC H C) : vcNumber H ≤ C.card := by
  classical
  unfold vcNumber
  exact Nat.find_min' _ ⟨C, hC, rfl⟩

theorem exists_vc_card (H : SimpleGraph W) : ∃ C, IsVC H C ∧ C.card = vcNumber H := by
  classical
  unfold vcNumber
  exact Nat.find_spec (⟨_, univ, isVC_univ H, rfl⟩ : ∃ n, ∃ C : Finset W, IsVC H C ∧ C.card = n)

theorem card_le_sum_of_frac {M : Finset (Sym2 W)} (hM : IsMatching H M) (Y : W → ℝ)
    (hY0 : ∀ x, 0 ≤ Y x) (hY : ∀ x z, H.Adj x z → 1 ≤ Y x + Y z) :
    (M.card : ℝ) ≤ ∑ x, Y x := by
  classical
  let F : Sym2 W → Finset W := fun e => univ.filter (· ∈ e)
  have h1 : ∀ e ∈ M, (1 : ℝ) ≤ ∑ x ∈ F e, Y x := by
    intro e he
    have hE := hM.1 e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : H.Adj a b := hE
      have hne : a ≠ b := hab.ne
      have : F s(a, b) = {a, b} := by
        ext x; simp [F]
      rw [this, sum_pair hne]
      exact hY a b hab
  have hdisj : (M : Set (Sym2 W)).PairwiseDisjoint F := by
    intro e he f hf hef
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [F, mem_filter, mem_univ, true_and] at hx hx'
    exact hM.2 e he f hf hef x hx hx'
  calc (M.card : ℝ) = ∑ _e ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ M, ∑ x ∈ F e, Y x := sum_le_sum h1
    _ = ∑ x ∈ M.biUnion F, Y x := (sum_biUnion hdisj).symm
    _ ≤ ∑ x, Y x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hY0 x)

theorem matching_le_vc {M : Finset (Sym2 W)} {C : Finset W} (hM : IsMatching H M)
    (hC : IsVC H C) : M.card ≤ C.card := by
  classical
  have := card_le_sum_of_frac hM (fun x => if x ∈ C then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num)
    (fun x z hxz => by
      rcases hC x z hxz with h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num)
  rw [sum_boole] at this
  have hC' : (univ.filter (· ∈ C)) = C := by ext; simp
  rw [hC'] at this
  exact_mod_cast this

theorem matchingNumber_le_vcNumber (H : SimpleGraph W) : matchingNumber H ≤ vcNumber H := by
  obtain ⟨M, hM, hMc⟩ := exists_matching_card H
  obtain ⟨C, hC, hCc⟩ := exists_vc_card H
  rw [← hMc, ← hCc]
  exact matching_le_vc hM hC

end Matching

section Konig

variable {V : Type*} [Fintype V]

theorem konig (H : SimpleGraph (Bool × V))
    (hH : ∀ a u b v, H.Adj (a, u) (b, v) → a ≠ b) :
    vcNumber H = matchingNumber H := by
  classical
  let N : Finset V → Finset V := fun A =>
    univ.filter (fun v => ∃ u ∈ A, H.Adj (false, u) (true, v))
  obtain ⟨A, -, hA⟩ := Finset.exists_max_image (univ : Finset (Finset V))
    (fun B => (B.card : ℤ) - (N B).card) univ_nonempty
  have hN0 : N ∅ = ∅ := by ext; simp [N]
  have hk : (N A).card ≤ A.card := by
    have := hA ∅ (mem_univ _)
    simp only [hN0, card_empty, Nat.cast_zero, sub_zero] at this
    omega
  set k := A.card - (N A).card with hkdef

  have hvc : vcNumber H ≤ Fintype.card V - k := by
    let C : Finset (Bool × V) := Aᶜ.image (Prod.mk false) ∪ (N A).image (Prod.mk true)
    have hC : IsVC H C := by
      rintro ⟨a, u⟩ ⟨b, v⟩ huv
      have hab := hH a u b v huv
      cases a <;> cases b
      · exact absurd rfl hab
      · by_cases hu : u ∈ A
        · right; simp only [C, mem_union, mem_image]
          right; exact ⟨v, by simp [N]; exact ⟨u, hu, huv⟩, rfl⟩
        · left; simp only [C, mem_union, mem_image]
          left; exact ⟨u, by simpa using hu, rfl⟩
      · by_cases hv : v ∈ A
        · left; simp only [C, mem_union, mem_image]
          right; exact ⟨u, by simp [N]; exact ⟨v, hv, huv.symm⟩, rfl⟩
        · right; simp only [C, mem_union, mem_image]
          left; exact ⟨v, by simpa using hv, rfl⟩
      · exact absurd rfl hab
    have hcard : C.card ≤ Fintype.card V - A.card + (N A).card := by
      calc C.card ≤ (Aᶜ.image (Prod.mk false)).card + ((N A).image (Prod.mk true)).card :=
            card_union_le _ _
        _ ≤ Aᶜ.card + (N A).card := add_le_add card_image_le card_image_le
        _ = _ := by rw [card_compl]
    have := vcNumber_le hC
    have hAV : A.card ≤ Fintype.card V := card_le_univ A
    omega

  let t : V → Finset (V ⊕ Fin k) := fun u => (N {u}).disjSum univ
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · simp
    have hsub : (N s).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      intro x hx
      rcases x with v | j
      · rw [inl_mem_disjSum] at hx
        simp only [N, mem_filter, mem_univ, true_and] at hx
        obtain ⟨u, hu, huv⟩ := hx
        exact mem_biUnion.2 ⟨u, hu, by simp [t, N, huv]⟩
      · exact mem_biUnion.2 ⟨u0, hu0, by simp [t]⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 : (s.card : ℤ) - (N s).card ≤ A.card - (N A).card := hA s (mem_univ _)
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let h : V → V := fun u => Sum.elim id (fun _ => u) (f u)
  let Q := univ.filter (fun u => (f u).isLeft = true)
  have hQ : ∀ u ∈ Q, f u = Sum.inl (h u) := by
    intro u hu
    simp only [Q, mem_filter, mem_univ, true_and] at hu
    simp only [h]
    rcases hfu : f u with v | j
    · rfl
    · rw [hfu] at hu; simp at hu
  have hQR : Fintype.card V - k ≤ Q.card := by
    have h1 : Q.card + (univ.filter (fun u => ¬ (f u).isLeft = true)).card = univ.card :=
      card_filter_add_card_filter_not (s := (univ : Finset V)) (fun u => (f u).isLeft = true)
    have h2 : (univ.filter (fun u => ¬ (f u).isLeft = true)).card ≤ k := by
      have := card_le_card_of_injOn (s := univ.filter (fun u => ¬ (f u).isLeft = true))
        (t := (univ : Finset (Fin k)).map Function.Embedding.inr) f
        (by
          intro u hu
          have hu : ¬ (f u).isLeft = true := by simpa using hu
          simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range,
            Function.Embedding.inr_apply]
          rcases hfu : f u with v | j
          · rw [hfu] at hu; simp at hu
          · exact ⟨j, rfl⟩)
        (hfinj.injOn)
      simpa using this
    rw [card_univ] at h1
    omega
  let M : Finset (Sym2 (Bool × V)) := Q.image (fun u => s((false, u), (true, h u)))
  have hMcard : M.card = Q.card := by
    apply card_image_of_injOn
    intro u _ u' _ huu
    simp only at huu
    rw [Sym2.eq_iff] at huu
    simp at huu
    exact huu.1
  have hM : IsMatching H M := by
    constructor
    · intro e he
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      have := hft u
      rw [hQ u hu] at this
      simp only [t, inl_mem_disjSum, N, mem_filter, mem_univ, true_and, mem_singleton,
        exists_eq_left] at this
      exact this
    · intro e he e' he' hne x hx hx'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      obtain ⟨u', hu', rfl⟩ := mem_image.1 he'
      have huu : u ≠ u' := by rintro rfl; exact hne rfl
      have hhu : h u ≠ h u' := by
        intro hh
        apply huu
        apply hfinj
        rw [hQ u hu, hQ u' hu', hh]
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h' <;> simp_all
  have := card_le_matchingNumber hM
  have := matchingNumber_le_vcNumber H
  omega


end Konig

section FracVC

variable {V : Type*} [Fintype V]


end FracVC

end MTSPKV

end ASM25


section ASM26
-- from Solutions.PL.Peel

namespace MTSPPL

open Finset GraphMatching

variable {W : Type*} [Fintype W] [DecidableEq W]

def delVerts (H : SimpleGraph W) (R : Finset W) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ x ∉ R ∧ y ∉ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩

lemma card_le_matchingNumber' {H : SimpleGraph W} {M : Finset (Sym2 W)} (hM : IsMatching H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (by simp [hM])

lemma exists_max_matching (H : SimpleGraph W) : ∃ M, IsMatching H M ∧ M.card = matchingNumber H := by
  classical
  unfold matchingNumber
  obtain ⟨M, hM, hc⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 W))).filter (IsMatching H)) ⟨∅, by simp [IsMatching]⟩ Finset.card
  exact ⟨M, (mem_filter.mp hM).2, hc.symm⟩

theorem matchingNumber_delVerts (H : SimpleGraph W) (R : Finset W) :
    matchingNumber H ≤ matchingNumber (delVerts H R) + R.card := by
  classical
  obtain ⟨M, hM, hc⟩ := exists_max_matching H

  set MR := M.filter (fun e => ∃ x ∈ R, x ∈ e)
  set M' := M.filter (fun e => ¬ ∃ x ∈ R, x ∈ e)
  have hsplit : M.card = MR.card + M'.card := by
    exact (Finset.card_filter_add_card_filter_not _).symm

  have hM' : IsMatching (delVerts H R) M' := by
    refine ⟨fun e he => ?_, fun e he f hf hef x hx => hM.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hef x hx⟩
    have heM := (mem_filter.mp he).1
    have hnot := (mem_filter.mp he).2
    have hE := hM.1 e heM
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet] at hE ⊢
      refine ⟨hE, fun ha => hnot ⟨a, ha, Sym2.mem_mk_left a b⟩, fun hb => hnot ⟨b, hb, Sym2.mem_mk_right a b⟩⟩

  have hMR : MR.card ≤ R.card := by
    have : ∀ e ∈ MR, ∃ x ∈ R, x ∈ e := fun e he => (mem_filter.mp he).2
    choose g hgR hge using this
    let g' : MR → R := fun e => ⟨g e.1 e.2, hgR e.1 e.2⟩
    have hinj : Function.Injective g' := by
      intro e f hgf
      simp only [g', Subtype.mk.injEq] at hgf
      by_contra hne
      have hne' : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
      exact hM.2 e.1 (mem_filter.mp e.2).1 f.1 (mem_filter.mp f.2).1 hne' (g e.1 e.2) (hge e.1 e.2)
        (hgf ▸ hge f.1 f.2)
    simpa using Fintype.card_le_of_injective g' hinj
  have := card_le_matchingNumber' hM'
  omega

end MTSPPL

end ASM26


section ASM27
-- from Solutions.PEEL.Peeling

namespace MTSPPEELE

open Finset GraphMatching MTSPPL

variable {W : Type*} [Fintype W] [DecidableEq W]

variable (G : SimpleGraph W) [DecidableRel G.Adj]

def Inv (s : PState W) : Prop :=
  s.X = s.I ∪ s.NI ∧ ∀ i ∈ s.I, ∀ v, G.Adj i v → v ∈ s.NI

omit [Fintype W] [DecidableRel G.Adj] in
lemma inv_init : Inv G (init : PState W) := by simp [Inv, init]

lemma inv_step {s : PState W} (h : Inv G s) (u : W) : Inv G (step G s u) := by
  unfold step
  split_ifs with hu
  · exact h
  · obtain ⟨hX, hN⟩ := h
    refine ⟨?_, ?_⟩
    · show s.X ∪ insert u (nbr G u) = insert u s.I ∪ (s.NI ∪ (nbr G u \ s.X))
      rw [hX]; ext v; simp only [mem_union, mem_insert, mem_sdiff]; tauto
    · intro i hi v hv
      change i ∈ insert u s.I at hi
      change v ∈ s.NI ∪ (nbr G u \ s.X)
      rcases mem_insert.1 hi with rfl | hi
      · by_cases hvX : v ∈ s.X
        · rw [hX] at hvX
          rcases mem_union.1 hvX with hvI | hvN
          · exact absurd (hX ▸ mem_union_right _ (hN v hvI i hv.symm)) hu
          · exact mem_union_left _ hvN
        · exact mem_union_right _ (by simp [nbr, hv, hvX])
      · exact mem_union_left _ (hN i hi v hv)

lemma inv_runFrom : ∀ (T : ℕ) (s : PState W) (f : Fin T → W), Inv G s → Inv G (runFrom G T s f)
  | 0, _, _, h => h
  | T + 1, _, f, h => inv_runFrom T _ _ (inv_step G h (f 0))

lemma inv_run (T : ℕ) (f : Fin T → W) : Inv G (run G T f) :=
  inv_runFrom G T _ f (inv_init G)

omit [Fintype W] [DecidableRel G.Adj] in
lemma delVerts_eq_of_inv {s : PState W} (h : Inv G s) : delVerts G s.X = delVerts G s.NI := by
  ext x y
  show (G.Adj x y ∧ x ∉ s.X ∧ y ∉ s.X) ↔ (G.Adj x y ∧ x ∉ s.NI ∧ y ∉ s.NI)
  rw [h.1]
  constructor
  · rintro ⟨ha, hx, hy⟩
    exact ⟨ha, fun h' => hx (mem_union_right _ h'), fun h' => hy (mem_union_right _ h')⟩
  · rintro ⟨ha, hx, hy⟩
    refine ⟨ha, ?_, ?_⟩
    · simp only [mem_union, not_or]; exact ⟨fun hxI => hy (h.2 x hxI y ha), hx⟩
    · simp only [mem_union, not_or]; exact ⟨fun hyI => hx (h.2 y hyI x ha.symm), hy⟩

omit [DecidableRel G.Adj] in
theorem matchingNumber_le_peel {s : PState W} (h : Inv G s) :
    matchingNumber G ≤ matchingNumber (delVerts G s.X) + s.NI.card := by
  rw [delVerts_eq_of_inv G h]; exact matchingNumber_delVerts G s.NI

omit [DecidableRel G.Adj] in
theorem matchingNumber_peel_add_le {s : PState W} (h : Inv G s) {C : Finset W} (hC : IsVC G C) :
    matchingNumber (delVerts G s.X) + (s.NI ∩ C).card ≤ C.card := by
  obtain ⟨M, hM, hc⟩ := exists_max_matching (delVerts G s.X)
  have hVC : IsVC (delVerts G s.X) (C \ s.X) := by
    rintro x y ⟨ha, hx, hy⟩
    rcases hC x y ha with h' | h'
    · exact Or.inl (mem_sdiff.2 ⟨h', hx⟩)
    · exact Or.inr (mem_sdiff.2 ⟨h', hy⟩)
  have h1 := MTSPKV.matching_le_vc hM hVC
  have hsub : s.NI ∩ C ⊆ C ∩ s.X := fun v hv =>
    mem_inter.2 ⟨(mem_inter.1 hv).2, h.1 ▸ mem_union_right _ (mem_inter.1 hv).1⟩
  have h2 := card_sdiff_add_card_inter C s.X
  have h3 := card_le_card hsub
  omega

def sgn (C : Finset W) (v : W) : ℤ := if v ∈ C then 1 else -1

def phi (C : Finset W) (s : PState W) : ℤ := ∑ v ∈ s.NI, sgn C v

omit [Fintype W] in
lemma sum_sgn (S C : Finset W) : ∑ v ∈ S, sgn C v = ((S ∩ C).card : ℤ) - (S \ C).card := by
  rw [← sum_filter_add_sum_filter_not S (· ∈ C), filter_mem_eq_inter,
    show S.filter (fun v => v ∉ C) = S \ C from by ext; simp]
  have e1 : ∑ x ∈ S ∩ C, sgn C x = ∑ x ∈ S ∩ C, (1 : ℤ) :=
    sum_congr rfl fun v hv => if_pos (mem_inter.1 hv).2
  have e2 : ∑ x ∈ S \ C, sgn C x = ∑ x ∈ S \ C, (-1 : ℤ) :=
    sum_congr rfl fun v hv => if_neg (mem_sdiff.1 hv).2
  rw [e1, e2]
  simp; ring

lemma key_nonneg (X C : Finset W) (hC : IsVC G C) :
    0 ≤ ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v else 0) := by
  set S := ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v else 0) with hS
  have h1 : S = ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C u else 0) := by
    rw [hS, Finset.sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩ rfl rfl
  have h2 : S + S = ∑ u, ∑ v,
      (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v + sgn C u else 0) := by
    nth_rewrite 2 [h1]
    rw [hS, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have h3 : 0 ≤ S + S := by
    rw [h2]
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    split_ifs with h
    · rcases hC u v h.2.2 with hu | hv
      · simp only [sgn, hu, if_true]; split_ifs <;> norm_num
      · simp only [sgn, hv, if_true]; split_ifs <;> norm_num
    · exact le_rfl
  linarith

lemma phi_step {s : PState W} (h : Inv G s) (C : Finset W) (u : W) :
    phi C (step G s u) =
      phi C s + ∑ v, (if u ∉ s.X ∧ v ∉ s.X ∧ G.Adj u v then sgn C v else 0) := by
  unfold step
  split_ifs with hu
  · simp [hu]
  · show ∑ v ∈ s.NI ∪ (nbr G u \ s.X), sgn C v = _
    rw [sum_union]
    · rw [phi, ← sum_filter]
      congr 2
      ext v; simp [nbr, hu, and_comm]
    · rw [disjoint_left]
      intro v hv hv'
      exact (mem_sdiff.1 hv').2 (h.1 ▸ mem_union_right _ hv)

lemma sum_phi_step {s : PState W} (h : Inv G s) {C : Finset W} (hC : IsVC G C) :
    (Fintype.card W : ℤ) * phi C s ≤ ∑ u, phi C (step G s u) := by
  rw [sum_congr rfl (fun u _ => phi_step G h C u), sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have := key_nonneg G s.X C hC
  linarith

omit [DecidableEq W] in
lemma sum_fin_succ {β : Type*} [AddCommMonoid β] (T : ℕ) (g : (Fin (T + 1) → W) → β) :
    ∑ f, g f = ∑ u, ∑ f' : Fin T → W, g (Fin.cons u f') := by
  rw [← Fintype.sum_prod_type' (f := fun u f' => g (Fin.cons u f'))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => W)) _ _ (fun _ => rfl)).symm

lemma sum_phi_runFrom {C : Finset W} (hC : IsVC G C) : ∀ (T : ℕ) (s : PState W), Inv G s →
    (Fintype.card W : ℤ) ^ T * phi C s ≤ ∑ f : Fin T → W, phi C (runFrom G T s f)
  | 0, s, _ => by simp [runFrom]
  | T + 1, s, h => by
    rw [sum_fin_succ]
    simp only [runFrom, Fin.cons_zero, Fin.tail_cons]
    calc (Fintype.card W : ℤ) ^ (T + 1) * phi C s
        = (Fintype.card W : ℤ) ^ T * ((Fintype.card W : ℤ) * phi C s) := by ring
      _ ≤ (Fintype.card W : ℤ) ^ T * ∑ u, phi C (step G s u) :=
          mul_le_mul_of_nonneg_left (sum_phi_step G h hC) (by positivity)
      _ = ∑ u, (Fintype.card W : ℤ) ^ T * phi C (step G s u) := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun u _ => sum_phi_runFrom hC T _ (inv_step G h u)

theorem part3 (T : ℕ) {C : Finset W} (hC : IsVC G C) :
    ∑ f : Fin T → W, ((run G T f).NI \ C).card ≤ ∑ f : Fin T → W, ((run G T f).NI ∩ C).card := by
  have h := sum_phi_runFrom G hC T init (inv_init G)
  have h0 : phi C (init : PState W) = 0 := by simp [phi, init]
  rw [h0, mul_zero] at h
  simp only [run, phi, sum_sgn, sum_sub_distrib] at h ⊢
  have h' : ((∑ f : Fin T → W, ((runFrom G T init f).NI \ C).card : ℕ) : ℤ) ≤
      ((∑ f : Fin T → W, ((runFrom G T init f).NI ∩ C).card : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

omit [DecidableEq W] in
lemma card_tuples (T : ℕ) : Fintype.card (Fin T → W) = Fintype.card W ^ T := by
  simp

theorem part4_upper_vc (T : ℕ) {C : Finset W} (hC : IsVC G C) :
    ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)) ≤
      Fintype.card W ^ T * (2 * C.card) := by
  have hpt : ∀ f : Fin T → W,
      (run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)
        + ((run G T f).NI ∩ C).card ≤ 2 * C.card + ((run G T f).NI \ C).card := by
    intro f
    have h1 := matchingNumber_peel_add_le G (inv_run G T f) hC
    have h2 := card_inter_add_card_sdiff (run G T f).NI C
    omega
  have hsum := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin T → W))) => hpt f)
  have e1 : ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)
        + ((run G T f).NI ∩ C).card) =
      ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X))
        + ∑ f : Fin T → W, ((run G T f).NI ∩ C).card := sum_add_distrib
  have e2 : ∑ f : Fin T → W, (2 * C.card + ((run G T f).NI \ C).card) =
      Fintype.card W ^ T * (2 * C.card) + ∑ f : Fin T → W, ((run G T f).NI \ C).card := by
    rw [sum_add_distrib, sum_const, card_univ, card_tuples, smul_eq_mul]
  have h3 := part3 G T hC
  omega

end MTSPPEELE

end ASM27


section ASM30
-- from Solutions.PK.Base

namespace MTSPPK
open Finset CombOpt.SpanningTree MetricTSPSublinear

variable {n : ℕ}

abbrev gr (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))

noncomputable def ofWalk {G : SimpleGraph (Fin n)} :
    {u v : Fin n} → G.Walk u v → (DoublingMST.completeGraph n).Walk u v
  | _, _, SimpleGraph.Walk.nil => Graph.Walk.nil _
  | u, _, SimpleGraph.Walk.cons (v := w) _ p => Graph.Walk.cons s(u, w) rfl (ofWalk p)



noncomputable def toWalk (G : SimpleGraph (Fin n)) :
    {u v : Fin n} → (p : (DoublingMST.completeGraph n).Walk u v) →
      (∀ e ∈ p.edges, e ∈ G.edgeSet) → G.Walk u v
  | _, _, Graph.Walk.nil _, _ => SimpleGraph.Walk.nil
  | _, _, Graph.Walk.cons e h p, hp =>
      SimpleGraph.Walk.cons
        (by
          have he : e ∈ G.edgeSet := hp e (by simp [Graph.Walk.edges])
          have h' : e = _ := h
          rw [h'] at he
          exact (SimpleGraph.mem_edgeSet G).mp he)
        (toWalk G p (fun e' he' => hp e' (by simp [Graph.Walk.edges, he'])))













section Roots
variable {R : Finset (Fin n)} {F : Finset (Sym2 (Fin n))}







end Roots





end MTSPPK

end ASM30


section ASM31
-- from Solutions.PW.Gen

namespace MTSPPW
open Finset CombOpt.SpanningTree MetricTSPSublinear MTSPPK

variable {n : ℕ}

noncomputable def key (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ ×ₗ ℕ :=
  toLex (DoublingMST.edgeCost d e, c e)

section
variable {c : Sym2 (Fin n) → ℕ}



end

noncomputable def below (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  by classical exact univ.filter fun f => key c d f < key c d e


def conn (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x y : Fin n) : Prop :=
  (gr (S ∪ R.sym2)).Reachable x y

def rooted (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x : Fin n) : Prop :=
  ∃ r ∈ R, (gr S).Reachable x r









noncomputable def kruskalRooted (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  by classical exact
    univ.filter fun e => ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below c d e) a b

section Kruskal
variable {c : Sym2 (Fin n) → ℕ} {d : Fin n → Fin n → ℝ} {R : Finset (Fin n)}











end Kruskal

section Published
variable (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n)




end Published

end MTSPPW

end ASM31


section ASM34
-- from Solutions.S9v2.I_Forest

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section IForest
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma I_d_nonneg (hd : DoublingMST.IsMetric d) (x y : Fin n) : 0 ≤ d x y := by
  have h1 := hd.2.2 x y x
  have h2 := (hd.1 x x).2 rfl
  rw [hd.2.1 y x] at h1; linarith

lemma I_edgeCost_nonneg (hd : DoublingMST.IsMetric d) (e : Sym2 (Fin n)) :
    0 ≤ DoublingMST.edgeCost d e := by
  induction e using Sym2.ind with
  | h x y =>
    simp only [DoublingMST.edgeCost, Sym2.lift_mk]
    exact le_min (I_d_nonneg hd x y) (I_d_nonneg hd y x)


theorem I_mst_nonneg (hd : DoublingMST.IsMetric d) : 0 ≤ DoublingMST.mstWeight d := by
  unfold DoublingMST.mstWeight
  apply Real.sInf_nonneg
  rintro w ⟨T, -, rfl⟩
  exact Finset.sum_nonneg fun e _ => I_edgeCost_nonneg hd e


















end IForest

end MTSPS9E

end ASM34


section ASM35
-- from Solutions.SMP.Cheb

set_option linter.unusedSimpArgs false

open scoped Classical

namespace MTSPSMP
open Finset

noncomputable def tmean {K : ℕ} (X : Fin K → ℝ) : ℝ := (∑ x, X x) / K

noncomputable def tvar {K : ℕ} (X : Fin K → ℝ) : ℝ := (∑ x, (X x - tmean X) ^ 2) / K








end MTSPSMP

end ASM35


section ASM36
-- from Solutions.S9v2.I_Ahat

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section IAhat
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

lemma I_outcome_run {P : Par} {Mhat : ℝ} {ωb : ΩB P n} {St : Stage n}
    (hSt : outcome P d Mhat ωb = .run St) :
    St.Sroot = Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∧ St.Sroot.Nonempty ∧
      St.parR = parR d St.Sroot ∧ St.σ = P.ε * Mhat / (100 * n) ∧
      ∃ z ∈ St.Sroot, St.tree = ftree St.Sroot (parR d St.Sroot) z := by
  simp only [outcome] at hSt
  split_ifs at hSt with hR
  generalize hl : loop P d Mhat P.fuel _ 0 = l at hSt
  cases l with
  | early w => cases hSt
  | fail => cases hSt
  | fin S N k => cases hSt; exact ⟨rfl, hR.1, rfl, rfl, _, Finset.min'_mem _ hR.1, rfl⟩

section Frag
variable {Co : ACore n} (Δ : ACells Co) (St : Stage n)








noncomputable def I_W (j : Δ.FIdx d St) : ℝ := ∑ u ∈ j.1, d u (St.parR u)




variable {Ω' : Type*}



end Frag

section IS
variable (m : ℕ) (b f : Fin n → ℝ)

noncomputable def I_prefLt (v : Fin n) : ℝ := ∑ u ∈ univ.filter (fun u : Fin n => u < v), b u












end IS

lemma I_lg_pos (n : ℕ) : 1 ≤ lg n := by
  unfold lg
  exact Nat.succ_le_of_lt (Nat.clog_pos one_lt_two (by omega))

lemma I_npow_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ npow n x := by
  unfold npow
  exact one_le_zpow₀ (by norm_num) (Int.ceil_nonneg (mul_nonneg hx (Nat.cast_nonneg _)))

lemma I_npow_pos (x : ℝ) : 0 < npow n x := by
  unfold npow; exact zpow_pos (by norm_num) _





lemma I_amax_le (ε : ℝ) : amax ε ≤ 1 / 10 ^ 6 := by
  unfold amax
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma I_n_big {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : 2 ^ 20 ≤ n := by
  have ha6 : a ≤ 1 / 10 ^ 6 := ha'.trans (I_amax_le ε)
  have hεa : ε * a ≤ 1 / 10 ^ 13 := by
    calc ε * a ≤ 1 / 10 ^ 7 * (1 / 10 ^ 6) := mul_le_mul hε7 ha6 ha.le (by positivity)
      _ = 1 / 10 ^ 13 := by norm_num
  have hinv : (10 : ℝ) ^ 13 ≤ 1 / (ε * a) := by
    rw [le_div_iff₀ (by positivity)]
    calc (10 : ℝ) ^ 13 * (ε * a) ≤ 10 ^ 13 * (1 / 10 ^ 13) :=
          mul_le_mul_of_nonneg_left hεa (by positivity)
      _ = 1 := by norm_num
  have hexp : (1 : ℝ) ≤ 1000 / a := by
    rw [le_div_iff₀ ha]; linarith
  have hbase : (1 : ℝ) ≤ 1 / (ε * a) := le_trans (by norm_num) hinv
  have hpow : (2 : ℝ) ^ 20 ≤ (1 / (ε * a)) ^ (1000 / a) := by
    calc (2 : ℝ) ^ 20 ≤ 10 ^ 13 := by norm_num
      _ ≤ 1 / (ε * a) := hinv
      _ = (1 / (ε * a)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase hexp
  have h1 : ((2 ^ 20 : ℕ) : ℝ) ≤ ((Par.std ε a).n0 : ℝ) := by
    have : (2 : ℝ) ^ 20 ≤ ((Par.std ε a).n0 : ℝ) := hpow.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h2 : (2 ^ 20 : ℕ) ≤ (Par.std ε a).n0 := by exact_mod_cast h1
  exact h2.trans hn





end IAhat

end MTSPS9E

end ASM36


section ASM89
-- from Solutions.S9v2.L_TauProb

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset

section LProb
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma L_sum_pi_prod {r : ℕ} (h : Fin r → α → ℝ) :
    ∑ u : Fin r → α, ∏ k, h k (u k) = ∏ k, ∑ x, h k x := (Fintype.prod_sum h).symm

lemma L_sum_coord {r : ℕ} (h : α → ℝ) (i : Fin r) :
    ∑ u : Fin r → α, h (u i) = (Fintype.card α : ℝ) ^ (r - 1) * ∑ x, h x := by
  have e : ∀ u : Fin r → α, h (u i) = ∏ k, (if k = i then h (u k) else 1) := by
    intro u; rw [prod_ite_eq' univ i]; simp
  simp_rw [e]
  rw [L_sum_pi_prod (fun k x => if k = i then h x else 1)]
  have : ∀ k, (∑ x : α, if k = i then h x else 1) =
      if k = i then ∑ x, h x else (Fintype.card α : ℝ) := by
    intro k; split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite, filter_eq' univ i, prod_const, prod_const]
  simp only [mem_univ, if_true, card_singleton, pow_one]
  have hc : (univ.filter (fun x : Fin r => ¬x = i)).card = r - 1 := by
    rw [filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hc, mul_comm]

lemma L_cross_zero {r : ℕ} (Y : α → ℝ) (hY : ∑ x, Y x = 0) (i j : Fin r) (hij : i ≠ j) :
    ∑ u : Fin r → α, Y (u i) * Y (u j) = 0 := by
  have e : ∀ u : Fin r → α, Y (u i) * Y (u j) =
      ∏ k, ((if k = i then Y (u k) else 1) * (if k = j then Y (u k) else 1)) := by
    intro u
    rw [prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [L_sum_pi_prod (fun k x => (if k = i then Y x else 1) * (if k = j then Y x else 1))]
  apply prod_eq_zero (mem_univ i)
  simp [hij, hY]

lemma L_second_moment {r : ℕ} (Y : α → ℝ) (hY : ∑ x, Y x = 0) :
    ∑ u : Fin r → α, (∑ i, Y (u i)) ^ 2 =
      r * ((Fintype.card α : ℝ) ^ (r - 1) * ∑ x, Y x ^ 2) := by
  have e : ∀ u : Fin r → α, (∑ i, Y (u i)) ^ 2 = ∑ i, ∑ j, Y (u i) * Y (u j) := by
    intro u; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [sum_comm]
  have h2 : ∀ i : Fin r, ∑ u : Fin r → α, ∑ j, Y (u i) * Y (u j) =
      ∑ u : Fin r → α, Y (u i) ^ 2 := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    rw [sum_eq_zero (fun j hj => L_cross_zero Y hY i j (ne_of_mem_erase hj).symm), add_zero]
    simp [sq]
  simp_rw [h2, L_sum_coord (fun x => Y x ^ 2)]
  simp

noncomputable def L_cnt {s : ℕ} (u : Fin s → α) (S : Finset α) : ℕ :=
  (univ.filter (fun i => u i ∈ S)).card

lemma L_cnt_eq {s : ℕ} (u : Fin s → α) (S : Finset α) :
    (L_cnt u S : ℝ) = ∑ i, (if u i ∈ S then (1 : ℝ) else 0) := by
  unfold L_cnt
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma L_sum_ind (S : Finset α) : ∑ x : α, (if x ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

lemma L_count_sum {s : ℕ} (S : Finset α) :
    ∑ u : Fin s → α, (L_cnt u S : ℝ) = s * ((Fintype.card α : ℝ) ^ (s - 1) * S.card) := by
  simp_rw [L_cnt_eq]
  rw [sum_comm]
  simp_rw [L_sum_coord (fun x => if x ∈ S then (1 : ℝ) else 0), L_sum_ind]
  simp

lemma L_count_mean {s : ℕ} (hs : 0 < s) [Nonempty α] (S : Finset α) :
    ∑ u : Fin s → α, (Fintype.card α : ℝ) / s * (L_cnt u S : ℝ) =
      (Fintype.card α : ℝ) ^ s * S.card := by
  rw [← mul_sum, L_count_sum]
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hKs : (Fintype.card α : ℝ) ^ s = Fintype.card α * (Fintype.card α : ℝ) ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hKs]; field_simp

lemma L_count_sq {s : ℕ} (hs : 0 < s) [Nonempty α] (S : Finset α) :
    ∑ u : Fin s → α, ((Fintype.card α : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 ≤
      (Fintype.card α : ℝ) ^ s * (Fintype.card α * S.card / s) := by
  have hK : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card α : ℝ) with hKdef
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set p : ℝ := S.card / K
  set Y : α → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - p with hY
  have hYs : ∑ x, Y x = 0 := by
    simp only [hY, sum_sub_distrib, L_sum_ind, sum_const, card_univ, nsmul_eq_mul, p]
    rw [← hKdef]; field_simp; ring
  have hY2 : ∑ x, Y x ^ 2 ≤ S.card := by
    have e : ∀ x, Y x ^ 2 = (1 - 2 * p) * (if x ∈ S then (1 : ℝ) else 0) + p ^ 2 := by
      intro x; simp only [hY]; split_ifs <;> ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, L_sum_ind, sum_const, card_univ, nsmul_eq_mul, ← hKdef]
    have hp : p * K = S.card := by simp only [p]; field_simp
    have hp0 : 0 ≤ p := by positivity
    nlinarith
  have hrew : ∀ u : Fin s → α, K / s * (L_cnt u S : ℝ) - S.card = K / s * ∑ i, Y (u i) := by
    intro u
    simp only [hY, sum_sub_distrib, L_cnt_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, p]
    field_simp
  simp_rw [hrew, mul_pow]
  rw [← mul_sum, L_second_moment Y hYs]
  have hKs : K ^ s = K * K ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hKs]
  have h0 : (0 : ℝ) ≤ K ^ (s - 1) := by positivity
  calc (K / s) ^ 2 * (s * (K ^ (s - 1) * ∑ x, Y x ^ 2))
      = K * K ^ (s - 1) * (K * (∑ x, Y x ^ 2) / s) := by field_simp
    _ ≤ K * K ^ (s - 1) * (K * S.card / s) := by gcongr

end LProb

section LCheb
variable {β : Type*} [Fintype β]

noncomputable def L_mean (Y : β → ℝ) : ℝ := (∑ x, Y x) / Fintype.card β

noncomputable def L_var (Y : β → ℝ) : ℝ := (∑ x, (Y x - L_mean Y) ^ 2) / Fintype.card β

lemma L_var_le [Nonempty β] (Y : β → ℝ) (c : ℝ) :
    L_var Y ≤ (∑ x, (Y x - c) ^ 2) / Fintype.card β := by
  have hK : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  unfold L_var
  apply div_le_div_of_nonneg_right _ hK.le
  set μ := L_mean Y
  have hμ : ∑ x, (Y x - μ) = 0 := by
    simp only [μ, L_mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  have e : ∀ x, (Y x - c) ^ 2 = (Y x - μ) ^ 2 + 2 * (μ - c) * (Y x - μ) + (μ - c) ^ 2 := by
    intro x; ring
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hμ]
  have : 0 ≤ ∑ x : β, (μ - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem L_cheb [Nonempty β] (r : ℕ) (hr : 0 < r) (Y : β → ℝ) (a : ℝ) (ha : 0 < a) :
    ((univ.filter (fun w : Fin r → β => a ≤ |(∑ i, Y (w i)) / r - L_mean Y|)).card : ℝ) ≤
      (Fintype.card β : ℝ) ^ r * L_var Y / (r * a ^ 2) := by
  have hK' : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set μ := L_mean Y
  set Z : β → ℝ := fun x => Y x - μ with hZdef
  have hZsum : ∑ x, Z x = 0 := by
    simp only [hZdef, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, μ, L_mean]
    field_simp; ring
  have hZ : ∀ w : Fin r → β, (∑ i, Y (w i)) / r - μ = (∑ i, Z (w i)) / r := by
    intro w
    simp only [hZdef, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsm := L_second_moment (r := r) Z hZsum
  set S := univ.filter (fun w : Fin r → β => a ≤ |(∑ i, Y (w i)) / r - μ|)
  have hmark : (S.card : ℝ) * (r * a) ^ 2 ≤ ∑ w : Fin r → β, (∑ i, Z (w i)) ^ 2 := by
    calc (S.card : ℝ) * (r * a) ^ 2 = ∑ _w ∈ S, (r * a) ^ 2 := by simp
      _ ≤ ∑ w ∈ S, (∑ i, Z (w i)) ^ 2 := by
          apply sum_le_sum
          intro w hw
          have hw' := (mem_filter.mp hw).2
          rw [hZ w, abs_div, abs_of_pos hr', le_div_iff₀ hr'] at hw'
          rw [← sq_abs (∑ i, Z (w i))]
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hvar : (∑ x, Z x ^ 2) = Fintype.card β * L_var Y := by
    simp only [L_var, hZdef, μ]; field_simp
  rw [hsm, hvar] at hmark
  have hKr : (Fintype.card β : ℝ) ^ (r - 1) * Fintype.card β = (Fintype.card β : ℝ) ^ r := by
    rw [← pow_succ]; congr 1; omega
  rw [le_div_iff₀ (by positivity)]
  calc (S.card : ℝ) * (r * a ^ 2) = (S.card : ℝ) * (r * a) ^ 2 / r := by field_simp
    _ ≤ r * ((Fintype.card β : ℝ) ^ (r - 1) * (Fintype.card β * L_var Y)) / r := by gcongr
    _ = (Fintype.card β : ℝ) ^ r * L_var Y := by rw [← hKr]; field_simp

lemma L_prob_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (p : B → Prop) :
    prob (fun x : A × B => p x.2) = prob p := by
  unfold prob
  have : (univ.filter (fun x : A × B => p x.2)) = (univ : Finset A) ×ˢ (univ.filter p) := by
    ext x; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

end LCheb

end MTSPS9E

end ASM89


section ASM90
-- from Solutions.S9v2.L_TauGraph

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

section LGraph

lemma L_inMIS_eq_true {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (π : Equiv.Perm (Fin m))
    (v : Fin m) :
    RandomGreedyMIS.inMIS G π v = true ↔
      ∀ w, G.Adj v w → π w < π v → RandomGreedyMIS.inMIS G π w = false := by
  rw [RandomGreedyMIS.inMIS]
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h w hw hlt
    have := h w
    rw [dif_pos ⟨hw, hlt⟩] at this
    simpa using this
  · intro h w
    split_ifs with hw
    · simpa using h w hw.1 hw.2
    · rfl

variable {N : ℕ}

theorem L_gm_isMatching (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin H.edgeFinset.card)) : IsMatching H (RandomGreedyMIS.GM H σ) := by
  constructor
  · intro f hf
    obtain ⟨i, -, rfl⟩ := mem_image.1 hf
    exact SimpleGraph.mem_edgeFinset.1 (RandomGreedyMIS.edgeEnum H i).2
  · intro f hf g hg hfg x hxf hxg
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hf
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hg
    have hij : i ≠ j := fun h => hfg (h ▸ rfl)
    have hi' := (mem_filter.1 hi).2
    have hj' := (mem_filter.1 hj).2
    have hadj : (RandomGreedyMIS.lineGraph H).Adj i j := ⟨hij, x, hxf, hxg⟩
    rcases lt_or_gt_of_ne (σ.injective.ne hij) with h | h
    · have := (L_inMIS_eq_true (RandomGreedyMIS.lineGraph H) σ j).1 hj' i hadj.symm h
      rw [hi'] at this; exact Bool.noConfusion this
    · have := (L_inMIS_eq_true (RandomGreedyMIS.lineGraph H) σ i).1 hi' j hadj h
      rw [hj'] at this; exact Bool.noConfusion this

theorem L_gm_maximal (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin H.edgeFinset.card)) :
    ∀ f ∈ H.edgeSet, ∃ g ∈ RandomGreedyMIS.GM H σ, ∃ x, x ∈ f ∧ x ∈ g := by
  intro f hf
  have hf' : f ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 hf
  set i := (RandomGreedyMIS.edgeEnum H).symm ⟨f, hf'⟩ with hi
  have hei : ((RandomGreedyMIS.edgeEnum H i : H.edgeFinset) : Sym2 (Fin N)) = f := by simp [hi]
  by_cases h : RandomGreedyMIS.inMIS (RandomGreedyMIS.lineGraph H) σ i = true
  · refine ⟨f, mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, hei⟩, ?_⟩
    induction f using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
  · rw [L_inMIS_eq_true] at h
    push Not at h
    obtain ⟨w, hadj, -, hw⟩ := h
    simp only [Bool.not_eq_false] at hw
    obtain ⟨-, x, hx1, hx2⟩ := hadj
    exact ⟨_, mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩, x, hei ▸ hx1, hx2⟩

noncomputable def L_nonIso (G : SimpleGraph (Fin N)) : Finset (Fin N) :=
  univ.filter (fun u => ∃ v, G.Adj u v)

noncomputable def L_matched (M : Finset (Sym2 (Fin N))) : Finset (Fin N) :=
  univ.filter (fun x => ∃ e ∈ M, x ∈ e)

lemma L_matched_card_le (M : Finset (Sym2 (Fin N))) : (L_matched M).card ≤ 2 * M.card := by
  let F : Sym2 (Fin N) → Finset (Fin N) := fun e => univ.filter (· ∈ e)
  have hsub : L_matched M ⊆ M.biUnion F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.2 ⟨e, he, by simp [F, hxe]⟩
  have hF : ∀ e ∈ M, (F e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      calc (F s(a, b)).card ≤ ({a, b} : Finset (Fin N)).card := by
            apply card_le_card; intro x; simp [F]
        _ ≤ 2 := card_le_two
  calc (L_matched M).card ≤ (M.biUnion F).card := card_le_card hsub
    _ ≤ ∑ e ∈ M, (F e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := sum_le_sum hF
    _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma L_matched_sub {H : SimpleGraph (Fin N)} {M : Finset (Sym2 (Fin N))}
    (hM : ∀ e ∈ M, e ∈ H.edgeSet) : L_matched M ⊆ L_nonIso H := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
  have hE := hM e he
  simp only [L_nonIso, mem_filter, mem_univ, true_and]
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact ⟨b, hE⟩
    · exact ⟨a, hE.symm⟩

lemma L_matched_vc {H : SimpleGraph (Fin N)} {M : Finset (Sym2 (Fin N))}
    (hmax : ∀ f ∈ H.edgeSet, ∃ g ∈ M, ∃ x, x ∈ f ∧ x ∈ g) : IsVC H (L_matched M) := by
  intro x y hxy
  obtain ⟨g, hg, w, hw, hwg⟩ := hmax s(x, y) hxy
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · left; exact mem_filter.2 ⟨mem_univ _, g, hg, hwg⟩
  · right; exact mem_filter.2 ⟨mem_univ _, g, hg, hwg⟩

theorem L_gm_matched (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin H.edgeFinset.card)) :
    matchingNumber H ≤ (L_matched (RandomGreedyMIS.GM H σ)).card ∧
      (L_matched (RandomGreedyMIS.GM H σ)).card ≤ 2 * matchingNumber H ∧
      L_matched (RandomGreedyMIS.GM H σ) ⊆ L_nonIso H := by
  have hM := L_gm_isMatching H σ
  refine ⟨?_, ?_, L_matched_sub hM.1⟩
  · obtain ⟨M0, hM0, hc⟩ := MTSPPL.exists_max_matching H
    rw [← hc]
    exact MTSPKV.matching_le_vc hM0 (L_matched_vc (L_gm_maximal H σ))
  · exact (L_matched_card_le _).trans (Nat.mul_le_mul_left 2 (MTSPPL.card_le_matchingNumber' hM))

lemma L_mu_mono {G₁ G₂ : SimpleGraph (Fin N)} (h : ∀ u v, G₁.Adj u v → G₂.Adj u v) :
    matchingNumber G₁ ≤ matchingNumber G₂ := by
  obtain ⟨M, hM, hc⟩ := MTSPPL.exists_max_matching G₁
  rw [← hc]
  refine MTSPPL.card_le_matchingNumber' ⟨fun e he => ?_, hM.2⟩
  have := hM.1 e he
  induction e using Sym2.ind with
  | h a b => exact h a b this

theorem L_konig_side (G : SimpleGraph (Fin N)) (side : Fin N → Bool)
    (hs : ∀ u v, G.Adj u v → side u ≠ side v) : ∃ C, IsVC G C ∧ C.card ≤ matchingNumber G := by
  let H' : SimpleGraph (Bool × Fin N) :=
    { Adj := fun p q => G.Adj p.2 q.2 ∧ p.1 = side p.2 ∧ q.1 = side q.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hH : ∀ a u b v, H'.Adj (a, u) (b, v) → a ≠ b := by
    rintro a u b v ⟨h1, h2, h3⟩
    simp only at h2 h3
    rw [h2, h3]; exact hs u v h1
  have hk := MTSPKV.konig H' hH
  obtain ⟨C', hC', hCc⟩ := MTSPKV.exists_vc_card H'
  refine ⟨C'.image Prod.snd, ?_, ?_⟩
  · intro u v huv
    rcases hC' (side u, u) (side v, v) ⟨huv, rfl, rfl⟩ with h | h
    · left; exact mem_image.2 ⟨_, h, rfl⟩
    · right; exact mem_image.2 ⟨_, h, rfl⟩
  ·
    let ι : Fin N → Bool × Fin N := fun x => (side x, x)
    have hvert : ∀ e' ∈ H'.edgeSet, ∀ p ∈ e', p = ι p.2 := by
      intro e' he' p hp
      induction e' using Sym2.ind with
      | h a b =>
        have hab : H'.Adj a b := he'
        rcases Sym2.mem_iff.mp hp with rfl | rfl
        · exact Prod.ext hab.2.1 rfl
        · exact Prod.ext hab.2.2 rfl
    have hback : ∀ e' ∈ H'.edgeSet, Sym2.map ι (Sym2.map Prod.snd e') = e' := by
      intro e' he'
      have hv := hvert e' he'
      induction e' using Sym2.ind with
      | h a b =>
        simp only [Sym2.map_mk]
        rw [← hv a (Sym2.mem_mk_left a b), ← hv b (Sym2.mem_mk_right a b)]
    obtain ⟨M', hM', hc'⟩ := MTSPPL.exists_max_matching H'
    have hinj : Set.InjOn (Sym2.map Prod.snd) (M' : Set (Sym2 (Bool × Fin N))) := by
      intro e he f hf hef
      rw [← hback e (hM'.1 e he), ← hback f (hM'.1 f hf), hef]
    have hMG : IsMatching G (M'.image (Sym2.map Prod.snd)) := by
      constructor
      · intro e he
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        have hE := hM'.1 e' he'
        induction e' using Sym2.ind with
        | h a b => exact hE.1
      · intro e he f hf hef x hxe hxf
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        obtain ⟨f', hf', rfl⟩ := mem_image.1 hf
        have hne : e' ≠ f' := fun h => hef (h ▸ rfl)
        obtain ⟨p, hp, hpx⟩ := Sym2.mem_map.mp hxe
        obtain ⟨q, hq, hqx⟩ := Sym2.mem_map.mp hxf
        have hp' := hvert e' (hM'.1 e' he') p hp
        have hq' := hvert f' (hM'.1 f' hf') q hq
        have : p = q := by rw [hp', hq', hpx, hqx]
        exact hM'.2 e' he' f' hf' hne p hp (this ▸ hq)
    have h1 := MTSPPL.card_le_matchingNumber' hMG
    rw [card_image_of_injOn hinj, hc'] at h1
    calc (C'.image Prod.snd).card ≤ C'.card := card_image_le
      _ = matchingNumber H' := hCc.trans hk
      _ ≤ matchingNumber G := h1

lemma L_NI_nonIso_from (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ (T : ℕ) (s : MTSPPEELE.PState (Fin N)) (f : Fin T → Fin N),
      (s.NI ⊆ L_nonIso G) → (MTSPPEELE.runFrom G T s f).NI ⊆ L_nonIso G
  | 0, _, _, h => h
  | T + 1, s, f, h => by
    apply L_NI_nonIso_from G T
    unfold MTSPPEELE.step
    split_ifs
    · exact h
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact h hv
      · have : G.Adj (f 0) v := by
          have := (mem_sdiff.mp hv).1
          simpa [MTSPPEELE.nbr] using this
        simp only [L_nonIso, mem_filter, mem_univ, true_and]
        exact ⟨f 0, this.symm⟩

lemma L_NI_nonIso (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {T : ℕ} (f : Fin T → Fin N) :
    (MTSPPEELE.run G T f).NI ⊆ L_nonIso G :=
  L_NI_nonIso_from G T _ f (by simp [MTSPPEELE.init])



end LGraph

end MTSPS9E

end ASM90


section ASM91
-- from Solutions.S9v2.L_TauZ

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

section LZ

lemma L_min_ge (U c y δ : ℝ) (hc : c ≤ U) (hδ : 0 < δ) :
    c / 2 - (y - c / 2) ^ 2 / δ - δ / 4 ≤ min (U / 2) y := by
  have h1 : 0 ≤ (y - c / 2 + δ / 2) ^ 2 / δ := by positivity
  have h2 : (y - c / 2 + δ / 2) ^ 2 / δ = (y - c / 2) ^ 2 / δ + δ / 4 + (y - c / 2) := by
    field_simp; ring
  have h3 : 0 ≤ (y - c / 2) ^ 2 / δ := by positivity
  rcases min_cases (U / 2) y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

lemma L_min_sq_le (U c y : ℝ) (hc : c ≤ U) : (min (U / 2) y - c / 2) ^ 2 ≤ (y - c / 2) ^ 2 := by
  rcases min_cases (U / 2) y with ⟨h, h'⟩ | ⟨h, _⟩
  · rw [h]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [h]

variable {N : ℕ}

lemma L_cnt_mean_fin {s : ℕ} (hs : 0 < s) (hN : 0 < N) (S : Finset (Fin N)) :
    ∑ u : Fin s → Fin N, (N : ℝ) / s * (L_cnt u S : ℝ) = (N : ℝ) ^ s * S.card := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := L_count_mean (α := Fin N) hs S
  simpa using this

lemma L_cnt_sq_fin {s : ℕ} (hs : 0 < s) (hN : 0 < N) (S : Finset (Fin N)) :
    ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 ≤
      (N : ℝ) ^ s * (N * S.card / s) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := L_count_sq (α := Fin N) hs S
  simpa using this

noncomputable def L_mu {s : ℕ} (U : ℝ) (u : Fin s → Fin N) (S : Finset (Fin N)) : ℝ :=
  min (U / 2) ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ))

lemma L_mu_le_half {s : ℕ} (U : ℝ) (u : Fin s → Fin N) (S : Finset (Fin N)) :
    L_mu U u S ≤ (N : ℝ) / s * (L_cnt u S : ℝ) / 2 := by
  unfold L_mu
  refine (min_le_right _ _).trans (le_of_eq ?_)
  rw [mul_comm (2 : ℝ)]; ring

lemma L_mu_sum_le {s : ℕ} (hs : 0 < s) (hN : 0 < N) (U : ℝ) (S : Finset (Fin N)) :
    ∑ u : Fin s → Fin N, L_mu U u S ≤ (N : ℝ) ^ s * (S.card / 2) := by
  calc ∑ u : Fin s → Fin N, L_mu U u S ≤ ∑ u : Fin s → Fin N, (N : ℝ) / s * (L_cnt u S : ℝ) / 2 :=
        sum_le_sum fun u _ => L_mu_le_half U u S
    _ = (N : ℝ) ^ s * (S.card / 2) := by rw [← sum_div, L_cnt_mean_fin hs hN]; ring

lemma L_mu_sq_eq {s : ℕ} (u : Fin s → Fin N) (S : Finset (Fin N)) :
    ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ) - S.card / 2) ^ 2 =
      ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 / 4 := by
  rw [div_mul_eq_mul_div, mul_comm (2 : ℝ) s, ← div_div, div_mul_eq_mul_div]
  ring

lemma L_mu_sum_ge {s : ℕ} (hs : 0 < s) (hN : 0 < N) {U : ℝ} (S : Finset (Fin N))
    (hc : (S.card : ℝ) ≤ U) {δ : ℝ} (hδ : 0 < δ) :
    (N : ℝ) ^ s * (S.card / 2 - N * U / (4 * s * δ) - δ / 4) ≤ ∑ u : Fin s → Fin N, L_mu U u S := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpt : ∀ u : Fin s → Fin N, (S.card : ℝ) / 2 -
      ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 / 4 / δ - δ / 4 ≤ L_mu U u S := by
    intro u
    have := L_min_ge U S.card ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ)) δ hc hδ
    rw [L_mu_sq_eq] at this
    exact this
  have hsum := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin s → Fin N))) => hpt u
  have hsq := L_cnt_sq_fin hs hN S
  have hcard : (Fintype.card (Fin s → Fin N) : ℝ) = (N : ℝ) ^ s := by simp
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, hcard, ← sum_div, ← sum_div] at hsum
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hNs : (0 : ℝ) ≤ (N : ℝ) ^ s := by positivity
  have hb : (∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2) / 4 / δ ≤
      (N : ℝ) ^ s * (N * U / (4 * s * δ)) := by
    rw [div_div, div_le_iff₀ (by positivity)]
    calc ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2
        ≤ (N : ℝ) ^ s * (N * S.card / s) := hsq
      _ ≤ (N : ℝ) ^ s * (N * U / s) := by gcongr
      _ = (N : ℝ) ^ s * (N * U / (4 * s * δ)) * (4 * δ) := by field_simp
  nlinarith

lemma L_mu_sq_sum {s : ℕ} (hs : 0 < s) (hN : 0 < N) {U : ℝ} (S : Finset (Fin N))
    (hc : (S.card : ℝ) ≤ U) :
    ∑ u : Fin s → Fin N, (L_mu U u S - S.card / 2) ^ 2 ≤ (N : ℝ) ^ s * (N * U / (4 * s)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc ∑ u : Fin s → Fin N, (L_mu U u S - S.card / 2) ^ 2
      ≤ ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 / 4 := by
        refine sum_le_sum fun u _ => ?_
        rw [← L_mu_sq_eq]; exact L_min_sq_le U _ _ hc
    _ = (∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2) / 4 := by
        rw [sum_div]
    _ ≤ (N : ℝ) ^ s * (N * S.card / s) / 4 := by gcongr; exact L_cnt_sq_fin hs hN S
    _ ≤ (N : ℝ) ^ s * (N * U / s) / 4 := by gcongr
    _ = (N : ℝ) ^ s * (N * U / (4 * s)) := by field_simp

lemma L_nI_sq_sum {s : ℕ} (hs : 0 < s) (hN : 0 < N) {U : ℝ} (S : Finset (Fin N))
    (hc : (S.card : ℝ) ≤ U) :
    ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 ≤ (N : ℝ) ^ s * (N * U / s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc _ ≤ (N : ℝ) ^ s * (N * S.card / s) := L_cnt_sq_fin hs hN S
    _ ≤ (N : ℝ) ^ s * (N * U / s) := by gcongr

variable {T mR sV sN : ℕ}

abbrev L_Ω (N T mR sV sN : ℕ) : Type :=
  (Fin T → Fin N) × (Sym2 (Fin N) → Fin (2 ^ mR)) × (Fin sV → Fin N) × (Fin sN → Fin N)

variable (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) (U : ℝ)

noncomputable def L_S (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) : Finset (Fin N) :=
  L_matched (rgmm (peelH G pot thr f) ρ)

noncomputable def L_NI (f : Fin T → Fin N) : Finset (Fin N) := (MTSPPEELE.run G T f).NI





variable {G} {U}


section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize






end Main

end LZ

end MTSPS9E

end ASM91


section ASM92
-- from Solutions.S9v2.L_TauEst

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

section LEst
variable {N T mR sV sN : ℕ} {G : SimpleGraph (Fin N)} (pot : Fin N → Finset (Fin N)) (thr : ℕ) {U : ℝ}


section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize





end Main

end LEst

end MTSPS9E

end ASM92


section ASM93
-- from Solutions.S9v2.L_TauHat

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

structure TauLaw (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d) (St : Stage n)
    (ωc : ΩC P n) : Prop where

  bip : ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v

  size : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ

  xp : ∑ f : Tup (P.mU n) (P.Tp n), ((peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℝ) ≤
    ((2 ^ P.mU n : ℕ) : ℝ) ^ (P.Tp n) * (P.ε * (2 * Mhat / St.σ))

section Numerics
variable {n : ℕ}

lemma L_pow_clog_le (X : ℕ) (hX : 1 ≤ X) : 2 ^ (Nat.clog 2 X + 1) ≤ 4 * X := by
  rcases Nat.eq_or_lt_of_le hX with h | h
  · subst h; simp
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
    have h2 : 0 < Nat.clog 2 X := Nat.clog_pos one_lt_two h
    have : 2 ^ Nat.clog 2 X = 2 * 2 ^ (Nat.clog 2 X).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    have h3 : 2 ^ (Nat.clog 2 X + 1) = 4 * 2 ^ (Nat.clog 2 X).pred := by rw [pow_succ, this]; ring
    rw [h3]; omega

lemma L_clog_big {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : 1000 / a ≤ (Nat.clog 2 n : ℝ) := by
  have ha6 : a ≤ 1 / 10 ^ 6 := ha'.trans (I_amax_le ε)
  have hεa : ε * a ≤ 1 / 2 := by
    calc ε * a ≤ 1 / 10 ^ 7 * (1 / 10 ^ 6) := mul_le_mul hε7 ha6 ha.le (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have hinv : (2 : ℝ) ≤ 1 / (ε * a) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hexp : (0 : ℝ) ≤ 1000 / a := by positivity
  have h1 : (2 : ℝ) ^ (1000 / a) ≤ (n : ℝ) := by
    calc (2 : ℝ) ^ (1000 / a) ≤ (1 / (ε * a)) ^ (1000 / a) :=
          Real.rpow_le_rpow (by norm_num) hinv hexp
      _ ≤ ((Par.std ε a).n0 : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog one_lt_two n
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp (h1.trans h2)

lemma L_npow_ratio {x : ℝ} (hx : 25 ≤ x * (Nat.clog 2 n : ℝ)) :
    2 ^ 20 * npow n (x / 10) ≤ npow n x := by
  unfold npow
  set L : ℝ := (Nat.clog 2 n : ℝ)
  have hc1 : ((⌈x / 10 * L⌉ : ℤ) : ℝ) < x / 10 * L + 1 := Int.ceil_lt_add_one _
  have hc0 : x * L ≤ ((⌈x * L⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hlt : ((20 + ⌈x / 10 * L⌉ : ℤ) : ℝ) < ((⌈x * L⌉ : ℤ) : ℝ) := by
    push_cast; nlinarith
  have hle : 20 + ⌈x / 10 * L⌉ ≤ ⌈x * L⌉ := by exact_mod_cast hlt.le
  calc (2 : ℝ) ^ 20 * (2 : ℝ) ^ ⌈x / 10 * L⌉ = (2 : ℝ) ^ (20 + ⌈x / 10 * L⌉) := by
        rw [zpow_add₀ (by norm_num)]; norm_num
    _ ≤ (2 : ℝ) ^ ⌈x * L⌉ := zpow_le_zpow_right₀ (by norm_num) hle

theorem L_std_numerics {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) :
    let P := Par.std ε a
    let N : ℝ := ((2 ^ P.mU n : ℕ) : ℝ)
    let U : ℝ := 200 * n / ε
    0 < P.sV n ∧ 0 < P.sN n ∧ 400 * N ≤ ε ^ 2 * U * P.sV n ∧ 80800 * N ≤ U * P.sN n ∧
      80800 * N ≤ U * P.sV n ∧ 612 ≤ (P.reps n : ℝ) * ε ^ 2 := by
  intro P N U
  have hε1 : ε ≤ 1 := hε7.trans (by norm_num)
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hε7 ha ha' hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a0 : ℝ := a * 10 ^ (⌈1 / ε⌉₊ + 2)
  have ha0 : a ≤ a0 := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
  have hL := L_clog_big hε hε7 ha ha' hn
  have hL0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
  have h25 : 25 ≤ a0 * (Nat.clog 2 n : ℝ) := by
    have : a * (1000 / a) ≤ a0 * (Nat.clog 2 n : ℝ) := mul_le_mul ha0 hL (by positivity) (by positivity)
    rw [mul_div_cancel₀ _ ha.ne'] at this; linarith
  have hratio := L_npow_ratio (n := n) h25
  set p0 := npow n a0
  set p1 := npow n (a0 / 10)
  have hp1 : 1 ≤ p1 := I_npow_ge_one (by positivity)
  have hlg : (1 : ℝ) ≤ lg n := by exact_mod_cast I_lg_pos n

  have hN : N ≤ 320016 * n * p1 / ε := by
    set X := 2 * n * (⌈40000 * p1 / ε⌉₊ + 1)
    have hX1 : 1 ≤ X := by
      have : 1 ≤ n := by omega
      simp only [X]; nlinarith [Nat.zero_le ⌈40000 * p1 / ε⌉₊]
    have hmU : P.mU n = Nat.clog 2 X + 1 := rfl
    have h4 : (N : ℝ) ≤ 4 * X := by
      simp only [N, hmU]; exact_mod_cast L_pow_clog_le X hX1
    have hceil : ((⌈40000 * p1 / ε⌉₊ : ℕ) : ℝ) ≤ 40000 * p1 / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hXr : (X : ℝ) ≤ 2 * n * (40000 * p1 / ε + 2) := by
      simp only [X]; push_cast; nlinarith
    have h2 : (2 : ℝ) ≤ 2 * p1 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    calc N ≤ 4 * X := h4
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2)) := by linarith
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2 * p1 / ε)) := by gcongr
      _ = 320016 * n * p1 / ε := by ring

  have hs : (1000 * p0 / ε ^ 2 : ℝ) ≤ P.sV n ∧ (1000 * p0 / ε ^ 2 : ℝ) ≤ P.sN n := by
    have hc : p0 / ε ^ 2 ≤ ((⌈p0 / ε ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hp0 : 0 ≤ p0 / ε ^ 2 := by unfold p0 npow; positivity
    have : (1000 * p0 / ε ^ 2 : ℝ) ≤ ((⌈p0 / ε ^ 2⌉₊ * 1000 * lg n : ℕ) : ℝ) := by
      push_cast
      have : 1000 * p0 / ε ^ 2 = p0 / ε ^ 2 * 1000 * 1 := by ring
      rw [this]
      gcongr
    exact ⟨this, this⟩
  have hp0pos : 0 < p0 := I_npow_pos _
  have hspos : (0 : ℝ) < 1000 * p0 / ε ^ 2 := by positivity
  have hsV0 : 0 < P.sV n := by exact_mod_cast hspos.trans_le hs.1
  have hsN0 : 0 < P.sN n := by exact_mod_cast hspos.trans_le hs.2
  have hreps : (1000 : ℝ) ≤ (P.reps n : ℝ) * ε ^ 2 := by
    have hc : 1 / ε ^ 2 ≤ ((⌈1 / ε ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have : (P.reps n : ℝ) = ((⌈1 / ε ^ 2⌉₊ : ℕ) : ℝ) * 1000 := by
      show ((⌈1 / ε ^ 2⌉₊ * 1000 : ℕ) : ℝ) = _; push_cast; ring
    rw [this]
    have h1 : 1 / ε ^ 2 * ε ^ 2 = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ ε ^ 2 * 1000)]

  have hUs : 200000 * 2 ^ 20 * (n * p1 / ε) ≤ U * (1000 * p0 / ε ^ 2) := by
    have e : U * (1000 * p0 / ε ^ 2) = 200000 * (n * p0 / ε) / ε ^ 2 := by
      simp only [U]; field_simp; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hq : 0 ≤ n * p1 / ε := by positivity
    have : 2 ^ 20 * (n * p1 / ε) ≤ n * p0 / ε := by
      have e2 : 2 ^ 20 * (n * p1 / ε) = n * (2 ^ 20 * p1) / ε := by ring
      rw [e2]; gcongr
    nlinarith
  have hUs2 : 200000 * 2 ^ 20 * (n * p1 / ε) ≤ ε ^ 2 * U * (1000 * p0 / ε ^ 2) := by
    have e : ε ^ 2 * U * (1000 * p0 / ε ^ 2) = 200000 * (n * p0 / ε) := by
      simp only [U]; field_simp; norm_num
    rw [e]
    have : 2 ^ 20 * (n * p1 / ε) ≤ n * p0 / ε := by
      have e2 : 2 ^ 20 * (n * p1 / ε) = n * (2 ^ 20 * p1) / ε := by ring
      rw [e2]; gcongr
    linarith
  have hNq : N ≤ 320016 * (n * p1 / ε) := by
    have e : 320016 * ((n : ℝ) * p1 / ε) = 320016 * n * p1 / ε := by ring
    rw [e]; exact hN
  have hU0 : 0 ≤ U := by positivity
  refine ⟨hsV0, hsN0, ?_, ?_, ?_, by linarith⟩
  · calc 400 * N ≤ 400 * (320016 * (n * p1 / ε)) := by linarith
      _ ≤ 200000 * 2 ^ 20 * (n * p1 / ε) := by
          have : 0 ≤ n * p1 / ε := by positivity
          nlinarith
      _ ≤ ε ^ 2 * U * (1000 * p0 / ε ^ 2) := hUs2
      _ ≤ ε ^ 2 * U * P.sV n := by gcongr; exact hs.1
  · calc 80800 * N ≤ 80800 * (320016 * (n * p1 / ε)) := by linarith
      _ ≤ 200000 * 2 ^ 20 * (n * p1 / ε) := by
          have : 0 ≤ n * p1 / ε := by positivity
          nlinarith
      _ ≤ U * (1000 * p0 / ε ^ 2) := hUs
      _ ≤ U * P.sN n := by gcongr; exact hs.2
  · calc 80800 * N ≤ 80800 * (320016 * (n * p1 / ε)) := by linarith
      _ ≤ 200000 * 2 ^ 20 * (n * p1 / ε) := by
          have : 0 ≤ n * p1 / ε := by positivity
          nlinarith
      _ ≤ U * (1000 * p0 / ε ^ 2) := hUs
      _ ≤ U * P.sV n := by gcongr; exact hs.1

end Numerics

section Main
variable {n : ℕ} {d : Fin n → Fin n → ℝ}


end Main

end MTSPS9E

end ASM93


section ASM95
-- from Solutions.S9.R_PeelDeg

namespace MTSPPEELE

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

lemma X_subset_step (s : PState W) (u : W) : s.X ⊆ (step G s u).X := by
  unfold step; split_ifs
  · exact Subset.rfl
  · exact subset_union_left


def Heavy (Δ : ℕ) (v : W) (s : PState W) : Prop := v ∉ s.X ∧ Δ < (nbr G v \ s.X).card






end MTSPPEELE

end ASM95


section ASM96
-- from Solutions.S9v2.R_Xp

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset

section Graph
variable {N : ℕ} (G : SimpleGraph (Fin N))



end Graph


section Numerics
variable {n : ℕ}




end Numerics

section Main
variable {P : Par} {n : ℕ} {d : Fin n → Fin n → ℝ}

def Impl.PotReal (im : Impl P d) (Mhat : ℝ) : Prop :=
  ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc u,
    im.pot St ωc u ⊆ univ.filter ((im.cg St ωc).Adj u)



end Main

end MTSPS9E

end ASM96

section TAUD0
-- from Solutions.TAUD.Hit













open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9F
open MTSPS9E Finset



section Generic
variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Invariant of the peeling: `X = I ∪ N(I)` and `NI = X \ I`. -/
def Inv (s : MTSPPEELE.PState W) : Prop :=
  s.X = s.I ∪ s.I.biUnion (MTSPPEELE.nbr G) ∧ s.NI = s.X \ s.I

lemma inv_init : Inv G (MTSPPEELE.init : MTSPPEELE.PState W) := by
  simp [Inv, MTSPPEELE.init]

lemma inv_step {s : MTSPPEELE.PState W} (h : Inv G s) (u : W) : Inv G (MTSPPEELE.step G s u) := by
  obtain ⟨hX, hNI⟩ := h
  unfold MTSPPEELE.step
  split_ifs with hu
  · exact ⟨hX, hNI⟩
  · refine ⟨?_, ?_⟩
    · dsimp only
      rw [hX, Finset.biUnion_insert]
      ext w; simp only [mem_union, mem_insert]; tauto
    · dsimp only
      ext w
      have hIX : ∀ w, w ∈ s.I → w ∈ s.X := fun w hw => by rw [hX]; exact mem_union_left _ hw
      have hnu : w ∈ MTSPPEELE.nbr G u → w ≠ u := fun hw h => by
        subst h; exact (G.loopless.irrefl w) (mem_filter.1 hw).2
      rw [hNI]
      simp only [mem_union, mem_sdiff, mem_insert]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl h1, fun h => h.elim (fun h => hu (h ▸ h1)) h2⟩
        · exact ⟨Or.inr (Or.inr h1), fun h => h.elim (hnu h1) (fun h => h2 (hIX w h))⟩
      · rintro ⟨h1 | h1 | h1, h2⟩
        · exact Or.inl ⟨h1, fun h => h2 (Or.inr h)⟩
        · exact absurd (Or.inl h1) h2
        · by_cases hw : w ∈ s.X
          · exact Or.inl ⟨hw, fun h => h2 (Or.inr h)⟩
          · exact Or.inr ⟨h1, hw⟩

lemma inv_runFrom : ∀ (T : ℕ) (s : MTSPPEELE.PState W) (f : Fin T → W), Inv G s →
    Inv G (MTSPPEELE.runFrom G T s f)
  | 0, _, _, h => h
  | T + 1, s, f, h => inv_runFrom T _ _ (inv_step G h (f 0))

lemma inv_run (T : ℕ) (f : Fin T → W) : Inv G (MTSPPEELE.run G T f) :=
  inv_runFrom G T _ f (inv_init G)





end Generic



section Rep
variable {N : ℕ} (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ)
  (own : Fin N → Fin N)
  (R1 : ∀ u v, G.Adj u v → ∃ r ∈ pot u, own r = v)
  (R2 : ∀ u r w, r ∈ pot u → G.Adj (own r) w → G.Adj u (own r))




end Rep



lemma sum_fin_succ' {W : Type*} [Fintype W] {β : Type*} [AddCommMonoid β] (T : ℕ)
    (g : (Fin (T + 1) → W) → β) : ∑ f, g f = ∑ u, ∑ f' : Fin T → W, g (Fin.cons u f') := by
  rw [← Fintype.sum_prod_type' (f := fun u f' => g (Fin.cons u f'))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => W)) _ _ (fun _ => rfl)).symm

section Hit
variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (pot : W → Finset W)

/-- Unremoved codes having `r` as a potential conflict. -/
noncomputable def cnt (s : MTSPPEELE.PState W) (r : W) : Finset W :=
  univ.filter (fun e => e ∉ s.X ∧ r ∈ pot e)

/-- `r` is heavy: not yet in `X̃` and a potential conflict of more than `Δ` unremoved codes. -/
def RHeavy (Δ : ℕ) (r : W) (s : MTSPPEELE.PState W) : Prop :=
  r ∉ s.I.biUnion pot ∧ Δ < (cnt pot s r).card

lemma X_subset_step (s : MTSPPEELE.PState W) (u : W) : s.X ⊆ (MTSPPEELE.step G s u).X := by
  unfold MTSPPEELE.step; split_ifs
  · exact Subset.rfl
  · exact subset_union_left

lemma I_subset_step (s : MTSPPEELE.PState W) (u : W) : s.I ⊆ (MTSPPEELE.step G s u).I := by
  unfold MTSPPEELE.step; split_ifs
  · exact Subset.rfl
  · exact subset_insert _ _

lemma XI_mono_runFrom : ∀ (T : ℕ) (s : MTSPPEELE.PState W) (f : Fin T → W),
    s.X ⊆ (MTSPPEELE.runFrom G T s f).X ∧ s.I ⊆ (MTSPPEELE.runFrom G T s f).I
  | 0, _, _ => ⟨Subset.rfl, Subset.rfl⟩
  | T + 1, s, f => by
    obtain ⟨h1, h2⟩ := XI_mono_runFrom T (MTSPPEELE.step G s (f 0)) (Fin.tail f)
    exact ⟨(X_subset_step G s (f 0)).trans h1, (I_subset_step G s (f 0)).trans h2⟩

lemma rheavy_anti {Δ : ℕ} {r : W} {s t : MTSPPEELE.PState W} (hX : s.X ⊆ t.X) (hI : s.I ⊆ t.I)
    (h : RHeavy pot Δ r t) : RHeavy pot Δ r s := by
  refine ⟨fun hr => h.1 (biUnion_subset_biUnion_of_subset_left _ hI hr), h.2.trans_le (card_le_card ?_)⟩
  intro e he
  simp only [cnt, mem_filter, mem_univ, true_and] at he ⊢
  exact ⟨fun h' => he.1 (hX h'), he.2⟩

lemma rheavy_runFrom_imp (Δ : ℕ) (r : W) (T : ℕ) (s : MTSPPEELE.PState W) (f : Fin T → W)
    (h : RHeavy pot Δ r (MTSPPEELE.runFrom G T s f)) : RHeavy pot Δ r s :=
  rheavy_anti pot (XI_mono_runFrom G T s f).1 (XI_mono_runFrom G T s f).2 h

lemma mem_step_of_cnt {s : MTSPPEELE.PState W} {r u : W} (hu : u ∈ cnt pot s r) :
    r ∈ (MTSPPEELE.step G s u).I.biUnion pot := by
  simp only [cnt, mem_filter, mem_univ, true_and] at hu
  unfold MTSPPEELE.step
  rw [if_neg hu.1]
  exact mem_biUnion.2 ⟨u, mem_insert_self _ _, hu.2⟩

/-- **Hitting**: a heavy representation survives `T` attempts for at most `(|W|-(Δ+1))^T` sample sequences. -/
theorem rheavy_count (Δ : ℕ) (r : W) : ∀ (T : ℕ) (s : MTSPPEELE.PState W),
    ∑ f : Fin T → W, (if RHeavy pot Δ r (MTSPPEELE.runFrom G T s f) then 1 else 0) ≤
      (Fintype.card W - (Δ + 1)) ^ T
  | 0, s => by
    rw [Fintype.sum_unique]; split_ifs <;> simp
  | T + 1, s => by
    set K := Fintype.card W - (Δ + 1)
    rw [sum_fin_succ']
    simp only [MTSPPEELE.runFrom, Fin.cons_zero, Fin.tail_cons]
    by_cases hs : RHeavy pot Δ r s
    · set A := cnt pot s r
      have hA : ∀ u ∈ A, ∑ f' : Fin T → W,
          (if RHeavy pot Δ r (MTSPPEELE.runFrom G T (MTSPPEELE.step G s u) f') then 1 else 0) = 0 := by
        intro u hu
        refine sum_eq_zero fun f' _ => if_neg fun h => ?_
        exact (rheavy_runFrom_imp G pot Δ r T _ f' h).1 (mem_step_of_cnt G pot hu)
      rw [← sum_sdiff (subset_univ A), sum_eq_zero hA, add_zero]
      calc ∑ u ∈ univ \ A, ∑ f' : Fin T → W,
            (if RHeavy pot Δ r (MTSPPEELE.runFrom G T (MTSPPEELE.step G s u) f') then 1 else 0)
          ≤ (univ \ A).card • K ^ T := sum_le_card_nsmul _ _ _ fun u _ => rheavy_count Δ r T _
        _ ≤ K • K ^ T := by
            refine Nat.mul_le_mul_right _ ?_
            rw [card_univ_sdiff]
            have h2 : Δ < A.card := hs.2
            omega
        _ = K ^ (T + 1) := by rw [smul_eq_mul, pow_succ, mul_comm]
    · refine le_of_eq_of_le (sum_eq_zero fun u _ => sum_eq_zero fun f' _ => if_neg fun h => ?_)
        (Nat.zero_le _)
      exact hs (rheavy_anti pot (X_subset_step G s u) (I_subset_step G s u)
        (rheavy_runFrom_imp G pot Δ r T _ f' h))

/-- Per sample sequence: `Σ_{e∉X} D(e) ≤ |W|·Δ + |W|·#{heavy r}`. -/
lemma sum_D_le_pt (Δ : ℕ) (s : MTSPPEELE.PState W) :
    ∑ e ∈ univ.filter (fun e => e ∉ s.X), (pot e \ s.I.biUnion pot).card ≤
      Fintype.card W * Δ + Fintype.card W * (univ.filter (fun r => RHeavy pot Δ r s)).card := by
  have e1 : ∑ e ∈ univ.filter (fun e => e ∉ s.X), (pot e \ s.I.biUnion pot).card =
      ∑ r ∈ univ.filter (fun r => r ∉ s.I.biUnion pot), (cnt pot s r).card := by
    have k1 : ∀ e, (pot e \ s.I.biUnion pot).card =
        ∑ r, if r ∈ pot e ∧ r ∉ s.I.biUnion pot then 1 else 0 := by
      intro e; rw [← card_filter]; congr 1; ext r; simp
    have k2 : ∀ r, (cnt pot s r).card = ∑ e, if e ∉ s.X ∧ r ∈ pot e then 1 else 0 := by
      intro r; rw [cnt, card_filter]
    rw [sum_filter, sum_filter]
    simp_rw [k1, k2]
    have l1 : ∀ e, (if e ∉ s.X then ∑ r, (if r ∈ pot e ∧ r ∉ s.I.biUnion pot then 1 else 0) else 0) =
        ∑ r, (if e ∉ s.X ∧ r ∈ pot e ∧ r ∉ s.I.biUnion pot then 1 else 0) := by
      intro e; by_cases h : e ∈ s.X <;> simp [h]
    have l2 : ∀ r, (if r ∉ s.I.biUnion pot then ∑ e, (if e ∉ s.X ∧ r ∈ pot e then 1 else 0) else 0) =
        ∑ e, (if e ∉ s.X ∧ r ∈ pot e ∧ r ∉ s.I.biUnion pot then 1 else 0) := by
      intro r; by_cases h : r ∈ s.I.biUnion pot <;> simp [h]
    simp_rw [l1, l2]
    exact sum_comm
  rw [e1]
  have hb : ∀ r ∈ univ.filter (fun r => r ∉ s.I.biUnion pot), (cnt pot s r).card ≤
      Δ + Fintype.card W * (if RHeavy pot Δ r s then 1 else 0) := by
    intro r hr
    have hr' : r ∉ s.I.biUnion pot := (mem_filter.1 hr).2
    by_cases h : RHeavy pot Δ r s
    · rw [if_pos h, mul_one]
      exact (card_le_univ _).trans (Nat.le_add_left _ _)
    · rw [if_neg h, mul_zero, add_zero]
      by_contra hc
      exact h ⟨hr', by omega⟩
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  refine add_le_add (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp))) ?_
  refine Nat.mul_le_mul_left _ ?_
  rw [card_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

/-- **The hitting bound**, summed over all sample sequences. -/
theorem sum_D_le (Δ T : ℕ) :
    ∑ f : Fin T → W, ∑ e ∈ univ.filter (fun e => e ∉ (MTSPPEELE.run G T f).X),
        (pot e \ (MTSPPEELE.run G T f).I.biUnion pot).card ≤
      Fintype.card W ^ T * (Fintype.card W * Δ) +
        Fintype.card W * (Fintype.card W * (Fintype.card W - (Δ + 1)) ^ T) := by
  refine (sum_le_sum fun f _ => sum_D_le_pt pot Δ (MTSPPEELE.run G T f)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  refine add_le_add le_rfl (Nat.mul_le_mul_left _ ?_)
  simp only [card_filter]
  rw [sum_comm]
  calc ∑ r : W, ∑ f : Fin T → W, (if RHeavy pot Δ r (MTSPPEELE.run G T f) then 1 else 0)
      ≤ ∑ _r : W, (Fintype.card W - (Δ + 1)) ^ T :=
        sum_le_sum fun r _ => rheavy_count G pot Δ r T MTSPPEELE.init
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

end Hit



section XpBound
variable {N : ℕ} (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ)

lemma xp_card_mul_le {T : ℕ} (f : Fin T → Fin N) :
    (thr + 1) * (peelXp G pot thr f).card ≤
      ∑ e ∈ univ.filter (fun e => e ∉ (MTSPPEELE.run G T f).X),
        (pot e \ (MTSPPEELE.run G T f).I.biUnion pot).card := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  calc ∑ _e ∈ peelXp G pot thr f, (thr + 1)
      ≤ ∑ e ∈ peelXp G pot thr f, (pot e \ (MTSPPEELE.run G T f).I.biUnion pot).card :=
        sum_le_sum fun e he => (mem_filter.1 he).2.2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.1⟩)
        (fun _ _ _ => Nat.zero_le _)

/-- **E|X'| bound** (paper: `|X'| ≤ Σ D(e) / thr`), for every analysis parameter `Δ`, no law on `pot`. -/
theorem xp_sum_le (Δ T : ℕ) :
    (thr + 1) * ∑ f : Fin T → Fin N, (peelXp G pot thr f).card ≤
      N ^ T * (N * Δ) + N * (N * (N - (Δ + 1)) ^ T) := by
  rw [mul_sum]
  have := sum_D_le G pot Δ T
  simp only [Fintype.card_fin] at this
  exact (sum_le_sum fun f _ => xp_card_mul_le G pot thr f).trans this

end XpBound


end MTSPS9F

end TAUD0

section TAUD1
-- from Solutions.TAUD.TauAcc










open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MTSPS9F
open MTSPS9E Finset GraphMatching

section LGraphT
variable {N : ℕ}

lemma TL_mu_peelH_le (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) {T : ℕ}
    (f : Fin T → Fin N) :
    matchingNumber (MTSPS9F.peelH G pot thr f) ≤ matchingNumber (MTSPPL.delVerts G (peelX G f)) :=
  L_mu_mono fun _ _ h => ⟨h.1, fun hu => h.2.1 (mem_union_left _ hu),
    fun hv => h.2.2 (mem_union_left _ hv)⟩

lemma TL_mu_le_peelH (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) {T : ℕ}
    (f : Fin T → Fin N) :
    matchingNumber (MTSPPL.delVerts G (peelX G f)) ≤
      matchingNumber (MTSPS9F.peelH G pot thr f) + (MTSPS9F.peelXp G pot thr f).card := by
  have h1 := MTSPPL.matchingNumber_delVerts (MTSPPL.delVerts G (peelX G f)) (MTSPS9F.peelXp G pot thr f)
  have h2 : matchingNumber (MTSPPL.delVerts (MTSPPL.delVerts G (peelX G f)) (MTSPS9F.peelXp G pot thr f)) ≤
      matchingNumber (MTSPS9F.peelH G pot thr f) := by
    apply L_mu_mono
    intro u v h
    refine ⟨h.1.1, ?_, ?_⟩
    · intro hu; rcases mem_union.mp hu with hu | hu
      · exact h.1.2.1 hu
      · exact h.2.1 hu
    · intro hv; rcases mem_union.mp hv with hv | hv
      · exact h.1.2.2 hv
      · exact h.2.2 hv
  omega


end LGraphT

section LZ
variable {N : ℕ} {T mR sV sN : ℕ}

variable (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) (U : ℝ)

noncomputable def TL_S (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) : Finset (Fin N) :=
  L_matched (MTSPS9F.rgmm (MTSPS9F.peelH G pot thr f) ρ)

noncomputable def TL_NI (f : Fin T → Fin N) : Finset (Fin N) := (MTSPPEELE.run G T f).NI

lemma TL_Zone_eq (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) (uV : Fin sV → Fin N)
    (uN : Fin sN → Fin N) :
    MTSPS9F.Zone G pot thr U f ρ uV uN =
      (N : ℝ) / sN * (L_cnt uN (TL_NI G f) : ℝ) + 2 * L_mu U uV (TL_S G pot thr f ρ) := by
  simp only [MTSPS9F.Zone, L_cnt, TL_NI, TL_S, L_matched, L_mu, mem_filter, mem_univ, true_and]
  congr 4

lemma TL_S_props (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    matchingNumber (MTSPS9F.peelH G pot thr f) ≤ (TL_S G pot thr f ρ).card ∧
      (TL_S G pot thr f ρ).card ≤ 2 * matchingNumber (MTSPS9F.peelH G pot thr f) ∧
      TL_S G pot thr f ρ ⊆ L_nonIso G := by
  obtain ⟨h1, h2, h3⟩ := L_gm_matched (MTSPS9F.peelH G pot thr f) (MTSPS9F.rankPerm (MTSPS9F.peelH G pot thr f) ρ)
  refine ⟨h1, h2, h3.trans ?_⟩
  intro x hx
  simp only [L_nonIso, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.1⟩

lemma TL_sum_Ω (F : L_Ω N T mR sV sN → ℝ) :
    ∑ ω, F ω = ∑ f, ∑ ρ, ∑ uV, ∑ uN, F (f, ρ, uV, uN) := by
  simp only [Fintype.sum_prod_type]

lemma TL_inner_split (a : (Fin sN → Fin N) → ℝ) (b : (Fin sV → Fin N) → ℝ) :
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, (a uN + 2 * b uV) =
      (N : ℝ) ^ sV * ∑ uN, a uN + (N : ℝ) ^ sN * (2 * ∑ uV, b uV) := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  push_cast; ring

variable {G} {U}

lemma TL_sq_split (A D η : ℝ) (hη : 0 < η) : (A + D) ^ 2 ≤ (1 + η) * A ^ 2 + (1 + 1 / η) * D ^ 2 := by
  have h : 0 ≤ (η * A - D) ^ 2 / η := by positivity
  have e : (η * A - D) ^ 2 / η = η * A ^ 2 - 2 * A * D + D ^ 2 / η := by field_simp; ring
  have e2 : (1 + 1 / η) * D ^ 2 = D ^ 2 + D ^ 2 / η := by ring
  nlinarith

section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize

lemma TL_S_le (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    ((TL_S G pot thr f ρ).card : ℝ) ≤ U :=
  le_trans (by exact_mod_cast card_le_card (TL_S_props G pot thr f ρ).2.2) hsize

lemma TL_NI_le (f : Fin T → Fin N) : ((TL_NI G f).card : ℝ) ≤ U :=
  le_trans (by exact_mod_cast card_le_card (L_NI_nonIso G f)) hsize

lemma TL_inner_le (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, MTSPS9F.Zone G pot thr U f ρ uV uN ≤
      (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((TL_NI G f).card + (TL_S G pot thr f ρ).card) := by
  simp_rw [TL_Zone_eq]
  rw [TL_inner_split, L_cnt_mean_fin hsN hN]
  have := L_mu_sum_le hsV hN U (TL_S G pot thr f ρ)
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ sN := by positivity
  nlinarith

lemma TL_inner_ge (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) {δ : ℝ} (hδ : 0 < δ) :
    (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((TL_NI G f).card + (TL_S G pot thr f ρ).card -
      2 * (N * U / (4 * sV * δ) + δ / 4)) ≤
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, MTSPS9F.Zone G pot thr U f ρ uV uN := by
  simp_rw [TL_Zone_eq]
  rw [TL_inner_split, L_cnt_mean_fin hsN hN]
  have := L_mu_sum_ge hsV hN (TL_S G pot thr f ρ) (TL_S_le pot thr hN hsV hsN hsize f ρ) hδ
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ sN := by positivity
  nlinarith

lemma TL_inner_sq (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) {η : ℝ} (hη : 0 < η) :
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, (MTSPS9F.Zone G pot thr U f ρ uV uN - U) ^ 2 ≤
      (N : ℝ) ^ sV * (N : ℝ) ^ sN *
        ((1 + η) * U ^ 2 + (1 + 1 / η) * (2 * (N * U / sN) + 2 * (N * U / sV))) := by
  set S := TL_S G pot thr f ρ
  set I := TL_NI G f
  have hS := TL_S_le pot thr hN hsV hsN hsize f ρ
  have hI := TL_NI_le hN hsV hsN hsize (T := T) f
  set A : ℝ := (I.card : ℝ) + S.card - U
  have hA : A ^ 2 ≤ U ^ 2 := by
    have h0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hU : 0 ≤ U := h0.trans hI
    exact sq_le_sq' (by simp only [A]; linarith) (by simp only [A]; linarith)
  have hpt : ∀ (uV : Fin sV → Fin N) (uN : Fin sN → Fin N), (MTSPS9F.Zone G pot thr U f ρ uV uN - U) ^ 2 ≤
      (1 + η) * U ^ 2 + (1 + 1 / η) * (2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 +
        8 * (L_mu U uV S - S.card / 2) ^ 2) := by
    intro uV uN
    rw [TL_Zone_eq]
    have e : (N : ℝ) / sN * (L_cnt uN I : ℝ) + 2 * L_mu U uV S - U =
        A + (((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) + 2 * (L_mu U uV S - S.card / 2)) := by
      simp only [A]; ring
    rw [e]
    refine (TL_sq_split _ _ η hη).trans ?_
    have h1 : (1 + η) * A ^ 2 ≤ (1 + η) * U ^ 2 := by gcongr
    have h2 : (((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) + 2 * (L_mu U uV S - S.card / 2)) ^ 2 ≤
        2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 + 8 * (L_mu U uV S - S.card / 2) ^ 2 := by
      nlinarith [sq_nonneg (((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) - 2 * (L_mu U uV S - S.card / 2))]
    have h3 : 0 ≤ 1 + 1 / η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hsum : ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, (MTSPS9F.Zone G pot thr U f ρ uV uN - U) ^ 2 ≤
      ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, ((1 + η) * U ^ 2 + (1 + 1 / η) *
        (2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 + 8 * (L_mu U uV S - S.card / 2) ^ 2)) :=
    sum_le_sum fun uV _ => sum_le_sum fun uN _ => hpt uV uN
  refine hsum.trans ?_
  have e2 : ∀ uV : Fin sV → Fin N, ∀ uN : Fin sN → Fin N, ((1 + η) * U ^ 2 + (1 + 1 / η) *
      (2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 + 8 * (L_mu U uV S - S.card / 2) ^ 2)) =
      ((1 + η) * U ^ 2 + (1 + 1 / η) * 2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2) +
        (1 + 1 / η) * 8 * (L_mu U uV S - S.card / 2) ^ 2 := by intros; ring
  simp_rw [e2, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  push_cast
  have hq1 := L_nI_sq_sum hsN hN I hI
  have hq2 := L_mu_sq_sum hsV hN S hS (s := sV)
  have hc : 0 ≤ 1 + 1 / η := by positivity
  have hp1 : (0 : ℝ) ≤ (N : ℝ) ^ sV := by positivity
  have hp2 : (0 : ℝ) ≤ (N : ℝ) ^ sN := by positivity
  have hsV' : (0 : ℝ) < sV := by exact_mod_cast hsV
  have e3 : (N : ℝ) * U / (4 * sV) * 8 = 2 * (N * U / sV) := by field_simp; ring
  have t1 : (N : ℝ) ^ sV * ((1 + 1 / η) * 2 * ∑ i : Fin sN → Fin N, ((N : ℝ) / sN * (L_cnt i I : ℝ) - I.card) ^ 2) ≤
      (N : ℝ) ^ sV * ((1 + 1 / η) * 2 * ((N : ℝ) ^ sN * (N * U / sN))) := by gcongr
  have t2 : (N : ℝ) ^ sN * ((1 + 1 / η) * 8 * ∑ i : Fin sV → Fin N, (L_mu U i S - S.card / 2) ^ 2) ≤
      (N : ℝ) ^ sN * ((1 + 1 / η) * 8 * ((N : ℝ) ^ sV * (N * U / (4 * sV)))) := by gcongr
  have e4 : (N : ℝ) ^ sN * ((1 + 1 / η) * 8 * ((N : ℝ) ^ sV * (N * U / (4 * sV)))) =
      (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sV))) := by rw [← e3]; ring
  have e5 : (N : ℝ) ^ sV * ((1 + 1 / η) * 2 * ((N : ℝ) ^ sN * (N * U / sN))) =
      (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sN))) := by ring
  have e6 : (N : ℝ) ^ sV * (N : ℝ) ^ sN *
      ((1 + η) * U ^ 2 + (1 + 1 / η) * (2 * (N * U / sN) + 2 * (N * U / sV))) =
      (N : ℝ) ^ sV * ((N : ℝ) ^ sN * ((1 + η) * U ^ 2)) +
        (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sN))) +
        (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sV))) := by ring
  rw [e6]
  linarith [t1, t2, e4, e5]

end Main

end LZ

section LEst
variable {N T mR sV sN : ℕ} {G : SimpleGraph (Fin N)} (pot : Fin N → Finset (Fin N)) (thr : ℕ) {U : ℝ}

lemma TL_card_Ω : (Fintype.card (L_Ω N T mR sV sN) : ℝ) =
    (N : ℝ) ^ T * (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ) * ((N : ℝ) ^ sV * (N : ℝ) ^ sN) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast; ring

section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize

theorem TL_EZ_upper (side : Fin N → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v) :
    ∑ ω : L_Ω N T mR sV sN, MTSPS9F.Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ≤
      (Fintype.card (L_Ω N T mR sV sN) : ℝ) * (2 * matchingNumber G) := by
  obtain ⟨C, hC, hCc⟩ := L_konig_side G side hside
  set KB : ℝ := (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ)
  set KVN : ℝ := (N : ℝ) ^ sV * (N : ℝ) ^ sN
  have hKVN : 0 ≤ KVN := by positivity
  rw [TL_sum_Ω]
  have h1 : ∀ f : Fin T → Fin N, ∀ ρ : Sym2 (Fin N) → Fin (2 ^ mR),
      ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, MTSPS9F.Zone G pot thr U f ρ uV uN ≤
        KVN * (((MTSPPEELE.run G T f).NI.card : ℝ) +
          2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X)) := by
    intro f ρ
    refine (TL_inner_le pot thr hN hsV hsN hsize f ρ).trans ?_
    obtain ⟨-, h2, -⟩ := TL_S_props G pot thr f ρ
    have h3 := TL_mu_peelH_le G pot thr f
    have : ((TL_S G pot thr f ρ).card : ℝ) ≤
        2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X) := by
      have : (TL_S G pot thr f ρ).card ≤ 2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X) :=
        h2.trans (Nat.mul_le_mul_left 2 h3)
      exact_mod_cast this
    unfold TL_NI
    exact mul_le_mul_of_nonneg_left (by linarith) hKVN
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin T → Fin N))) =>
    sum_le_sum fun ρ (_ : ρ ∈ (univ : Finset (Sym2 (Fin N) → Fin (2 ^ mR)))) => h1 f ρ
  refine hsum.trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hp := MTSPPEELE.part4_upper_vc G T hC
  have hp' : ∑ f : Fin T → Fin N, (((MTSPPEELE.run G T f).NI.card : ℝ) +
      2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X)) ≤
      (N : ℝ) ^ T * (2 * C.card) := by
    have := (Nat.cast_le (α := ℝ)).mpr hp
    push_cast at this
    simpa using this
  rw [← mul_sum, ← mul_sum]
  rw [TL_card_Ω]
  have hC' : (C.card : ℝ) ≤ matchingNumber G := by exact_mod_cast hCc
  have hNT : (0 : ℝ) ≤ (N : ℝ) ^ T := by positivity
  have hKB : (0 : ℝ) ≤ KB := by positivity
  calc (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ) *
        (KVN * ∑ f : Fin T → Fin N, (((MTSPPEELE.run G T f).NI.card : ℝ) +
          2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X)))
      ≤ KB * (KVN * ((N : ℝ) ^ T * (2 * C.card))) := by gcongr
    _ ≤ KB * (KVN * ((N : ℝ) ^ T * (2 * matchingNumber G))) := by gcongr
    _ = _ := by ring

theorem TL_EZ_lower {ξ : ℝ}
    (hXp : ∑ f : Fin T → Fin N, ((MTSPS9F.peelXp G pot thr f).card : ℝ) ≤ (N : ℝ) ^ T * ξ)
    {δ : ℝ} (hδ : 0 < δ) :
    (Fintype.card (L_Ω N T mR sV sN) : ℝ) *
        (matchingNumber G - ξ - 2 * (N * U / (4 * sV * δ) + δ / 4)) ≤
      ∑ ω : L_Ω N T mR sV sN, MTSPS9F.Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := by
  set KB : ℝ := (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ)
  set KVN : ℝ := (N : ℝ) ^ sV * (N : ℝ) ^ sN
  set s1 : ℝ := 2 * (N * U / (4 * sV * δ) + δ / 4)
  have hKVN : 0 ≤ KVN := by positivity
  rw [TL_sum_Ω]
  have h1 : ∀ f : Fin T → Fin N, ∀ ρ : Sym2 (Fin N) → Fin (2 ^ mR),
      KVN * ((matchingNumber G : ℝ) - (MTSPS9F.peelXp G pot thr f).card - s1) ≤
      ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, MTSPS9F.Zone G pot thr U f ρ uV uN := by
    intro f ρ
    refine le_trans ?_ (TL_inner_ge pot thr hN hsV hsN hsize f ρ hδ)
    obtain ⟨h2, -, -⟩ := TL_S_props G pot thr f ρ
    have h3 := TL_mu_le_peelH G pot thr f
    have h4 := MTSPPEELE.matchingNumber_le_peel G (MTSPPEELE.inv_run G T f)
    have : (matchingNumber G : ℝ) - (MTSPS9F.peelXp G pot thr f).card ≤
        (TL_NI G f).card + (TL_S G pot thr f ρ).card := by
      have : matchingNumber G ≤ (TL_NI G f).card + (TL_S G pot thr f ρ).card + (MTSPS9F.peelXp G pot thr f).card := by
        unfold TL_NI; unfold peelX at h3; omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this; linarith
    exact mul_le_mul_of_nonneg_left (by simp only [s1]; linarith) hKVN
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin T → Fin N))) =>
    sum_le_sum fun ρ (_ : ρ ∈ (univ : Finset (Sym2 (Fin N) → Fin (2 ^ mR)))) => h1 f ρ
  refine le_trans ?_ hsum
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have e : ∑ f : Fin T → Fin N, KVN * ((matchingNumber G : ℝ) - (MTSPS9F.peelXp G pot thr f).card - s1) =
      KVN * ((N : ℝ) ^ T * ((matchingNumber G : ℝ) - s1) -
        ∑ f : Fin T → Fin N, ((MTSPS9F.peelXp G pot thr f).card : ℝ)) := by
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [← mul_sum, e, TL_card_Ω]
  have hKB : (0 : ℝ) ≤ KB := by positivity
  have hNT : (0 : ℝ) ≤ (N : ℝ) ^ T := by positivity
  have := mul_le_mul_of_nonneg_left hXp (mul_nonneg hKB hKVN)
  nlinarith

theorem TL_EZ_sq {η : ℝ} (hη : 0 < η) :
    ∑ ω : L_Ω N T mR sV sN, (MTSPS9F.Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 - U) ^ 2 ≤
      (Fintype.card (L_Ω N T mR sV sN) : ℝ) *
        ((1 + η) * U ^ 2 + (1 + 1 / η) * (2 * (N * U / sN) + 2 * (N * U / sV))) := by
  rw [TL_sum_Ω (fun ω => (MTSPS9F.Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 - U) ^ 2)]
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin T → Fin N))) =>
    sum_le_sum fun ρ (_ : ρ ∈ (univ : Finset (Sym2 (Fin N) → Fin (2 ^ mR)))) =>
      TL_inner_sq pot thr hN hsV hsN hsize f ρ hη
  refine hsum.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul, TL_card_Ω, Fintype.card_fun, Fintype.card_fin]
  push_cast; ring

theorem TL_Zbar_good (side : Fin N → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v)
    {ε : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hXp : ∑ f : Fin T → Fin N, ((MTSPS9F.peelXp G pot thr f).card : ℝ) ≤ (N : ℝ) ^ T * (ε * U))
    (h1 : 400 * (N : ℝ) ≤ ε ^ 2 * U * sV) (h2 : 80800 * (N : ℝ) ≤ U * sN)
    (h3 : 80800 * (N : ℝ) ≤ U * sV) (r : ℕ) (hr : 612 ≤ (r : ℝ) * ε ^ 2) :
    ((univ.filter (fun w : Fin r → L_Ω N T mR sV sN =>
        ¬ ((matchingNumber G : ℝ) - 5 / 4 * (ε * U) ≤
            (∑ i, MTSPS9F.Zone G pot thr U (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2) / r ∧
          (∑ i, MTSPS9F.Zone G pot thr U (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2) / r ≤
            2 * matchingNumber G + ε * U / 5))).card : ℝ) ≤
      (Fintype.card (L_Ω N T mR sV sN) : ℝ) ^ r / 24 := by
  have hNe : Nonempty (L_Ω N T mR sV sN) :=
    ⟨(fun _ => ⟨0, hN⟩, fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩)⟩
  have hK : (0 : ℝ) < Fintype.card (L_Ω N T mR sV sN) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card (L_Ω N T mR sV sN) : ℝ)
  set Z : L_Ω N T mR sV sN → ℝ := fun ω => MTSPS9F.Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  set ν : ℝ := (matchingNumber G : ℝ)
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hr; norm_num at hr
    · exact h
  have hr' : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsV' : (0 : ℝ) < sV := by exact_mod_cast hsV
  have hsN' : (0 : ℝ) < sN := by exact_mod_cast hsN

  have hup := TL_EZ_upper pot thr (T := T) (mR := mR) hN hsV hsN hsize side hside
  have hδ : 0 < ε * U / 20 := by positivity
  have hlo := TL_EZ_lower pot thr (T := T) (mR := mR) hN hsV hsN hsize hXp hδ
  have hmean_up : L_mean Z ≤ 2 * ν := by
    unfold L_mean; rw [div_le_iff₀ hK]; linarith
  have hslack : 2 * (N * U / (4 * sV * (ε * U / 20)) + ε * U / 20 / 4) ≤ ε * U / 20 := by
    have e : (N : ℝ) * U / (4 * sV * (ε * U / 20)) = 5 * N / (sV * ε) := by field_simp; ring
    rw [e]
    have : 5 * (N : ℝ) / (sV * ε) ≤ ε * U / 80 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hmean_lo : ν - ε * U - ε * U / 20 ≤ L_mean Z := by
    unfold L_mean; rw [le_div_iff₀ hK]
    have : K * (ν - ε * U - 2 * (N * U / (4 * sV * (ε * U / 20)) + ε * U / 20 / 4)) ≤ ∑ ω, Z ω := hlo
    nlinarith

  have hsq := TL_EZ_sq pot thr (T := T) (mR := mR) hN hsV hsN hsize (by norm_num : (0 : ℝ) < 1 / 100)
  have hvar : L_var Z ≤ 51 / 50 * U ^ 2 := by
    refine (L_var_le Z U).trans ?_
    rw [div_le_iff₀ hK]
    refine hsq.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hK.le
    have e1 : 2 * ((N : ℝ) * U / sN) ≤ U ^ 2 / 40400 := by
      have : (N : ℝ) * U / sN ≤ U ^ 2 / 80800 := by
        rw [div_le_div_iff₀ hsN' (by norm_num)]; nlinarith
      linarith
    have e2 : 2 * ((N : ℝ) * U / sV) ≤ U ^ 2 / 40400 := by
      have : (N : ℝ) * U / sV ≤ U ^ 2 / 80800 := by
        rw [div_le_div_iff₀ hsV' (by norm_num)]; nlinarith
      linarith
    norm_num
    nlinarith

  have hcheb := L_cheb r hrpos Z (ε * U / 5) (by positivity)
  refine le_trans ?_ (hcheb.trans ?_)
  · refine Nat.cast_le.mpr (card_le_card fun w hw => ?_)
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    apply hw
    constructor <;> [skip; skip]
    · show ν - 5 / 4 * (ε * U) ≤ (∑ i, Z (w i)) / r
      linarith [hlt.1]
    · show (∑ i, Z (w i)) / r ≤ 2 * ν + ε * U / 5
      linarith [hlt.2]
  · have hden : 0 < (r : ℝ) * (ε * U / 5) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hKr : (0 : ℝ) ≤ K ^ r := by positivity
    have h51 : (51 / 50 * U ^ 2) * 24 ≤ r * (ε * U / 5) ^ 2 := by
      have e : (r : ℝ) * (ε * U / 5) ^ 2 = (r * ε ^ 2) * U ^ 2 / 25 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hr (sq_nonneg U)
      linarith
    have hv : L_var Z * 24 ≤ r * (ε * U / 5) ^ 2 := by linarith
    calc K ^ r * L_var Z * 24 = K ^ r * (L_var Z * 24) := by ring
      _ ≤ K ^ r * (r * (ε * U / 5) ^ 2) := mul_le_mul_of_nonneg_left hv hKr

end Main

end LEst

structure TauLawT (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d) (St : Stage n)
    (ωc : ΩC P n) : Prop where

  bip : ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v

  size : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ

  xp : 0 < Mhat → ∑ f : Tup (P.mU n) (TpE P n), ((MTSPS9F.peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℝ) ≤
    ((2 ^ P.mU n : ℕ) : ℝ) ^ (TpE P n) * (P.ε * (2 * Mhat / St.σ))


section Main
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

theorem tauHatT_acc_pf {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : MTSPS9F.Impl.Lawful im Mhat)
    (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St)
    (ωc : ΩC P n) (hT : TauLawT P d Mhat im St ωc) :
    prob (fun ωe : MTSPS9F.ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ∧
      MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 := by
  obtain ⟨a, ha, haa, hPstd⟩ := hP.hstd
  have hε := hP.hε
  obtain ⟨-, -, -, hσ, -⟩ := I_outcome_run hSt
  have hMh0 : 0 ≤ Mhat := (I_mst_nonneg hd).trans hM1
  have htau := him.cg_tau ωb St hSt ωc
  set G := im.cg St ωc
  set ν : ℝ := (matchingNumber G : ℝ)
  have hν0 : 0 ≤ ν := Nat.cast_nonneg _
  have hNeA : Nonempty (Tup (P.mA n) (P.sA n)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  refine (L_prob_snd (A := Tup (P.mA n) (P.sA n))
    (fun w : Fin (P.reps n) → MTSPS9F.ΩT P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ MTSPS9F.tauHat P d Mhat im St ωc w ∧
      MTSPS9F.tauHat P d Mhat im St ωc w ≤ im.tau St ωc))).trans_le ?_
  rcases hMh0.lt_or_eq with hMpos | hMz
  swap
  ·
    have hσ0 : St.σ = 0 := by rw [hσ, ← hMz]; simp
    have ht0 : im.tau St ωc = 0 := by rw [← htau, hσ0]; simp
    have hth : ∀ w, MTSPS9F.tauHat P d Mhat im St ωc w = 0 := by
      intro w; unfold MTSPS9F.tauHat; rw [hσ0]; simp
    refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; norm_num)
    intro w h; apply h; rw [hth, ht0, ← hMz]; simp

  have hn' : (Par.std P.ε a).n0 ≤ n := by rw [hPstd] at hn; exact hn
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hP.hε7 ha haa hn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hσpos : 0 < St.σ := by rw [hσ]; positivity
  set U : ℝ := 2 * Mhat / St.σ with hUdef
  have hU : U = 200 * n / P.ε := by
    rw [hUdef, hσ]; field_simp; norm_num
  have hUpos : 0 < U := by rw [hU]; positivity
  have hσU : St.σ * U = 2 * Mhat := by rw [hUdef]; field_simp
  obtain ⟨hsV, hsN, h1, h2, h3, hr⟩ := L_std_numerics hε hP.hε7 ha haa hn'
  rw [← hPstd] at hsV hsN h1 h2 h3 hr
  rw [← hU] at h1 h2 h3
  obtain ⟨side, hside⟩ := hT.bip
  have key := TL_Zbar_good (N := 2 ^ P.mU n) (T := TpE P n) (mR := P.mR n) (sV := P.sV n) (sN := P.sN n)
    (G := G) (im.pot St ωc) (P.thr n) (U := U) (by positivity) hsV hsN hT.size side hside hε hUpos
    (hT.xp hMpos) h1 h2 h3 (P.reps n) hr
  unfold prob
  have hcard : (Fintype.card (Fin (P.reps n) → MTSPS9F.ΩT P n) : ℝ) =
      (Fintype.card (L_Ω (2 ^ P.mU n) (TpE P n) (P.mR n) (P.sV n) (P.sN n)) : ℝ) ^ (P.reps n) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcard, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (key.trans (le_of_eq (by ring)))
  refine Nat.cast_le.mpr (card_le_card fun w hw => ?_)
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  intro hgood
  apply hw
  obtain ⟨hlo, hhi⟩ := hgood
  set Zb := (∑ i, MTSPS9F.Zone G (im.pot St ωc) (P.thr n) U (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2) / P.reps n
  have hth : MTSPS9F.tauHat P d Mhat im St ωc w = St.σ / 4 * max 0 (Zb - P.ε * U / 4) := rfl
  rw [hth, ← htau]
  have hεU : 0 ≤ P.ε * U := by positivity
  constructor
  · have hm : Zb - P.ε * U / 4 ≤ max 0 (Zb - P.ε * U / 4) := le_max_right _ _
    have : St.σ / 4 * (Zb - P.ε * U / 4) ≤ St.σ / 4 * max 0 (Zb - P.ε * U / 4) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have hεM : 0 ≤ P.ε * Mhat := by positivity
    nlinarith
  · have hm : max 0 (Zb - P.ε * U / 4) ≤ 2 * ν := max_le (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ St.σ / 4)
    linarith

end Main

end MTSPS9F

end TAUD1

section TAUD2
-- from Solutions.TAUD.Num









open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MTSPS9F
open MTSPS9E Finset GraphMatching

section Numerics
variable {n : ℕ}

/-- **`|X'|` bound for the new standard parameters** (`TauLawT.xp` with `ε·U* = 200 n`), any `cg`, `pot`. -/
theorem xp_std {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) (G : SimpleGraph (Fin (2 ^ (Par.std ε a).mU n)))
    (pot : Fin (2 ^ (Par.std ε a).mU n) → Finset (Fin (2 ^ (Par.std ε a).mU n))) :
    ∑ f : Fin (TpE (Par.std ε a) n) → Fin (2 ^ (Par.std ε a).mU n),
        ((MTSPS9F.peelXp G pot ((Par.std ε a).thr n) f).card : ℝ) ≤
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (TpE (Par.std ε a) n) * (200 * n) := by
  obtain ⟨Δ, hΔ⟩ := MetricTSPSublinear.alg91f_xp_num hε hε7 ha ha' hn
  have hmain := xp_sum_le G pot ((Par.std ε a).thr n) Δ (TpE (Par.std ε a) n)
  have hR : (((Par.std ε a).thr n : ℝ) + 1) * ∑ f : Fin (TpE (Par.std ε a) n) → Fin (2 ^ (Par.std ε a).mU n),
        ((MTSPS9F.peelXp G pot ((Par.std ε a).thr n) f).card : ℝ) ≤
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (TpE (Par.std ε a) n) * ((2 ^ (Par.std ε a).mU n : ℕ) * Δ) +
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) * ((2 ^ (Par.std ε a).mU n : ℕ) *
        (((2 ^ (Par.std ε a).mU n - (Δ + 1) : ℕ) : ℝ)) ^ (TpE (Par.std ε a) n)) := by
    exact_mod_cast hmain
  have hpos : (0 : ℝ) < ((Par.std ε a).thr n : ℝ) + 1 := by positivity
  exact le_of_mul_le_mul_left (hR.trans hΔ) hpos

end Numerics

end MTSPS9F

end TAUD2

section TAUD3
-- from Solutions.TAUD.Final








open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MTSPS9F
open MTSPS9E Finset GraphMatching

variable {n : ℕ}

theorem xp_std' {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) (mU T th : ℕ) (hmU : mU = (Par.std ε a).mU n) (hT : T = TpE (Par.std ε a) n)
    (hth : th = (Par.std ε a).thr n) (G : SimpleGraph (Fin (2 ^ mU))) (pot : Fin (2 ^ mU) → Finset (Fin (2 ^ mU))) :
    ∑ f : Fin T → Fin (2 ^ mU), ((MTSPS9F.peelXp G pot th f).card : ℝ) ≤
      ((2 ^ mU : ℕ) : ℝ) ^ T * (200 * n) := by
  subst hmU hT hth
  exact xp_std hε hε7 ha ha' hn G pot

theorem TauLawT.of_std {c : ℝ} {P : Par} (hP : P.Ok c) {d : Fin n → Fin n → ℝ} (hn : P.n0 ≤ n) {Mhat : ℝ}
    {im : Impl P d} {ωb : ΩB P n} {St : Stage n} (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n)
    (hbip : ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v)
    (hsize : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ) :
    TauLawT P d Mhat im St ωc := by
  refine ⟨hbip, hsize, fun hM => ?_⟩
  obtain ⟨a, ha, haa, hPstd⟩ := hP.hstd
  have hn' : (Par.std P.ε a).n0 ≤ n := by rw [hPstd] at hn; exact hn
  have hn20 : 2 ^ 20 ≤ n := I_n_big hP.hε hP.hε7 ha haa hn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmU : P.mU n = (Par.std P.ε a).mU n := by rw [hPstd]; rfl
  have hT : TpE P n = TpE (Par.std P.ε a) n := by rw [hPstd]; rfl
  have hth : P.thr n = (Par.std P.ε a).thr n := by rw [hPstd]; rfl
  have key := xp_std' hP.hε hP.hε7 ha haa hn' (P.mU n) (TpE P n) (P.thr n) hmU hT hth (im.cg St ωc) (im.pot St ωc)
  obtain ⟨-, -, -, hσ, -⟩ := I_outcome_run hSt
  have hU : P.ε * (2 * Mhat / St.σ) = 200 * n := by
    rw [hσ]; have := hP.hε; field_simp; ring
  rw [hU]
  exact key

/-- **τ̂ accuracy for the new spec** (Claim 9.11). -/
theorem tauHat_acc_new {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d)
    {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d)
    (him : MTSPS9F.Impl.Lawful2 im Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n)
    (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : MTSPS9F.ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ∧
      MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 :=
  tauHatT_acc_pf hP hd hM1 hn im him.toLawful ωb hb St hSt ωc
    (TauLawT.of_std hP hn hSt ωc (him.cg_bip ωb St hSt ωc) (him.cg_size ωb St hSt ωc))

end MTSPS9F

end TAUD3


open scoped Classical in
open MTSPS9E MetricTSPSublinear in
theorem solution {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : MTSPS9F.Impl.Lawful2 im Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : MTSPS9F.ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ∧ MTSPS9F.tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 :=
  MTSPS9F.tauHat_acc_new hP hd hM1 hn im him ωb hb St hSt ωc
