-- Prove2me | solution 1 for GnpColoring.lemma_3_23
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T13:55:41.675159+00:00
-- url     : https://prove2.me/submissions/2d4572bb-3092-4f8d-9f2a-a8937b45ec88

import Mathlib
import Definitions.hex_7c.hex_e6.Def_GnpColoring_IsUnicyclicBlock
import Definitions.hex_cd.hex_1f.Def_GnpColoring_blocks
import Definitions.hex_73.hex_67.Def_GnpColoring_IsValidPartition
import Definitions.hex_dd.hex_c0.Def_GnpColoring_IsFeasible
import Definitions.hex_92.hex_f1.Def_GnpColoring_PortCovBound

open scoped Classical
open Finset

namespace GnpColoring

-- Step 1: Elementary real inequality: ∏ (1 - s j) ≥ 1 - ∑ s j
private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (T : Finset ι) (s : ι → ℝ)
    (hs0 : ∀ i ∈ T, 0 ≤ s i) (hs1 : ∀ i ∈ T, s i ≤ 1) :
    1 - ∑ i ∈ T, s i ≤ ∏ i ∈ T, (1 - s i) := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hs0_T : ∀ i ∈ T, 0 ≤ s i := fun i hi => hs0 i (mem_insert_of_mem hi)
    have hs1_T : ∀ i ∈ T, s i ≤ 1 := fun i hi => hs1 i (mem_insert_of_mem hi)
    have ih' := ih hs0_T hs1_T
    have ha0 : 0 ≤ s a := hs0 a (mem_insert_self a T)
    have ha1 : s a ≤ 1 := hs1 a (mem_insert_self a T)
    have hsum_nn : 0 ≤ ∑ i ∈ T, s i := sum_nonneg hs0_T
    have h1 : (1 - s a) * (1 - ∑ i ∈ T, s i) ≤ (1 - s a) * ∏ i ∈ T, (1 - s i) :=
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha1)
    nlinarith

-- Step 2: Port degree and no-hub-near-port bounds from IsValidPartition
private lemma isRBreakpoint_of_mem_S {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} {S : Finset (Fin n)} (hS : IsValidPartition G d η A C D S)
    {s : Fin n} (hs : s ∈ S) (r : ℕ) : IsRBreakpoint G d η A C r s := by
  have hgb : s ∈ globalBreakpoints G d η A C := hS.2.1 hs
  rw [globalBreakpoints, mem_filter] at hgb
  exact hgb.2 r

private lemma vertexWeight_hub_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (d η A C : ℝ) (hd : 0 < d) (hα : 1 < alphaW C d) (_hA : 0 ≤ A)
    {v : Fin n} (hv : deltaBar d η < (G.degree v : ℝ)) :
    alphaW C d ^ A < vertexWeight G d η A C v := by
  dsimp only [vertexWeight]
  rw [if_neg (not_le.mpr hv)]
  have hα_pos : 0 < alphaW C d := by linarith
  have hpow_pos : 0 < alphaW C d ^ A := Real.rpow_pos_of_pos hα_pos A
  have hd_lt : d < (G.degree v : ℝ) := by
    dsimp only [deltaBar] at hv
    have : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd _
    linarith
  have h1 : 1 < (G.degree v : ℝ) / d := (one_lt_div hd).mpr hd_lt
  calc alphaW C d ^ A = alphaW C d ^ A * 1 := (mul_one _).symm
    _ < alphaW C d ^ A * ((G.degree v : ℝ) / d) := mul_lt_mul_of_pos_left h1 hpow_pos
    _ = alphaW C d ^ A * (G.degree v : ℝ) / d := by ring

private lemma port_not_hub {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D : ℝ} {S : Finset (Fin n)} (hd : 0 < d) (hα : 1 < alphaW C d)
    (hA1 : 1 < A) (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) {ρ : Fin n} (hρ : ρ ∈ ports G B) :
    (G.degree ρ : ℝ) ≤ deltaBar d η := by
  rw [ports, mem_filter] at hρ
  rcases hρ with ⟨_, s, hs_ext, hadj⟩
  have hsS : s ∈ S := by
    rw [extBoundary, mem_filter] at hs_ext
    rcases hs_ext with ⟨_, hsB, u, huB, hadj_su⟩
    by_contra hsS
    rw [blocks, mem_image] at hB
    rcases hB with ⟨v, _, rfl⟩
    simp only [blockOf, mem_filter, mem_univ, true_and] at huB
    rcases huB with ⟨hv, p, hp⟩
    exact hsB (mem_filter.mpr ⟨mem_univ _, hv, p.concat hadj_su.symm, fun z hz => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hp z hz
      · exact hsS⟩)
  have hs_le : (G.degree s : ℝ) ≤ deltaBar d η := by
    by_contra hgt
    have hgt' := lt_of_not_ge hgt
    have hbp := isRBreakpoint_of_mem_S G hS hsS 0 s SimpleGraph.Walk.nil
      SimpleGraph.Walk.IsPath.nil (by simp)
    simp only [SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at hbp
    have h1 : 1 ≤ alphaW C d ^ A := Real.one_le_rpow hα.le (by linarith)
    have h2 := vertexWeight_hub_ge G d η A C hd hα (by linarith) hgt'
    linarith
  by_contra hgt
  have hgt' := lt_of_not_ge hgt
  let P : G.Walk s ρ := SimpleGraph.Walk.cons hadj.symm SimpleGraph.Walk.nil
  have hP_path : P.IsPath := by
    simp only [P, SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.IsPath.nil,
      SimpleGraph.Walk.support_nil, List.mem_singleton, true_and]
    exact hadj.ne'
  have hbp := isRBreakpoint_of_mem_S G hS hsS 1 ρ P hP_path (by simp [P])
  simp only [P, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbp
  have hWs : vertexWeight G d η A C s = (alphaW C d)⁻¹ := by
    dsimp only [vertexWeight]; rw [if_pos hs_le]
  have hWρ := vertexWeight_hub_ge G d η A C hd hα (by linarith) hgt'
  have hαA : alphaW C d < alphaW C d ^ A := by
    calc alphaW C d = alphaW C d ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < alphaW C d ^ A := Real.rpow_lt_rpow_of_exponent_lt hα hA1
  have hprod_gt : 1 < vertexWeight G d η A C s * vertexWeight G d η A C ρ := by
    rw [hWs]
    have hα_pos : 0 < alphaW C d := by linarith
    calc (1 : ℝ) = (alphaW C d)⁻¹ * alphaW C d := (inv_mul_cancel₀ hα_pos.ne').symm
      _ < (alphaW C d)⁻¹ * alphaW C d ^ A := mul_lt_mul_of_pos_left hαA (inv_pos.mpr hα_pos)
      _ < (alphaW C d)⁻¹ * vertexWeight G d η A C ρ := mul_lt_mul_of_pos_left hWρ (inv_pos.mpr hα_pos)
  linarith

-- Step 3: Tree block -> SimpleGraph.IsTree on V = {v // v ∈ B}
private lemma inducedEdgeCount_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    inducedEdgeCount G B = (G.induce (B : Set (Fin n))).edgeFinset.card := by
  let H := G.induce (B : Set (Fin n))
  dsimp only [inducedEdgeCount]
  refine Finset.card_bij
    (fun p hp => s(⟨p.1, (mem_product.mp (mem_filter.mp hp).1).1⟩,
      ⟨p.2, (mem_product.mp (mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (mem_filter.mp hp).2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hlt₁ := (mem_filter.mp hp₁).2.1
    have hlt₂ := (mem_filter.mp hp₂).2.1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
    · have h1' : p₁.1 = p₂.2 := congrArg Subtype.val h1
      have h2' : p₁.2 = p₂.1 := congrArg Subtype.val h2
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hadj : G.Adj u.1 v.1 := he
      have hne : u.1 ≠ v.1 := G.ne_of_adj hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(u.1, v.1), mem_filter.mpr ⟨mem_product.mpr ⟨u.2, v.2⟩, hlt, hadj⟩, ?_⟩
        simp
      · refine ⟨(v.1, u.1), mem_filter.mpr ⟨mem_product.mpr ⟨v.2, u.2⟩, hgt, hadj.symm⟩, ?_⟩
        simp [Sym2.eq_swap]

private lemma isTree_of_isTreeBlock {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (hT : IsTreeBlock G B) : (G.induce (B : Set (Fin n))).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hT.1, ?_⟩
  have h1 : Nat.card ↑(G.induce (B : Set (Fin n))).edgeSet =
      (G.induce (B : Set (Fin n))).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h2 : Nat.card ↥(B : Set (Fin n)) = B.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [h1, h2, ← inducedEdgeCount_eq_card_edgeFinset G B]
  exact hT.2

-- Step 4: Directed subtrees of a finite tree T : SimpleGraph V
private noncomputable def treePath {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    T.Walk u v :=
  Classical.choose (hT.existsUnique_path u v).exists

private lemma treePath_isPath {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    (treePath T hT u v).IsPath :=
  Classical.choose_spec (hT.existsUnique_path u v).exists

private lemma treePath_eq_of_isPath {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p = treePath T hT u v :=
  congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩
    ⟨treePath T hT u v, treePath_isPath T hT u v⟩)

private noncomputable def subTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (u v : V) : Finset V :=
  univ.filter fun w => v ∉ (treePath T hT u w).support

private lemma mem_subTree_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    u ∈ subTree T hT u v := by
  rw [subTree, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have hnil : treePath T hT u u = SimpleGraph.Walk.nil :=
    (treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
  rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton]
  exact huv.symm

private lemma not_mem_subTree_other {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (u v : V) :
    v ∉ subTree T hT u v := by
  rw [subTree, mem_filter]
  intro ⟨_, hv⟩
  exact hv (treePath T hT u v).end_mem_support

private lemma subTree_partition {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    Disjoint (subTree T hT u v) (subTree T hT v u) ∧
      subTree T hT u v ∪ subTree T hT v u = univ := by
  have huv : u ≠ v := T.ne_of_adj hadj
  have hdisj : Disjoint (subTree T hT u v) (subTree T hT v u) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    rw [subTree, mem_filter] at h1 h2
    let p2 := treePath T hT v w
    let q : T.Walk u w := SimpleGraph.Walk.cons hadj p2
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨treePath_isPath T hT v w, h2.2⟩
    have hpeq : treePath T hT u w = q := (treePath_eq_of_isPath T hT q hq_path).symm
    have hv_in : v ∈ (treePath T hT u w).support := by
      rw [hpeq]
      simp only [q, SimpleGraph.Walk.support_cons, List.mem_cons]
      right; exact p2.start_mem_support
    exact h1.2 hv_in
  refine ⟨hdisj, ?_⟩
  ext w
  simp only [mem_union, mem_univ, iff_true]
  by_cases h1 : w ∈ subTree T hT u v
  · exact Or.inl h1
  · right
    rw [subTree, mem_filter] at h1 ⊢
    refine ⟨mem_univ _, fun hu => ?_⟩
    have hv_in : v ∈ (treePath T hT u w).support := by
      by_contra hnv
      exact h1 ⟨mem_univ _, hnv⟩
    let p1 := treePath T hT u w
    have hp1_path := treePath_isPath T hT u w
    let suf := p1.dropUntil v hv_in
    have hsuf_path : suf.IsPath := hp1_path.dropUntil hv_in
    have hsuf_eq : suf = treePath T hT v w := treePath_eq_of_isPath T hT suf hsuf_path
    rw [← hsuf_eq] at hu
    have hnd : p1.support.Nodup := hp1_path.support_nodup
    have htail : (p1.takeUntil v hv_in).support ++ suf.support.tail = p1.support := by
      have hspec := p1.take_spec hv_in
      have hs := congrArg SimpleGraph.Walk.support hspec
      rw [SimpleGraph.Walk.support_append] at hs
      exact hs
    have hu_take : u ∈ (p1.takeUntil v hv_in).support := (p1.takeUntil v hv_in).start_mem_support
    have hu_suf_tail : u ∉ suf.support.tail := by
      intro hmem
      have hnd2 := hnd
      rw [← htail] at hnd2
      exact (List.nodup_append.mp hnd2).2.2 u hu_take u hmem rfl
    have hcons : suf.support = v :: suf.support.tail := by
      cases hsuf : suf with
      | nil => simp
      | cons _ _ => simp
    rw [hcons, List.mem_cons] at hu
    rcases hu with rfl | hu_tail
    · exact huv rfl
    · exact hu_suf_tail hu_tail

private lemma subTree_mem_of_mem_path {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {u v w z : V}
    (hw : w ∈ subTree T hT u v) (hz : z ∈ (treePath T hT u w).support) :
    z ∈ subTree T hT u v := by
  rw [subTree, mem_filter] at hw ⊢
  refine ⟨mem_univ _, fun hv => hw.2 ?_⟩
  let p := treePath T hT u w
  have hp_path := treePath_isPath T hT u w
  have hpre_path : (p.takeUntil z hz).IsPath := hp_path.takeUntil hz
  have hpre_eq : p.takeUntil z hz = treePath T hT u z := treePath_eq_of_isPath T hT _ hpre_path
  have hv' : v ∈ (p.takeUntil z hz).support := by rwa [hpre_eq]
  have hspec := congrArg SimpleGraph.Walk.support (p.take_spec hz)
  rw [SimpleGraph.Walk.support_append] at hspec
  rw [← hspec]
  exact List.mem_append_left _ hv'

private lemma subTree_adj_only_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {u v w₁ w₂ : V} (hadj : T.Adj u v)
    (hw₁ : w₁ ∈ subTree T hT u v) (hw₂ : w₂ ∈ subTree T hT v u) (hadj' : T.Adj w₁ w₂) :
    w₁ = u ∧ w₂ = v := by
  have hpart := subTree_partition T hT hadj
  have hw₂_not : w₂ ∉ subTree T hT u v := Finset.disjoint_right.mp hpart.1 hw₂
  let p1 := treePath T hT u w₁
  have hp1_path := treePath_isPath T hT u w₁
  let p : T.Walk u w₂ := p1.concat hadj'
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.concat_isPath_iff]
    exact ⟨hp1_path, fun hmem => hw₂_not (subTree_mem_of_mem_path T hT hw₁ hmem)⟩
  have hpeq : p = treePath T hT u w₂ := treePath_eq_of_isPath T hT p hp_path
  have hv_in : v ∈ (treePath T hT u w₂).support := by
    by_contra hnv
    exact hw₂_not (by rw [subTree, mem_filter]; exact ⟨mem_univ _, hnv⟩)
  rw [← hpeq] at hv_in
  change v ∈ (p1.concat hadj').support at hv_in
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv_in
  have hw₂_eq : w₂ = v := by
    rcases hv_in with hv1 | rfl
    · exact False.elim ((mem_filter.mp hw₁).2 hv1)
    · rfl
  -- Now prove w₁ = u symmetrically
  have hw₁_not : w₁ ∉ subTree T hT v u := Finset.disjoint_left.mp hpart.1 hw₁
  let q2 := treePath T hT v w₂
  have hq2_path := treePath_isPath T hT v w₂
  let q : T.Walk v w₁ := q2.concat hadj'.symm
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.concat_isPath_iff]
    exact ⟨hq2_path, fun hmem => hw₁_not (subTree_mem_of_mem_path T hT hw₂ hmem)⟩
  have hqeq : q = treePath T hT v w₁ := treePath_eq_of_isPath T hT q hq_path
  have hu_in : u ∈ (treePath T hT v w₁).support := by
    by_contra hnu
    exact hw₁_not (by rw [subTree, mem_filter]; exact ⟨mem_univ _, hnu⟩)
  rw [← hqeq] at hu_in
  change u ∈ (q2.concat hadj'.symm).support at hu_in
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu_in
  have hw₁_eq : w₁ = u := by
    rcases hu_in with hu2 | rfl
    · exact False.elim ((mem_filter.mp hw₂).2 hu2)
    · rfl
  exact ⟨hw₁_eq, hw₂_eq⟩

private lemma subTree_children_partition {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    ((↑((T.neighborFinset u).erase v) : Set V).PairwiseDisjoint fun w => subTree T hT w u) ∧
      ((T.neighborFinset u).erase v).biUnion (fun w => subTree T hT w u) =
        (subTree T hT u v).erase u := by
  have huv : u ≠ v := T.ne_of_adj hadj
  have hdisj_pair : (↑((T.neighborFinset u).erase v) : Set V).PairwiseDisjoint
      (fun w => subTree T hT w u) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [mem_coe, mem_erase, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [subTree, mem_filter] at hz₁ hz₂
    let p1 : T.Walk u z := SimpleGraph.Walk.cons hw₁.2 (treePath T hT w₁ z)
    let p2 : T.Walk u z := SimpleGraph.Walk.cons hw₂.2 (treePath T hT w₂ z)
    have hp1 : p1.IsPath := by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT w₁ z, hz₁.2⟩
    have hp2 : p2.IsPath := by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT w₂ z, hz₂.2⟩
    have heq := (treePath_eq_of_isPath T hT p1 hp1).trans (treePath_eq_of_isPath T hT p2 hp2).symm
    have hfirst : w₁ = w₂ := by
      have hs := congrArg (fun p : T.Walk u z => p.getVert 1) heq
      simpa [p1, p2] using hs
    exact hne hfirst
  refine ⟨hdisj_pair, ?_⟩
  ext z
  simp only [mem_biUnion, mem_erase, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨w, ⟨hwv, huw⟩, hzw⟩
    rw [subTree, mem_filter] at hzw ⊢
    refine ⟨fun hzu => by subst hzu; exact hzw.2 (treePath T hT w z).end_mem_support, mem_univ _, fun hv => ?_⟩
    let p1 : T.Walk u z := SimpleGraph.Walk.cons huw (treePath T hT w z)
    have hp1 : p1.IsPath := by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT w z, hzw.2⟩
    have heq := treePath_eq_of_isPath T hT p1 hp1
    rw [← heq] at hv
    change v ∈ (SimpleGraph.Walk.cons huw (treePath T hT w z)).support at hv
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv_wz
    · exact huv rfl
    · let q : T.Walk w v := SimpleGraph.Walk.cons huw.symm (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      have hq_path : q.IsPath := by
        dsimp only [q]
        rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨⟨SimpleGraph.Walk.IsPath.nil, by simp [huv]⟩, ?_⟩
        simp [hwv, huw.ne']
      have hq_eq : treePath T hT w v = q := (treePath_eq_of_isPath T hT q hq_path).symm
      let pwz := treePath T hT w z
      have hpre_eq : pwz.takeUntil v hv_wz = treePath T hT w v :=
        treePath_eq_of_isPath T hT _ ((treePath_isPath T hT w z).takeUntil hv_wz)
      have hu_in_q : u ∈ q.support := by simp [q]
      rw [← hq_eq, ← hpre_eq] at hu_in_q
      have hspec := congrArg SimpleGraph.Walk.support (pwz.take_spec hv_wz)
      rw [SimpleGraph.Walk.support_append] at hspec
      have hu_in_wz : u ∈ pwz.support := by
        rw [← hspec]; exact List.mem_append_left _ hu_in_q
      exact hzw.2 hu_in_wz
  · rintro ⟨hzu, hzs⟩
    rw [subTree, mem_filter] at hzs
    let p := treePath T hT u z
    have hp_path := treePath_isPath T hT u z
    cases hp : p with
    | nil => exact False.elim (hzu rfl)
    | @cons _ w _ huw p_wz =>
      have hp' : (SimpleGraph.Walk.cons huw p_wz).IsPath := hp ▸ hp_path
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp'
      have hp_wz_path : p_wz.IsPath := hp'.1
      have hu_notin : u ∉ p_wz.support := hp'.2
      have hwv : w ≠ v := by
        intro hwv_eq; subst hwv_eq
        apply hzs.2
        rw [show treePath T hT u z = SimpleGraph.Walk.cons huw p_wz from hp]
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        right; exact p_wz.start_mem_support
      have hp_wz_eq : p_wz = treePath T hT w z := treePath_eq_of_isPath T hT p_wz hp_wz_path
      refine ⟨w, ⟨hwv, huw⟩, ?_⟩
      rw [subTree, mem_filter]
      exact ⟨mem_univ _, hp_wz_eq ▸ hu_notin⟩

-- Step 5: Proper list-colorings, partition functions Z, and Bernoulli bound
private def IsProperOn {V : Type*} {q : ℕ} [NeZero q] (T : SimpleGraph V)
    (L : V → Finset (Fin q)) (U : Finset V) (τ : V → Fin q) : Prop :=
  (∀ x ∈ U, τ x ∈ L x) ∧
  (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → τ x ≠ τ y) ∧
  (∀ x ∉ U, τ x = 0)

private noncomputable def zCard {V : Type*} {q : ℕ} [NeZero q] (T : SimpleGraph V)
    (L : V → Finset (Fin q)) (U : Finset V) (u : V) (c : Fin q) : ℕ :=
  Nat.card {τ : V → Fin q // IsProperOn T L U τ ∧ τ u = c}

private noncomputable def zTot {V : Type*} {q : ℕ} [NeZero q] (T : SimpleGraph V)
    (L : V → Finset (Fin q)) (U : Finset V) : ℕ :=
  Nat.card {τ : V → Fin q // IsProperOn T L U τ}

private lemma zTot_pos_of_univ {V : Type*} [Fintype V] {q : ℕ} [NeZero q] (T : SimpleGraph V)
    (L : V → Finset (Fin q)) (hfeas : ∃ τ, IsProperOn T L univ τ) (U : Finset V) :
    0 < zTot T L U := by
  rcases hfeas with ⟨τ, hτ1, hτ2, _⟩
  let τU : V → Fin q := fun w => if w ∈ U then τ w else 0
  have hτU : IsProperOn T L U τU := by
    refine ⟨fun x hx => ?_, fun x hx y hy hadj => ?_, fun x hx => ?_⟩
    · simp [τU, hx]; exact hτ1 x (mem_univ _)
    · simp [τU, hx, hy]; exact hτ2 x (mem_univ _) y (mem_univ _) hadj
    · simp [τU, hx]
  have : Nonempty {τ : V → Fin q // IsProperOn T L U τ} := ⟨⟨τU, hτU⟩⟩
  exact Nat.card_pos

private lemma zTot_eq_sum_zCard {V : Type*} [Finite V] {q : ℕ} [NeZero q] (T : SimpleGraph V)
    (L : V → Finset (Fin q)) (U : Finset V) (u : V) :
    zTot T L U = ∑ c : Fin q, zCard T L U u c := by
  let e : {τ : V → Fin q // IsProperOn T L U τ} ≃
      Σ c : Fin q, {τ : V → Fin q // IsProperOn T L U τ ∧ τ u = c} :=
    { toFun := fun ⟨τ, hτ⟩ => ⟨τ u, ⟨τ, hτ, rfl⟩⟩
      invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
  rw [zTot, Nat.card_congr e, Nat.card_sigma]
  rfl

private lemma zCard_ne_eq_sub {V : Type*} [Finite V] {q : ℕ} [NeZero q] (T : SimpleGraph V)
    (L : V → Finset (Fin q)) (U : Finset V) (u : V) (c : Fin q) :
    Nat.card {τ : V → Fin q // IsProperOn T L U τ ∧ τ u ≠ c} =
      zTot T L U - zCard T L U u c := by
  let e : {τ : V → Fin q // IsProperOn T L U τ ∧ τ u ≠ c} ≃
      Σ c' : {c' : Fin q // c' ≠ c}, {τ : V → Fin q // IsProperOn T L U τ ∧ τ u = c'.1} :=
    { toFun := fun ⟨τ, hτ, hne⟩ => ⟨⟨τ u, hne⟩, ⟨τ, hτ, rfl⟩⟩
      invFun := fun ⟨c', ⟨τ, hτ, hc'⟩⟩ => ⟨τ, hτ, hc' ▸ c'.2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨c', hc'⟩, ⟨τ, hτ, h⟩⟩ => by
        dsimp at h ⊢
        cases h; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have h1 : (∑ c' : {c' : Fin q // c' ≠ c}, zCard T L U u c'.1) =
      ∑ c' ∈ univ.erase c, zCard T L U u c' := by
    rw [← Finset.sum_subtype (univ.erase c) (fun x => by simp)]
  change (∑ c' : {c' : Fin q // c' ≠ c}, zCard T L U u c'.1) = zTot T L U - zCard T L U u c
  rw [h1, zTot_eq_sum_zCard T L U u, ← Finset.add_sum_erase univ (zCard T L U u) (mem_univ c)]
  omega

private lemma zCard_subTree_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q)) {u v : V} (hadj : T.Adj u v)
    (c : Fin q) :
    zCard T L (subTree T hT u v) u c =
      if c ∈ L u then
        ∏ w ∈ (T.neighborFinset u).erase v,
          (zTot T L (subTree T hT w u) - zCard T L (subTree T hT w u) w c)
      else 0 := by
  have hpart := subTree_children_partition T hT hadj
  have huv : u ≠ v := T.ne_of_adj hadj
  have hu_mem : u ∈ subTree T hT u v := mem_subTree_self T hT huv
  by_cases hcL : c ∈ L u
  · rw [if_pos hcL]
    let ch := (T.neighborFinset u).erase v
    let e : {τ : V → Fin q // IsProperOn T L (subTree T hT u v) τ ∧ τ u = c} ≃
        ((w : ch) → {τw : V → Fin q // IsProperOn T L (subTree T hT w.1 u) τw ∧ τw w.1 ≠ c}) :=
      { toFun := fun x w =>
          let τ := x.1
          let hτ1 := x.2.1.1
          let hτ2 := x.2.1.2.1
          let hτu := x.2.2
          let hw := w.2
          have huw : T.Adj u w.1 := (SimpleGraph.mem_neighborFinset ..).mp (mem_erase.mp hw).2
          have hsub : subTree T hT w.1 u ⊆ (subTree T hT u v).erase u := by
            rw [← hpart.2]; exact subset_biUnion_of_mem (fun y => subTree T hT y u) hw
          have hw_mem : w.1 ∈ subTree T hT w.1 u := mem_subTree_self T hT huw.ne'
          ⟨fun z => if z ∈ subTree T hT w.1 u then τ z else 0,
            ⟨fun z hz => by simp only [hz, ↓reduceIte]; exact hτ1 z (mem_erase.mp (hsub hz)).2,
             fun z₁ hz₁ z₂ hz₂ hadj' => by
               simp only [hz₁, hz₂, ↓reduceIte]
               exact hτ2 z₁ (mem_erase.mp (hsub hz₁)).2 z₂ (mem_erase.mp (hsub hz₂)).2 hadj',
             fun z hz => by simp [hz]⟩,
            by
              simp only [hw_mem, ↓reduceIte]
              rw [← hτu]
              exact hτ2 w.1 (mem_erase.mp (hsub hw_mem)).2 u hu_mem huw.symm⟩
        invFun := fun f =>
          let τ : V → Fin q := fun z =>
            if z = u then c
            else if hz : ∃ w ∈ ch, z ∈ subTree T hT w u then
              (f ⟨hz.choose, hz.choose_spec.1⟩).1 z
            else 0
          have hτ_on : ∀ (w : ch) {z : V}, z ∈ subTree T hT w.1 u → τ z = (f w).1 z := by
            intro w z hz
            have hzu : z ≠ u := fun h => not_mem_subTree_other T hT w.1 u (h ▸ hz)
            have hex : ∃ w' ∈ ch, z ∈ subTree T hT w' u := ⟨w.1, w.2, hz⟩
            simp only [τ, if_neg hzu, dif_pos hex]
            have hweq : hex.choose = w.1 := by
              by_contra hne
              have hdisj := hpart.1 (mem_coe.mpr hex.choose_spec.1) (mem_coe.mpr w.2) hne
              exact Finset.disjoint_left.mp hdisj hex.choose_spec.2 hz
            have hweq' : (⟨hex.choose, hex.choose_spec.1⟩ : ch) = w := Subtype.ext hweq
            exact congrArg (fun a : ch => (f a).1 z) hweq'
          ⟨τ,
            ⟨fun z hz => by
              by_cases hzu : z = u
              · subst hzu; simp [τ, hcL]
              · have hz' : z ∈ (subTree T hT u v).erase u := mem_erase.mpr ⟨hzu, hz⟩
                rw [← hpart.2, mem_biUnion] at hz'
                rcases hz' with ⟨w, hw, hzw⟩
                rw [hτ_on ⟨w, hw⟩ hzw]
                exact (f ⟨w, hw⟩).2.1.1 z hzw,
             fun z₁ hz₁ z₂ hz₂ hadj' => by
               by_cases hz₁u : z₁ = u <;> by_cases hz₂u : z₂ = u
               · subst hz₁u; subst hz₂u; exact False.elim (T.loopless.irrefl _ hadj')
               · have hz₂' : z₂ ∈ (subTree T hT u v).erase u := mem_erase.mpr ⟨hz₂u, hz₂⟩
                 rw [← hpart.2, mem_biUnion] at hz₂'
                 rcases hz₂' with ⟨w, hw, hzw⟩
                 have huw : T.Adj u w := (SimpleGraph.mem_neighborFinset ..).mp (mem_erase.mp hw).2
                 have hcut := subTree_adj_only_root T hT huw (mem_subTree_self T hT huw.ne) hzw (hz₁u ▸ hadj')
                 have hw_eq : z₂ = w := hcut.2
                 change τ z₁ ≠ τ z₂
                 have hz₁_val : τ z₁ = c := by rw [hz₁u]; simp [τ]
                 rw [hz₁_val, hτ_on ⟨w, hw⟩ hzw]
                 have hne := (f ⟨w, hw⟩).2.2
                 rw [hw_eq]
                 exact hne.symm
               · have hz₁' : z₁ ∈ (subTree T hT u v).erase u := mem_erase.mpr ⟨hz₁u, hz₁⟩
                 rw [← hpart.2, mem_biUnion] at hz₁'
                 rcases hz₁' with ⟨w, hw, hzw⟩
                 have huw : T.Adj u w := (SimpleGraph.mem_neighborFinset ..).mp (mem_erase.mp hw).2
                 have hcut := subTree_adj_only_root T hT huw (mem_subTree_self T hT huw.ne) hzw (hz₂u ▸ hadj'.symm)
                 have hw_eq : z₁ = w := hcut.2
                 change τ z₁ ≠ τ z₂
                 have hz₂_val : τ z₂ = c := by rw [hz₂u]; simp [τ]
                 rw [hz₂_val, hτ_on ⟨w, hw⟩ hzw]
                 have hne := (f ⟨w, hw⟩).2.2
                 rw [hw_eq]
                 exact hne
               · have hz₁' : z₁ ∈ (subTree T hT u v).erase u := mem_erase.mpr ⟨hz₁u, hz₁⟩
                 have hz₂' : z₂ ∈ (subTree T hT u v).erase u := mem_erase.mpr ⟨hz₂u, hz₂⟩
                 rw [← hpart.2, mem_biUnion] at hz₁' hz₂'
                 rcases hz₁' with ⟨w₁, hw₁, hzw₁⟩
                 rcases hz₂' with ⟨w₂, hw₂, hzw₂⟩
                 by_cases hw12 : w₁ = w₂
                 · subst hw12
                   rw [hτ_on ⟨w₁, hw₁⟩ hzw₁, hτ_on ⟨w₁, hw₁⟩ hzw₂]
                   exact (f ⟨w₁, hw₁⟩).2.1.2.1 z₁ hzw₁ z₂ hzw₂ hadj'
                 · have huw₁ : T.Adj u w₁ := (SimpleGraph.mem_neighborFinset ..).mp (mem_erase.mp hw₁).2
                   have hsub₂ : subTree T hT w₂ u ⊆ subTree T hT u w₁ := by
                     intro x hx
                     have hp := (subTree_partition T hT huw₁).2
                     have hxu : x ∈ subTree T hT w₂ u := hx
                     have hnot : x ∉ subTree T hT w₁ u :=
                       Finset.disjoint_left.mp (hpart.1 (mem_coe.mpr hw₂) (mem_coe.mpr hw₁) (Ne.symm hw12)) hxu
                     have : x ∈ subTree T hT w₁ u ∪ subTree T hT u w₁ := by rw [union_comm, hp]; exact mem_univ _
                     exact (mem_union.mp this).resolve_left hnot
                   have hcut := subTree_adj_only_root T hT huw₁.symm hzw₁ (hsub₂ hzw₂) hadj'
                   exfalso
                   have hcut2 : z₂ = u := hcut.2
                   rw [hcut2] at hzw₂
                   exact not_mem_subTree_other T hT w₂ u hzw₂,
             fun z hz => by
               have hzu : z ≠ u := fun h => hz (h ▸ hu_mem)
               have hnex : ¬ ∃ w ∈ ch, z ∈ subTree T hT w u := by
                 rintro ⟨w, hw, hzw⟩
                 have hsub : subTree T hT w u ⊆ (subTree T hT u v).erase u := by
                   rw [← hpart.2]; exact subset_biUnion_of_mem (fun x => subTree T hT x u) hw
                 exact hz (mem_erase.mp (hsub hzw)).2
               simp [τ, hzu, hnex]⟩,
            by simp [τ]⟩
        left_inv := fun ⟨τ, hτ, hτu⟩ => by
          refine Subtype.ext (funext fun z => ?_)
          by_cases hzu : z = u
          · subst hzu; simp [hτu]
          · by_cases hz : z ∈ subTree T hT u v
            · have hz' : z ∈ (subTree T hT u v).erase u := mem_erase.mpr ⟨hzu, hz⟩
              rw [← hpart.2, mem_biUnion] at hz'
              rcases hz' with ⟨w, hw, hzw⟩
              have hex : ∃ w' ∈ ch, z ∈ subTree T hT w' u := ⟨w, hw, hzw⟩
              dsimp only
              rw [if_neg hzu, dif_pos hex]
              exact if_pos hex.choose_spec.2
            · have hnex : ¬ ∃ w ∈ ch, z ∈ subTree T hT w u := by
                rintro ⟨w, hw, hzw⟩
                have hsub : subTree T hT w u ⊆ (subTree T hT u v).erase u := by
                  rw [← hpart.2]; exact subset_biUnion_of_mem (fun x => subTree T hT x u) hw
                exact hz (mem_erase.mp (hsub hzw)).2
              dsimp only
              rw [if_neg hzu, dif_neg hnex]
              exact (hτ.2.2 z hz).symm
        right_inv := fun f => by
          refine funext fun p => Subtype.ext (funext fun z => ?_)
          have hw := p.2
          by_cases hzw : z ∈ subTree T hT p.1 u
          · have hzu : z ≠ u := fun h => not_mem_subTree_other T hT p.1 u (h ▸ hzw)
            have hex : ∃ w' ∈ ch, z ∈ subTree T hT w' u := ⟨p.1, hw, hzw⟩
            dsimp only
            rw [if_pos hzw, if_neg hzu, dif_pos hex]
            have hweq : (⟨hex.choose, hex.choose_spec.1⟩ : ch) = p := by
              refine Subtype.ext ?_
              by_contra hne
              exact Finset.disjoint_left.mp (hpart.1 (mem_coe.mpr hex.choose_spec.1) (mem_coe.mpr hw) hne)
                hex.choose_spec.2 hzw
            exact congrArg (fun a : ch => (f a).1 z) hweq
          · dsimp only
            rw [if_neg hzw]
            exact ((f p).2.1.2.2 z hzw).symm }
    rw [zCard, Nat.card_congr e, Nat.card_pi]
    have hprod : (∏ w : ch, Nat.card {τw : V → Fin q // IsProperOn T L (subTree T hT w.1 u) τw ∧ τw w.1 ≠ c}) =
        ∏ w ∈ ch, (zTot T L (subTree T hT w u) - zCard T L (subTree T hT w u) w c) := by
      rw [← Finset.prod_coe_sort ch]
      refine prod_congr rfl fun w _ => zCard_ne_eq_sub T L (subTree T hT w u) w c
    exact hprod
  · rw [if_neg hcL]
    have hem : IsEmpty {τ : V → Fin q // IsProperOn T L (subTree T hT u v) τ ∧ τ u = c} :=
      ⟨fun ⟨τ, hτ, hτu⟩ => hcL (hτu ▸ hτ.1 u hu_mem)⟩
    exact Nat.card_of_isEmpty

private noncomputable def tildePi {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q)) (u v : V) (c : Fin q) : ℝ :=
  (zCard T L (subTree T hT u v) u c : ℝ) / (zTot T L (subTree T hT u v) : ℝ)

private lemma tildePi_nonneg {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q)) (u v : V) (c : Fin q) :
    0 ≤ tildePi T hT L u v c := by
  dsimp only [tildePi]; positivity

private lemma tildePi_sum_one {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn T L univ τ) (u v : V) :
    ∑ c : Fin q, tildePi T hT L u v c = 1 := by
  dsimp only [tildePi]
  rw [← sum_div]
  have hpos : (zTot T L (subTree T hT u v) : ℝ) ≠ 0 := by
    exact_mod_cast (zTot_pos_of_univ T L hfeas (subTree T hT u v)).ne'
  have hsum : (∑ c : Fin q, (zCard T L (subTree T hT u v) u c : ℝ)) =
      (zTot T L (subTree T hT u v) : ℝ) := by
    exact_mod_cast (zTot_eq_sum_zCard T L (subTree T hT u v) u).symm
  rw [hsum, div_self hpos]

private lemma tildePi_le_inv_a {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn T L univ τ) {u v : V} (hadj : T.Adj u v)
    {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ ((L u).card : ℝ) - (((T.neighborFinset u).erase v).card : ℝ)) :
    ∀ c : Fin q, tildePi T hT L u v c ≤ a⁻¹ := by
  let ch := (T.neighborFinset u).erase v
  have hZpos : ∀ w ∈ ch, (0 : ℝ) < zTot T L (subTree T hT w u) := fun w _ => by
    exact_mod_cast zTot_pos_of_univ T L hfeas (subTree T hT w u)
  let Zprod : ℝ := ∏ w ∈ ch, (zTot T L (subTree T hT w u) : ℝ)
  have hZprod_pos : 0 < Zprod := prod_pos fun w hw => hZpos w hw
  have hz_eq : ∀ c : Fin q, (zCard T L (subTree T hT u v) u c : ℝ) =
      if c ∈ L u then Zprod * ∏ w ∈ ch, (1 - tildePi T hT L w u c) else 0 := by
    intro c
    rw [zCard_subTree_eq T hT L hadj c]
    split_ifs with hc
    · rw [Nat.cast_prod]
      have hsub : ∀ w ∈ ch,
          ((zTot T L (subTree T hT w u) - zCard T L (subTree T hT w u) w c : ℕ) : ℝ) =
          (zTot T L (subTree T hT w u) : ℝ) * (1 - tildePi T hT L w u c) := fun w hw => by
        have hle : zCard T L (subTree T hT w u) w c ≤ zTot T L (subTree T hT w u) := by
          rw [zTot_eq_sum_zCard T L (subTree T hT w u) w]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
        rw [Nat.cast_sub hle]
        dsimp only [tildePi]
        have hpos := (hZpos w hw).ne'
        field_simp [hpos]
      rw [prod_congr rfl hsub, prod_mul_distrib]
    · simp
  have hsum_ge : Zprod * a ≤ (zTot T L (subTree T hT u v) : ℝ) := by
    have hztot_eq : (zTot T L (subTree T hT u v) : ℝ) =
        ∑ c ∈ L u, Zprod * ∏ w ∈ ch, (1 - tildePi T hT L w u c) := by
      have h1 : (zTot T L (subTree T hT u v) : ℝ) = ∑ c : Fin q, (zCard T L (subTree T hT u v) u c : ℝ) := by
        exact_mod_cast zTot_eq_sum_zCard T L (subTree T hT u v) u
      rw [h1]
      simp_rw [hz_eq]
      rw [← sum_filter]
      refine sum_congr (by ext c; simp) fun _ _ => rfl
    rw [hztot_eq, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hZprod_pos.le
    have hterm : ∀ c ∈ L u, 1 - ∑ w ∈ ch, tildePi T hT L w u c ≤ ∏ w ∈ ch, (1 - tildePi T hT L w u c) :=
      fun c _ => prod_one_sub_ge_one_sub_sum ch (fun w => tildePi T hT L w u c)
        (fun w _ => tildePi_nonneg T hT L w u c)
        (fun w hw => by
          rw [← tildePi_sum_one T hT L hfeas w u]
          exact single_le_sum (fun x _ => tildePi_nonneg T hT L w u x) (mem_univ c))
    have hsum1 : ∑ c ∈ L u, (1 - ∑ w ∈ ch, tildePi T hT L w u c) ≤
        ∑ c ∈ L u, ∏ w ∈ ch, (1 - tildePi T hT L w u c) := sum_le_sum hterm
    have hsum2 : ((L u).card : ℝ) - (ch.card : ℝ) ≤ ∑ c ∈ L u, (1 - ∑ w ∈ ch, tildePi T hT L w u c) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
      have hle_ch : ∑ w ∈ ch, ∑ c ∈ L u, tildePi T hT L w u c ≤ (ch.card : ℝ) := by
        calc ∑ w ∈ ch, ∑ c ∈ L u, tildePi T hT L w u c
            ≤ ∑ w ∈ ch, ∑ c : Fin q, tildePi T hT L w u c :=
              sum_le_sum fun w _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun c _ _ => tildePi_nonneg T hT L w u c)
          _ = ∑ _w ∈ ch, (1 : ℝ) := sum_congr rfl fun w _ => tildePi_sum_one T hT L hfeas w u
          _ = (ch.card : ℝ) := by simp
      linarith
    linarith
  intro c
  dsimp only [tildePi]
  have hnum_le : (zCard T L (subTree T hT u v) u c : ℝ) ≤ Zprod := by
    rw [hz_eq c]
    split_ifs
    · refine mul_le_of_le_one_right hZprod_pos.le ?_
      refine prod_le_one (fun w _ => sub_nonneg.mpr (by
        rw [← tildePi_sum_one T hT L hfeas w u]
        exact single_le_sum (fun x _ => tildePi_nonneg T hT L w u x) (mem_univ c)))
        (fun w _ => sub_le_self _ (tildePi_nonneg T hT L w u c))
    · exact hZprod_pos.le
  have hztot_pos : (0 : ℝ) < zTot T L (subTree T hT u v) := by
    exact_mod_cast zTot_pos_of_univ T L hfeas (subTree T hT u v)
  rw [div_le_iff₀ hztot_pos]
  calc (zCard T L (subTree T hT u v) u c : ℝ) ≤ Zprod := hnum_le
    _ = a⁻¹ * (Zprod * a) := by field_simp [ha_pos.ne']
    _ ≤ a⁻¹ * (zTot T L (subTree T hT u v) : ℝ) := mul_le_mul_of_nonneg_left hsum_ge (inv_pos.mpr ha_pos).le

-- Step 6: Pure Fin q edge L2-contraction lemmas
private noncomputable def edgeCond {q : ℕ} (p₁ : Fin q → ℝ) (f : Fin q → ℝ) (c' : Fin q) : ℝ :=
  if 1 - p₁ c' = 0 then 0
  else (∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) / (1 - p₁ c')

private lemma edgeCond_mean_zero {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (hp₁_nn : ∀ c, 0 ≤ p₁ c) (hp₁_sum : ∑ c, p₁ c = 1) (hp₂_sum : ∑ c, p₂ c = 1)
    (hS : ∑ c, p₁ c * p₂ c < 1)
    (f : Fin q → ℝ)
    (hf0 : ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c = 0) :
    ∑ c', (p₂ c' * (1 - p₁ c') / (1 - ∑ a, p₁ a * p₂ a)) * edgeCond p₁ f c' = 0 := by
  set S := ∑ a, p₁ a * p₂ a
  have h1S : 1 - S ≠ 0 := (sub_pos.mpr hS).ne'
  have hp₁_c0 : ∀ c', 1 - p₁ c' = 0 → ∀ c, c ≠ c' → p₁ c = 0 := fun c' hc' c hne => by
    have h1 : p₁ c' = 1 := by linarith
    have hsum : p₁ c' + ∑ x ∈ univ.erase c', p₁ x = 1 := by
      rw [← hp₁_sum]; exact Finset.add_sum_erase univ p₁ (mem_univ c')
    have hzero : ∑ x ∈ univ.erase c', p₁ x = 0 := by linarith
    exact le_antisymm (by
      rw [← hzero]
      exact Finset.single_le_sum (fun x _ => hp₁_nn x) (mem_erase.mpr ⟨hne, mem_univ c⟩)) (hp₁_nn c)
  have hsum_term : ∀ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' =
      (1 - S)⁻¹ * (p₂ c' * ∑ c, if c ≠ c' then p₁ c * f c else 0) := by
    intro c'
    dsimp only [edgeCond]
    by_cases h1 : 1 - p₁ c' = 0
    · rw [if_pos h1, mul_zero]
      have hzero : (∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) = 0 :=
        sum_eq_zero fun c _ => by
          split_ifs with hne
          · rw [hp₁_c0 c' h1 c hne, zero_mul]
          · rfl
      rw [hzero, mul_zero, mul_zero]
    · rw [if_neg h1]; field_simp [h1S, h1]
  simp_rw [hsum_term, ← mul_sum]
  have hswap : (∑ c', p₂ c' * ∑ c, if c ≠ c' then p₁ c * f c else 0) =
      ∑ c, p₁ c * (1 - p₂ c) * f c := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have h1 : (∑ c', p₂ c' * (if c ≠ c' then p₁ c * f c else 0)) =
        (p₁ c * f c) * ∑ c' ∈ univ.erase c, p₂ c' := by
      have h2 : ∀ c', p₂ c' * (if c ≠ c' then p₁ c * f c else 0) =
          if c' ≠ c then (p₁ c * f c) * p₂ c' else 0 := fun c' => by
        by_cases h : c ≠ c'
        · rw [if_pos h, if_pos h.symm]; ring
        · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]
      simp_rw [h2, ← sum_filter, ← mul_sum]
      refine congrArg _ (sum_congr (by ext c'; simp [mem_erase]) fun _ _ => rfl)
    rw [h1]
    have hsum2 : p₂ c + ∑ c' ∈ univ.erase c, p₂ c' = 1 := by
      rw [← hp₂_sum]; exact Finset.add_sum_erase univ p₂ (mem_univ c)
    have hsub : ∑ c' ∈ univ.erase c, p₂ c' = 1 - p₂ c := by linarith
    rw [hsub]; ring
  rw [hswap]
  have hf0' : (1 - S)⁻¹ * ∑ c, p₁ c * (1 - p₂ c) * f c = 0 := by
    rw [mul_sum, ← hf0]
    refine sum_congr rfl fun c _ => by ring
  exact hf0'

private lemma edgeCond_l2_le_one {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (hp₁_nn : ∀ c, 0 ≤ p₁ c) (hp₂_nn : ∀ c, 0 ≤ p₂ c)
    (hp₁_sum : ∑ c, p₁ c = 1) (hp₂_sum : ∑ c, p₂ c = 1)
    (hS : ∑ c, p₁ c * p₂ c < 1) (f : Fin q → ℝ) :
    ∑ c', (p₂ c' * (1 - p₁ c') / (1 - ∑ a, p₁ a * p₂ a)) * edgeCond p₁ f c' ^ 2 ≤
      ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c ^ 2 := by
  set S := ∑ a, p₁ a * p₂ a
  have h1S_pos : 0 < 1 - S := sub_pos.mpr hS
  have hp₁_le : ∀ c, p₁ c ≤ 1 := fun c => by
    rw [← hp₁_sum]; exact single_le_sum (fun x _ => hp₁_nn x) (mem_univ c)
  have hsum_ne : ∀ c', (∑ c : Fin q, if c ≠ c' then p₁ c else 0) = 1 - p₁ c' := fun c' => by
    rw [← sum_filter]
    have h1 : univ.filter (fun c => c ≠ c') = univ.erase c' := by ext c; simp
    rw [h1]
    have h2 := Finset.add_sum_erase univ p₁ (mem_univ c')
    linarith
  have hterm : ∀ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' ^ 2 ≤
      (p₂ c' / (1 - S)) * ∑ c : Fin q, if c ≠ c' then p₁ c * f c ^ 2 else 0 := by
    intro c'
    dsimp only [edgeCond]
    by_cases h1 : 1 - p₁ c' = 0
    · rw [if_pos h1, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (div_nonneg (hp₂_nn c') h1S_pos.le)
        (sum_nonneg fun c _ => by split_ifs; exact mul_nonneg (hp₁_nn c) (sq_nonneg _); rfl)
    · rw [if_neg h1]
      have h1_pos : 0 < 1 - p₁ c' := lt_of_le_of_ne (sub_nonneg.mpr (hp₁_le c')) (Ne.symm h1)
      have hcs := sum_mul_sq_le_sq_mul_sq univ
        (fun c : Fin q => if c ≠ c' then Real.sqrt (p₁ c) else 0)
        (fun c : Fin q => if c ≠ c' then Real.sqrt (p₁ c) * f c else 0)
      have hL : (∑ c : Fin q, (if c ≠ c' then Real.sqrt (p₁ c) else 0) *
          (if c ≠ c' then Real.sqrt (p₁ c) * f c else 0)) =
          ∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0 := by
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ c'
        · rw [if_pos hc, if_pos hc, if_pos hc]
          calc Real.sqrt (p₁ c) * (Real.sqrt (p₁ c) * f c)
              = (Real.sqrt (p₁ c) * Real.sqrt (p₁ c)) * f c := by ring
            _ = p₁ c * f c := by rw [Real.mul_self_sqrt (hp₁_nn c)]
        · simp [hc]
      have hR1 : (∑ c : Fin q, (if c ≠ c' then Real.sqrt (p₁ c) else 0) ^ 2) = 1 - p₁ c' := by
        rw [← hsum_ne c']
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ c' <;> simp [hc, Real.sq_sqrt (hp₁_nn c)]
      have hR2 : (∑ c : Fin q, (if c ≠ c' then Real.sqrt (p₁ c) * f c else 0) ^ 2) =
          ∑ c : Fin q, if c ≠ c' then p₁ c * f c ^ 2 else 0 := by
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ c'
        · simp [hc, mul_pow, Real.sq_sqrt (hp₁_nn c)]
        · simp [hc]
      rw [hL, hR1, hR2] at hcs
      have hdiv : ((∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) / (1 - p₁ c')) ^ 2 * (1 - p₁ c') ≤
          ∑ c : Fin q, if c ≠ c' then p₁ c * f c ^ 2 else 0 := by
        rw [div_pow, sq (1 - p₁ c'), ← div_div, div_mul_cancel₀ _ h1_pos.ne', div_le_iff₀ h1_pos]
        linarith
      calc (p₂ c' * (1 - p₁ c') / (1 - S)) *
            ((∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) / (1 - p₁ c')) ^ 2
          = (p₂ c' / (1 - S)) *
              (((∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) / (1 - p₁ c')) ^ 2 * (1 - p₁ c')) := by ring
        _ ≤ (p₂ c' / (1 - S)) * ∑ c : Fin q, if c ≠ c' then p₁ c * f c ^ 2 else 0 :=
            mul_le_mul_of_nonneg_left hdiv (div_nonneg (hp₂_nn c') h1S_pos.le)
  calc ∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' ^ 2
      ≤ ∑ c', (p₂ c' / (1 - S)) * ∑ c : Fin q, if c ≠ c' then p₁ c * f c ^ 2 else 0 :=
          sum_le_sum fun c' _ => hterm c'
    _ = ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c ^ 2 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        have h1 : (∑ c', (p₂ c' / (1 - S)) * if c ≠ c' then p₁ c * f c ^ 2 else 0) =
            (p₁ c * f c ^ 2 / (1 - S)) * ∑ c' ∈ univ.erase c, p₂ c' := by
          have h2 : ∀ c', (p₂ c' / (1 - S)) * (if c ≠ c' then p₁ c * f c ^ 2 else 0) =
              if c' ≠ c then (p₁ c * f c ^ 2 / (1 - S)) * p₂ c' else 0 := fun c' => by
            by_cases h : c ≠ c'
            · rw [if_pos h, if_pos h.symm]; ring
            · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]
          simp_rw [h2, ← sum_filter, ← mul_sum]
          refine congrArg _ (sum_congr (by ext c'; simp [mem_erase]) fun _ _ => rfl)
        rw [h1]
        have hsum2 : p₂ c + ∑ c' ∈ univ.erase c, p₂ c' = 1 := by
          rw [← hp₂_sum]; exact Finset.add_sum_erase univ p₂ (mem_univ c)
        have hsub : ∑ c' ∈ univ.erase c, p₂ c' = 1 - p₂ c := by linarith
        rw [hsub]; ring

private lemma edgeCond_l2_le_one_side {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (hp₁_nn : ∀ c, 0 ≤ p₁ c) (hp₂_nn : ∀ c, 0 ≤ p₂ c)
    (hp₁_sum : ∑ c, p₁ c = 1) (hp₂_sum : ∑ c, p₂ c = 1)
    (hS : ∑ c, p₁ c * p₂ c < 1)
    {m₁ : ℝ} (hm₁ : ∀ c, p₁ c ≤ m₁) (hm₁_half : m₁ ≤ 1 / 2)
    (f : Fin q → ℝ)
    (hf0 : ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c = 0) :
    ∑ c', (p₂ c' * (1 - p₁ c') / (1 - ∑ a, p₁ a * p₂ a)) * edgeCond p₁ f c' ^ 2 ≤
      5 * m₁ * ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c ^ 2 := by
  set S := ∑ a, p₁ a * p₂ a
  have h1S_pos : 0 < 1 - S := sub_pos.mpr hS
  have hm₁_nn : 0 ≤ m₁ := by
    by_cases hq : 0 < q
    · exact le_trans (hp₁_nn ⟨0, hq⟩) (hm₁ ⟨0, hq⟩)
    · have : q = 0 := by omega
      subst this; simp at hp₁_sum
  have hα0 : ∑ c, p₁ c * f c = ∑ c, p₁ c * p₂ c * f c := by
    have h1 : (1 - S) * ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c = 0 := by rw [hf0, mul_zero]
    have h2 : (1 - S) * ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c =
        ∑ c, (p₁ c * f c - p₁ c * p₂ c * f c) := by
      rw [mul_sum]; refine sum_congr rfl fun c _ => ?_; field_simp [h1S_pos.ne']
    rw [h2, sum_sub_distrib, sub_eq_zero] at h1
    exact h1
  have h1m₁_pos : 0 < 1 - m₁ := by linarith
  let A : Fin q → ℝ := fun c' => ∑ c : Fin q, if c ≠ c' then p₂ c * p₁ c * f c else 0
  let B : Fin q → ℝ := fun c' => (1 - p₂ c') * p₁ c' * f c'
  have hnum_eq : ∀ c', (∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) = A c' - B c' := by
    intro c'
    have h1 : (∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) =
        (∑ c, p₁ c * f c) - p₁ c' * f c' := by
      rw [← sum_filter]
      have hf : univ.filter (fun c => c ≠ c') = univ.erase c' := by ext c; simp
      rw [hf]
      have hadd := Finset.add_sum_erase univ (fun c => p₁ c * f c) (mem_univ c')
      linarith
    have h2 : A c' = (∑ c, p₂ c * p₁ c * f c) - p₂ c' * p₁ c' * f c' := by
      dsimp only [A]
      rw [← sum_filter]
      have hf : univ.filter (fun c => c ≠ c') = univ.erase c' := by ext c; simp
      rw [hf]
      have hadd := Finset.add_sum_erase univ (fun c => p₂ c * p₁ c * f c) (mem_univ c')
      linarith
    have h3 : (∑ c, p₁ c * f c) = ∑ c, p₂ c * p₁ c * f c := by
      rw [hα0]; refine sum_congr rfl fun c _ => by ring
    dsimp only [B]
    linarith
  have hA_sum : ∑ c', p₂ c' * A c' ^ 2 ≤ m₁ * ∑ c, p₁ c * (1 - p₂ c) * f c ^ 2 := by
    have hA_sq : ∀ c', A c' ^ 2 ≤ m₁ * ∑ c : Fin q, if c ≠ c' then p₂ c * p₁ c * f c ^ 2 else 0 := by
      intro c'
      have hcs := sum_mul_sq_le_sq_mul_sq univ
        (fun c => if c ≠ c' then Real.sqrt (p₂ c * p₁ c) else 0)
        (fun c => if c ≠ c' then Real.sqrt (p₂ c * p₁ c) * f c else 0)
      have hL : (∑ c, (if c ≠ c' then Real.sqrt (p₂ c * p₁ c) else 0) *
          (if c ≠ c' then Real.sqrt (p₂ c * p₁ c) * f c else 0)) = A c' := by
        dsimp only [A]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ c'
        · rw [if_pos hc, if_pos hc, if_pos hc]
          calc Real.sqrt (p₂ c * p₁ c) * (Real.sqrt (p₂ c * p₁ c) * f c)
              = (Real.sqrt (p₂ c * p₁ c) * Real.sqrt (p₂ c * p₁ c)) * f c := by ring
            _ = p₂ c * p₁ c * f c := by rw [Real.mul_self_sqrt (mul_nonneg (hp₂_nn c) (hp₁_nn c))]
        · simp [hc]
      have hR1 : (∑ c, (if c ≠ c' then Real.sqrt (p₂ c * p₁ c) else 0) ^ 2) ≤ m₁ := by
        calc ∑ c, (if c ≠ c' then Real.sqrt (p₂ c * p₁ c) else 0) ^ 2
            = ∑ c, if c ≠ c' then p₂ c * p₁ c else 0 := by
                refine sum_congr rfl fun c _ => ?_
                by_cases hc : c ≠ c'
                · simp [hc, Real.sq_sqrt (mul_nonneg (hp₂_nn c) (hp₁_nn c))]
                · simp [hc]
          _ ≤ ∑ c, p₂ c * m₁ := by
                refine sum_le_sum fun c _ => ?_
                split_ifs
                · exact mul_le_mul_of_nonneg_left (hm₁ c) (hp₂_nn c)
                · exact mul_nonneg (hp₂_nn c) hm₁_nn
          _ = m₁ := by rw [← sum_mul, hp₂_sum, one_mul]
      have hR2 : (∑ c, (if c ≠ c' then Real.sqrt (p₂ c * p₁ c) * f c else 0) ^ 2) =
          ∑ c, if c ≠ c' then p₂ c * p₁ c * f c ^ 2 else 0 := by
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ c'
        · simp [hc, mul_pow, Real.sq_sqrt (mul_nonneg (hp₂_nn c) (hp₁_nn c))]
        · simp [hc]
      rw [hL, hR2] at hcs
      have hnonneg : 0 ≤ ∑ c, if c ≠ c' then p₂ c * p₁ c * f c ^ 2 else 0 :=
        sum_nonneg fun c _ => by split_ifs; exact mul_nonneg (mul_nonneg (hp₂_nn c) (hp₁_nn c)) (sq_nonneg _); rfl
      exact le_trans hcs (mul_le_mul_of_nonneg_right hR1 hnonneg)
    calc ∑ c', p₂ c' * A c' ^ 2
        ≤ ∑ c', p₂ c' * (m₁ * ∑ c, if c ≠ c' then p₂ c * p₁ c * f c ^ 2 else 0) :=
            sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (hA_sq c') (hp₂_nn c')
      _ = m₁ * ∑ c, p₂ c * p₁ c * f c ^ 2 * ∑ c' ∈ univ.erase c, p₂ c' := by
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun c _ => ?_
            have h1 : (∑ c', p₂ c' * (m₁ * if c ≠ c' then p₂ c * p₁ c * f c ^ 2 else 0)) =
                ∑ c' ∈ univ.erase c, m₁ * (p₂ c * p₁ c * f c ^ 2 * p₂ c') := by
              have h2 : ∀ c', p₂ c' * (m₁ * if c ≠ c' then p₂ c * p₁ c * f c ^ 2 else 0) =
                  if c' ≠ c then m₁ * (p₂ c * p₁ c * f c ^ 2 * p₂ c') else 0 := fun c' => by
                by_cases h : c ≠ c'
                · rw [if_pos h, if_pos h.symm]; ring
                · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero, mul_zero]
              simp_rw [h2, ← sum_filter]
              exact sum_congr (by ext c'; simp [mem_erase]) fun _ _ => rfl
            exact h1
      _ = m₁ * ∑ c, p₂ c * (p₁ c * (1 - p₂ c) * f c ^ 2) := by
            congr 1; refine sum_congr rfl fun c _ => ?_
            have hsum2 : p₂ c + ∑ c' ∈ univ.erase c, p₂ c' = 1 := by
              rw [← hp₂_sum]; exact Finset.add_sum_erase univ p₂ (mem_univ c)
            have hsub : ∑ c' ∈ univ.erase c, p₂ c' = 1 - p₂ c := by linarith
            rw [hsub]; ring
      _ ≤ m₁ * ∑ c, 1 * (p₁ c * (1 - p₂ c) * f c ^ 2) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) hm₁_nn
            have hp₂_le1 : p₂ c ≤ 1 := by
              rw [← hp₂_sum]; exact single_le_sum (fun x _ => hp₂_nn x) (mem_univ c)
            have hnn : 0 ≤ p₁ c * (1 - p₂ c) * f c ^ 2 :=
              mul_nonneg (mul_nonneg (hp₁_nn c) (sub_nonneg.mpr hp₂_le1)) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right hp₂_le1 hnn
      _ = m₁ * ∑ c, p₁ c * (1 - p₂ c) * f c ^ 2 := by simp_rw [one_mul]
  have hB_sum : ∑ c', p₂ c' * B c' ^ 2 ≤ (1 / 4 : ℝ) * m₁ * ∑ c, p₁ c * (1 - p₂ c) * f c ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun c' _ => ?_
    have hp₂_le1 : p₂ c' ≤ 1 := by
      rw [← hp₂_sum]; exact single_le_sum (fun x _ => hp₂_nn x) (mem_univ c')
    have hq4 : p₂ c' * (1 - p₂ c') ≤ 1 / 4 := by nlinarith [sq_nonneg (p₂ c' - 1 / 2)]
    have hnn : 0 ≤ p₁ c' * (1 - p₂ c') * f c' ^ 2 :=
      mul_nonneg (mul_nonneg (hp₁_nn c') (sub_nonneg.mpr hp₂_le1)) (sq_nonneg _)
    calc p₂ c' * B c' ^ 2
        = (p₂ c' * (1 - p₂ c')) * p₁ c' * (p₁ c' * (1 - p₂ c') * f c' ^ 2) := by dsimp only [B]; ring
      _ ≤ (1 / 4 : ℝ) * m₁ * (p₁ c' * (1 - p₂ c') * f c' ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hnn
          exact mul_le_mul hq4 (hm₁ c') (hp₁_nn c') (by norm_num)
  have hterm_bd : ∀ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' ^ 2 ≤
      (2 / ((1 - m₁) * (1 - S))) * (p₂ c' * (A c' ^ 2 + B c' ^ 2)) := by
    intro c'
    dsimp only [edgeCond]
    by_cases h1 : 1 - p₁ c' = 0
    · rw [if_pos h1, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg h1m₁_pos.le h1S_pos.le))
        (mul_nonneg (hp₂_nn c') (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    · rw [if_neg h1, hnum_eq c']
      have hp₁_le1 : p₁ c' ≤ 1 := by
        rw [← hp₁_sum]; exact single_le_sum (fun x _ => hp₁_nn x) (mem_univ c')
      have h1_pos : 0 < 1 - p₁ c' := lt_of_le_of_ne (sub_nonneg.mpr hp₁_le1) (Ne.symm h1)
      have h1_ge : 1 - m₁ ≤ 1 - p₁ c' := sub_le_sub_left (hm₁ c') 1
      have hsq : (A c' - B c') ^ 2 ≤ 2 * (A c' ^ 2 + B c' ^ 2) := by
        nlinarith [sq_nonneg (A c' + B c')]
      calc (p₂ c' * (1 - p₁ c') / (1 - S)) * ((A c' - B c') / (1 - p₁ c')) ^ 2
          = (p₂ c' / ((1 - p₁ c') * (1 - S))) * (A c' - B c') ^ 2 := by field_simp [h1_pos.ne', h1S_pos.ne']
        _ ≤ (p₂ c' / ((1 - m₁) * (1 - S))) * (2 * (A c' ^ 2 + B c' ^ 2)) := by
            refine mul_le_mul ?_ hsq (sq_nonneg _) (div_nonneg (hp₂_nn c') (mul_nonneg h1m₁_pos.le h1S_pos.le))
            refine div_le_div_of_nonneg_left (hp₂_nn c') (mul_pos h1m₁_pos h1S_pos)
              (mul_le_mul_of_nonneg_right h1_ge h1S_pos.le)
        _ = (2 / ((1 - m₁) * (1 - S))) * (p₂ c' * (A c' ^ 2 + B c' ^ 2)) := by ring
  calc ∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' ^ 2
      ≤ ∑ c', (2 / ((1 - m₁) * (1 - S))) * (p₂ c' * (A c' ^ 2 + B c' ^ 2)) :=
          sum_le_sum fun c' _ => hterm_bd c'
    _ = (2 / ((1 - m₁) * (1 - S))) * (∑ c', p₂ c' * A c' ^ 2 + ∑ c', p₂ c' * B c' ^ 2) := by
          rw [← mul_sum, ← sum_add_distrib]
          congr 1; refine sum_congr rfl fun c' _ => by ring
    _ ≤ (2 / ((1 - m₁) * (1 - S))) * ((5 / 4 : ℝ) * m₁ * ∑ c, p₁ c * (1 - p₂ c) * f c ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (mul_nonneg h1m₁_pos.le h1S_pos.le))
          linarith
    _ = (5 * m₁ / (2 * (1 - m₁))) * ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c ^ 2 := by
          rw [← mul_assoc, mul_sum, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          field_simp [h1S_pos.ne', h1m₁_pos.ne']; ring
    _ ≤ 5 * m₁ * ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c ^ 2 := by
          have hcoeff : 5 * m₁ / (2 * (1 - m₁)) ≤ 5 * m₁ := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          refine mul_le_mul_of_nonneg_right hcoeff ?_
          refine sum_nonneg fun c _ => ?_
          have hp₂_le1 : p₂ c ≤ 1 := by
            rw [← hp₂_sum]; exact single_le_sum (fun x _ => hp₂_nn x) (mem_univ c)
          exact mul_nonneg (div_nonneg (mul_nonneg (hp₁_nn c) (sub_nonneg.mpr hp₂_le1)) h1S_pos.le) (sq_nonneg _)

private lemma edgeCond_l2_le_two_side {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (hp₁_nn : ∀ c, 0 ≤ p₁ c) (hp₂_nn : ∀ c, 0 ≤ p₂ c)
    (hp₁_sum : ∑ c, p₁ c = 1) (hp₂_sum : ∑ c, p₂ c = 1)
    (hS : ∑ c, p₁ c * p₂ c < 1)
    {m₁ m₂ : ℝ} (hm₁ : ∀ c, p₁ c ≤ m₁) (hm₂ : ∀ c, p₂ c ≤ m₂)
    (hm₁_half : m₁ ≤ 1 / 2) (hm₂_half : m₂ ≤ 1 / 2)
    (f : Fin q → ℝ)
    (hf0 : ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c = 0) :
    ∑ c', (p₂ c' * (1 - p₁ c') / (1 - ∑ a, p₁ a * p₂ a)) * edgeCond p₁ f c' ^ 2 ≤
      9 * m₁ * m₂ * ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c ^ 2 := by
  set S := ∑ a, p₁ a * p₂ a
  have h1S_pos : 0 < 1 - S := sub_pos.mpr hS
  let h := edgeCond p₁ f
  have hh0 := edgeCond_mean_zero p₁ p₂ hp₁_nn hp₁_sum hp₂_sum hS f hf0
  have hS_le : S ≤ m₁ := by
    calc S = ∑ c, p₁ c * p₂ c := rfl
      _ ≤ ∑ c, m₁ * p₂ c := sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hm₁ c) (hp₂_nn c)
      _ = m₁ := by rw [← mul_sum, hp₂_sum, mul_one]
  have hm₁_nn : 0 ≤ m₁ := by
    by_cases hq : 0 < q
    · exact le_trans (hp₁_nn ⟨0, hq⟩) (hm₁ ⟨0, hq⟩)
    · have hq0 : q = 0 := by omega
      subst hq0; simp at hp₁_sum
  have hm₂_nn : 0 ≤ m₂ := by
    by_cases hq : 0 < q
    · exact le_trans (hp₂_nn ⟨0, hq⟩) (hm₂ ⟨0, hq⟩)
    · have hq0 : q = 0 := by omega
      subst hq0; simp at hp₂_sum
  have h1 : (∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * h c' ^ 2) =
      (1 - S)⁻¹ * ((∑ c, p₁ c * f c) * (∑ c', p₂ c' * h c') - ∑ c, p₁ c * p₂ c * f c * h c) := by
    have hL : (∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * h c' ^ 2) =
        (1 - S)⁻¹ * ∑ c', p₂ c' * (∑ c, if c ≠ c' then p₁ c * f c else 0) * h c' := by
      rw [mul_sum]
      refine sum_congr rfl fun c' _ => ?_
      dsimp only [h, edgeCond]
      by_cases h1p : 1 - p₁ c' = 0
      · rw [if_pos h1p, zero_pow two_ne_zero, mul_zero]
        have hp₁_c0 : ∀ c, c ≠ c' → p₁ c = 0 := fun c hne => by
          have hc1 : p₁ c' = 1 := by linarith
          have hadd := Finset.add_sum_erase univ p₁ (mem_univ c')
          have hzero : ∑ x ∈ univ.erase c', p₁ x = 0 := by linarith
          exact le_antisymm (by rw [← hzero]; exact single_le_sum (fun x _ => hp₁_nn x) (mem_erase.mpr ⟨hne, mem_univ c⟩)) (hp₁_nn c)
        have hz : (∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) = 0 := sum_eq_zero fun c _ => by
          split_ifs with hne; rw [hp₁_c0 c hne, zero_mul]; rfl
        rw [hz, mul_zero, mul_zero]
      · rw [if_neg h1p]; field_simp [h1S_pos.ne', h1p]
    rw [hL]; congr 1
    have hswap : (∑ c', p₂ c' * (∑ c, if c ≠ c' then p₁ c * f c else 0) * h c') =
        (∑ c, p₁ c * f c) * (∑ c', p₂ c' * h c') - ∑ c, p₁ c * p₂ c * f c * h c := by
      have ht : ∀ c', p₂ c' * (∑ c, if c ≠ c' then p₁ c * f c else 0) * h c' =
          (∑ c, p₁ c * f c) * (p₂ c' * h c') - p₁ c' * p₂ c' * f c' * h c' := fun c' => by
        have hs : (∑ c, if c ≠ c' then p₁ c * f c else 0) = (∑ c, p₁ c * f c) - p₁ c' * f c' := by
          rw [← sum_filter]
          have hf : univ.filter (fun c => c ≠ c') = univ.erase c' := by ext c; simp
          rw [hf]
          have hadd := Finset.add_sum_erase univ (fun c => p₁ c * f c) (mem_univ c')
          linarith
        rw [hs]; ring
      simp_rw [ht, sum_sub_distrib, ← mul_sum]
    exact hswap
  have hf_shift : (∑ c, p₁ c * f c) = ∑ c, p₁ c * p₂ c * f c := by
    have h2 : (1 - S) * ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c = 0 := by rw [hf0, mul_zero]
    have h3 : (1 - S) * ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c =
        ∑ c, (p₁ c * f c - p₁ c * p₂ c * f c) := by
      rw [mul_sum]; refine sum_congr rfl fun c _ => ?_; field_simp [h1S_pos.ne']
    rw [h3, sum_sub_distrib, sub_eq_zero] at h2; exact h2
  have hh_shift : (∑ c', p₂ c' * h c') = ∑ c', p₁ c' * p₂ c' * h c' := by
    have h2 : (1 - S) * ∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * h c' = 0 := by rw [hh0, mul_zero]
    have h3 : (1 - S) * ∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * h c' =
        ∑ c', (p₂ c' * h c' - p₁ c' * p₂ c' * h c') := by
      rw [mul_sum]; refine sum_congr rfl fun c' _ => ?_; field_simp [h1S_pos.ne']
    rw [h3, sum_sub_distrib, sub_eq_zero] at h2; exact h2
  rw [hf_shift, hh_shift] at h1
  let Vf := ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c ^ 2
  let Vh := ∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * h c' ^ 2
  let μf := ∑ c, p₁ c * p₂ c * f c ^ 2
  let μh := ∑ c, p₁ c * p₂ c * h c ^ 2
  have hμf_nn : 0 ≤ μf := sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hp₁_nn c) (hp₂_nn c)) (sq_nonneg _)
  have hμh_nn : 0 ≤ μh := sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hp₁_nn c) (hp₂_nn c)) (sq_nonneg _)
  have hS_nn : 0 ≤ S := sum_nonneg fun c _ => mul_nonneg (hp₁_nn c) (hp₂_nn c)
  have hcs1 : |(∑ c, p₁ c * p₂ c * f c * h c)| ≤ Real.sqrt μf * Real.sqrt μh := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun c => Real.sqrt (p₁ c * p₂ c) * f c)
      (fun c => Real.sqrt (p₁ c * p₂ c) * h c)
    have hL : (∑ c, (Real.sqrt (p₁ c * p₂ c) * f c) * (Real.sqrt (p₁ c * p₂ c) * h c)) =
        ∑ c, p₁ c * p₂ c * f c * h c := by
      refine sum_congr rfl fun c _ => ?_
      calc (Real.sqrt (p₁ c * p₂ c) * f c) * (Real.sqrt (p₁ c * p₂ c) * h c)
          = (Real.sqrt (p₁ c * p₂ c) * Real.sqrt (p₁ c * p₂ c)) * f c * h c := by ring
        _ = p₁ c * p₂ c * f c * h c := by rw [Real.mul_self_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    have hR1 : (∑ c, (Real.sqrt (p₁ c * p₂ c) * f c) ^ 2) = μf := by
      refine sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    have hR2 : (∑ c, (Real.sqrt (p₁ c * p₂ c) * h c) ^ 2) = μh := by
      refine sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    rw [hL, hR1, hR2] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hμf_nn] at hsq
    exact hsq
  have hcs2 : |(∑ c, p₁ c * p₂ c * f c) * (∑ c', p₁ c' * p₂ c' * h c')| ≤
      S * Real.sqrt μf * Real.sqrt μh := by
    have hf_cs := sum_mul_sq_le_sq_mul_sq univ
      (fun c => Real.sqrt (p₁ c * p₂ c)) (fun c => Real.sqrt (p₁ c * p₂ c) * f c)
    have hh_cs := sum_mul_sq_le_sq_mul_sq univ
      (fun c => Real.sqrt (p₁ c * p₂ c)) (fun c => Real.sqrt (p₁ c * p₂ c) * h c)
    have h1f : (∑ c, Real.sqrt (p₁ c * p₂ c) * (Real.sqrt (p₁ c * p₂ c) * f c)) = ∑ c, p₁ c * p₂ c * f c := by
      refine sum_congr rfl fun c _ => ?_
      calc Real.sqrt (p₁ c * p₂ c) * (Real.sqrt (p₁ c * p₂ c) * f c)
          = (Real.sqrt (p₁ c * p₂ c) * Real.sqrt (p₁ c * p₂ c)) * f c := by ring
        _ = p₁ c * p₂ c * f c := by rw [Real.mul_self_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    have h1h : (∑ c, Real.sqrt (p₁ c * p₂ c) * (Real.sqrt (p₁ c * p₂ c) * h c)) = ∑ c, p₁ c * p₂ c * h c := by
      refine sum_congr rfl fun c _ => ?_
      calc Real.sqrt (p₁ c * p₂ c) * (Real.sqrt (p₁ c * p₂ c) * h c)
          = (Real.sqrt (p₁ c * p₂ c) * Real.sqrt (p₁ c * p₂ c)) * h c := by ring
        _ = p₁ c * p₂ c * h c := by rw [Real.mul_self_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    have hS_sq : (∑ c, Real.sqrt (p₁ c * p₂ c) ^ 2) = S := by
      refine sum_congr rfl fun c _ => Real.sq_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))
    have hf_sq : (∑ c, (Real.sqrt (p₁ c * p₂ c) * f c) ^ 2) = μf := by
      refine sum_congr rfl fun c _ => by rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    have hh_sq : (∑ c, (Real.sqrt (p₁ c * p₂ c) * h c) ^ 2) = μh := by
      refine sum_congr rfl fun c _ => by rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp₁_nn c) (hp₂_nn c))]
    rw [h1f, hS_sq, hf_sq] at hf_cs
    rw [h1h, hS_sq, hh_sq] at hh_cs
    have hf_abs : |∑ c, p₁ c * p₂ c * f c| ≤ Real.sqrt S * Real.sqrt μf := by
      have := Real.sqrt_le_sqrt hf_cs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hS_nn] at this
    have hh_abs : |∑ c, p₁ c * p₂ c * h c| ≤ Real.sqrt S * Real.sqrt μh := by
      have := Real.sqrt_le_sqrt hh_cs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hS_nn] at this
    rw [abs_mul]
    calc |∑ c, p₁ c * p₂ c * f c| * |∑ c', p₁ c' * p₂ c' * h c'|
        ≤ (Real.sqrt S * Real.sqrt μf) * (Real.sqrt S * Real.sqrt μh) :=
            mul_le_mul hf_abs hh_abs (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (Real.sqrt S * Real.sqrt S) * Real.sqrt μf * Real.sqrt μh := by ring
      _ = S * Real.sqrt μf * Real.sqrt μh := by rw [Real.mul_self_sqrt hS_nn]
  have hμf_le : μf ≤ (m₂ / (1 - m₂)) * (1 - S) * Vf := by
    have ht : ∀ c, p₁ c * p₂ c * f c ^ 2 ≤ (m₂ / (1 - m₂)) * (p₁ c * (1 - p₂ c) * f c ^ 2) := fun c => by
      have h1m₂ : 0 < 1 - m₂ := by linarith
      have hp₂_c : 1 - m₂ ≤ 1 - p₂ c := sub_le_sub_left (hm₂ c) 1
      calc p₁ c * p₂ c * f c ^ 2
          ≤ p₁ c * m₂ * f c ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm₂ c) (hp₁_nn c)) (sq_nonneg _)
        _ = (m₂ / (1 - m₂)) * (p₁ c * (1 - m₂) * f c ^ 2) := by field_simp [h1m₂.ne']
        _ ≤ (m₂ / (1 - m₂)) * (p₁ c * (1 - p₂ c) * f c ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hm₂_nn h1m₂.le)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₂_c (hp₁_nn c)) (sq_nonneg _)
    calc μf ≤ ∑ c, (m₂ / (1 - m₂)) * (p₁ c * (1 - p₂ c) * f c ^ 2) := sum_le_sum fun c _ => ht c
      _ = (m₂ / (1 - m₂)) * (1 - S) * Vf := by
          dsimp only [Vf]; rw [← mul_sum, mul_assoc]; congr 1
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          field_simp [h1S_pos.ne']
  have hμh_le : μh ≤ (m₁ / (1 - m₁)) * (1 - S) * Vh := by
    have ht : ∀ c, p₁ c * p₂ c * h c ^ 2 ≤ (m₁ / (1 - m₁)) * (p₂ c * (1 - p₁ c) * h c ^ 2) := fun c => by
      have h1m₁ : 0 < 1 - m₁ := by linarith
      have hp₁_c : 1 - m₁ ≤ 1 - p₁ c := sub_le_sub_left (hm₁ c) 1
      calc p₁ c * p₂ c * h c ^ 2
          ≤ m₁ * p₂ c * h c ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm₁ c) (hp₂_nn c)) (sq_nonneg _)
        _ = (m₁ / (1 - m₁)) * (p₂ c * (1 - m₁) * h c ^ 2) := by field_simp [h1m₁.ne']
        _ ≤ (m₁ / (1 - m₁)) * (p₂ c * (1 - p₁ c) * h c ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hm₁_nn h1m₁.le)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₁_c (hp₂_nn c)) (sq_nonneg _)
    calc μh ≤ ∑ c, (m₁ / (1 - m₁)) * (p₂ c * (1 - p₁ c) * h c ^ 2) := sum_le_sum fun c _ => ht c
      _ = (m₁ / (1 - m₁)) * (1 - S) * Vh := by
          dsimp only [Vh]; rw [← mul_sum, mul_assoc]; congr 1
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          field_simp [h1S_pos.ne']
  have hVf_nn : 0 ≤ Vf := sum_nonneg fun c _ => by
    have hp₂_le1 : p₂ c ≤ 1 := by rw [← hp₂_sum]; exact single_le_sum (fun x _ => hp₂_nn x) (mem_univ c)
    exact mul_nonneg (div_nonneg (mul_nonneg (hp₁_nn c) (sub_nonneg.mpr hp₂_le1)) h1S_pos.le) (sq_nonneg _)
  have hVh_nn : 0 ≤ Vh := sum_nonneg fun c _ => by
    have hp₁_le1 : p₁ c ≤ 1 := by rw [← hp₁_sum]; exact single_le_sum (fun x _ => hp₁_nn x) (mem_univ c)
    exact mul_nonneg (div_nonneg (mul_nonneg (hp₂_nn c) (sub_nonneg.mpr hp₁_le1)) h1S_pos.le) (sq_nonneg _)
  have hVh_bd : Vh ≤ ((1 + S) / Real.sqrt ((1 - m₁) * (1 - m₂))) * Real.sqrt (m₁ * m₂) *
      Real.sqrt Vf * Real.sqrt Vh := by
    have h1' : Vh ≤ (1 - S)⁻¹ * (1 + S) * Real.sqrt μf * Real.sqrt μh := by
      have hV1 : Vh = (1 - S)⁻¹ * ((∑ c, p₁ c * p₂ c * f c) * (∑ c', p₁ c' * p₂ c' * h c') -
          ∑ c, p₁ c * p₂ c * f c * h c) := h1
      have hle_abs : (∑ c, p₁ c * p₂ c * f c) * (∑ c', p₁ c' * p₂ c' * h c') -
          ∑ c, p₁ c * p₂ c * f c * h c ≤ (1 + S) * Real.sqrt μf * Real.sqrt μh := by
        have ha1 := le_abs_self ((∑ c, p₁ c * p₂ c * f c) * (∑ c', p₁ c' * p₂ c' * h c'))
        have ha2 := neg_le_abs (∑ c, p₁ c * p₂ c * f c * h c)
        linarith [hcs1, hcs2]
      calc Vh = (1 - S)⁻¹ * _ := hV1
        _ ≤ (1 - S)⁻¹ * ((1 + S) * Real.sqrt μf * Real.sqrt μh) :=
            mul_le_mul_of_nonneg_left hle_abs (inv_pos.mpr h1S_pos).le
        _ = (1 - S)⁻¹ * (1 + S) * Real.sqrt μf * Real.sqrt μh := by ring
    have hsqf : Real.sqrt μf ≤ Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (1 - S) * Real.sqrt Vf := by
      have := Real.sqrt_le_sqrt hμf_le
      rw [Real.sqrt_mul (mul_nonneg (div_nonneg hm₂_nn (by linarith)) h1S_pos.le),
          Real.sqrt_mul (div_nonneg hm₂_nn (by linarith))] at this
      exact this
    have hsqh : Real.sqrt μh ≤ Real.sqrt (m₁ / (1 - m₁)) * Real.sqrt (1 - S) * Real.sqrt Vh := by
      have := Real.sqrt_le_sqrt hμh_le
      rw [Real.sqrt_mul (mul_nonneg (div_nonneg hm₁_nn (by linarith)) h1S_pos.le),
          Real.sqrt_mul (div_nonneg hm₁_nn (by linarith))] at this
      exact this
    have hprod_sq : Real.sqrt μf * Real.sqrt μh ≤
        (1 - S) * (Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (m₁ / (1 - m₁))) *
          Real.sqrt Vf * Real.sqrt Vh := by
      calc Real.sqrt μf * Real.sqrt μh
          ≤ (Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (1 - S) * Real.sqrt Vf) *
            (Real.sqrt (m₁ / (1 - m₁)) * Real.sqrt (1 - S) * Real.sqrt Vh) :=
              mul_le_mul hsqf hsqh (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt (1 - S) * Real.sqrt (1 - S)) *
              (Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (m₁ / (1 - m₁))) * Real.sqrt Vf * Real.sqrt Vh := by ring
        _ = (1 - S) * (Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (m₁ / (1 - m₁))) *
              Real.sqrt Vf * Real.sqrt Vh := by rw [Real.mul_self_sqrt h1S_pos.le]
    have hdiv_sq : Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (m₁ / (1 - m₁)) =
        Real.sqrt (m₁ * m₂) / Real.sqrt ((1 - m₁) * (1 - m₂)) := by
      rw [Real.sqrt_div hm₂_nn, Real.sqrt_div hm₁_nn, Real.sqrt_mul hm₁_nn, Real.sqrt_mul (by linarith)]
      ring
    calc Vh ≤ (1 - S)⁻¹ * (1 + S) * (Real.sqrt μf * Real.sqrt μh) := by linarith
      _ ≤ (1 - S)⁻¹ * (1 + S) *
            ((1 - S) * (Real.sqrt (m₂ / (1 - m₂)) * Real.sqrt (m₁ / (1 - m₁))) *
              Real.sqrt Vf * Real.sqrt Vh) :=
          mul_le_mul_of_nonneg_left hprod_sq (by positivity)
      _ = ((1 + S) / Real.sqrt ((1 - m₁) * (1 - m₂))) * Real.sqrt (m₁ * m₂) *
            Real.sqrt Vf * Real.sqrt Vh := by
          rw [hdiv_sq]; field_simp [h1S_pos.ne']
  have hK_le3 : (1 + S) / Real.sqrt ((1 - m₁) * (1 - m₂)) ≤ 3 := by
    have hnum : 1 + S ≤ 3 / 2 := by linarith
    have hden : 1 / 2 ≤ Real.sqrt ((1 - m₁) * (1 - m₂)) := by
      have h14 : (1 / 4 : ℝ) ≤ (1 - m₁) * (1 - m₂) := by nlinarith
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
        _ ≤ Real.sqrt ((1 - m₁) * (1 - m₂)) := Real.sqrt_le_sqrt h14
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hVh_bd2 : Vh ≤ 3 * Real.sqrt (m₁ * m₂) * Real.sqrt Vf * Real.sqrt Vh := by
    calc Vh ≤ ((1 + S) / Real.sqrt ((1 - m₁) * (1 - m₂))) * Real.sqrt (m₁ * m₂) *
            Real.sqrt Vf * Real.sqrt Vh := hVh_bd
      _ ≤ 3 * Real.sqrt (m₁ * m₂) * Real.sqrt Vf * Real.sqrt Vh := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le3 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  by_cases hVh0 : Vh = 0
  · rw [show (∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' ^ 2) = Vh from rfl, hVh0]
    exact mul_nonneg (by positivity) hVf_nn
  · have hVh_pos : 0 < Vh := lt_of_le_of_ne hVh_nn (Ne.symm hVh0)
    have hsq_pos : 0 < Real.sqrt Vh := Real.sqrt_pos.mpr hVh_pos
    have hcancel : Real.sqrt Vh ≤ 3 * Real.sqrt (m₁ * m₂) * Real.sqrt Vf := by
      have h1' : Real.sqrt Vh * Real.sqrt Vh ≤ (3 * Real.sqrt (m₁ * m₂) * Real.sqrt Vf) * Real.sqrt Vh := by
        rw [Real.mul_self_sqrt hVh_nn]; exact hVh_bd2
      exact le_of_mul_le_mul_right h1' hsq_pos
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hcancel
    rw [Real.mul_self_sqrt hVh_nn] at hsq
    calc Vh ≤ (3 * Real.sqrt (m₁ * m₂) * Real.sqrt Vf) * (3 * Real.sqrt (m₁ * m₂) * Real.sqrt Vf) := hsq
      _ = 9 * (Real.sqrt (m₁ * m₂) * Real.sqrt (m₁ * m₂)) * (Real.sqrt Vf * Real.sqrt Vf) := by ring
      _ = 9 * m₁ * m₂ * Vf := by
          rw [Real.mul_self_sqrt (mul_nonneg hm₁_nn hm₂_nn), Real.mul_self_sqrt hVf_nn]; ring

private lemma edgeCond_adjoint {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (hp₁_nn : ∀ c, 0 ≤ p₁ c) (hp₂_nn : ∀ c, 0 ≤ p₂ c)
    (hp₁_sum : ∑ c, p₁ c = 1) (hp₂_sum : ∑ c, p₂ c = 1)
    (hS : ∑ c, p₁ c * p₂ c < 1) (f h : Fin q → ℝ) :
    ∑ c', (p₂ c' * (1 - p₁ c') / (1 - ∑ a, p₁ a * p₂ a)) * edgeCond p₁ f c' * h c' =
      ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c * edgeCond p₂ h c := by
  set S := ∑ a, p₁ a * p₂ a
  have h1S : (1 - S) ≠ 0 := (sub_pos.mpr hS).ne'
  have hp_c0 : ∀ (p : Fin q → ℝ), (∀ c, 0 ≤ p c) → ∑ c, p c = 1 →
      ∀ c', 1 - p c' = 0 → ∀ c, c ≠ c' → p c = 0 := fun p hp_nn hp_sum c' hc' c hne => by
    have h1 : p c' = 1 := by linarith
    have hadd := Finset.add_sum_erase univ p (mem_univ c')
    have hzero : ∑ x ∈ univ.erase c', p x = 0 := by linarith
    exact le_antisymm (by rw [← hzero]; exact single_le_sum (fun x _ => hp_nn x) (mem_erase.mpr ⟨hne, mem_univ c⟩)) (hp_nn c)
  have hL : ∑ c', (p₂ c' * (1 - p₁ c') / (1 - S)) * edgeCond p₁ f c' * h c' =
      (1 - S)⁻¹ * ∑ c', ∑ c, if c ≠ c' then p₁ c * p₂ c' * f c * h c' else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun c' _ => ?_
    dsimp only [edgeCond]
    by_cases h1 : 1 - p₁ c' = 0
    · rw [if_pos h1, mul_zero, zero_mul]
      have hz : (∑ c, if c ≠ c' then p₁ c * p₂ c' * f c * h c' else 0) = 0 :=
        sum_eq_zero fun c _ => by
          split_ifs with hne
          · rw [hp_c0 p₁ hp₁_nn hp₁_sum c' h1 c hne, zero_mul, zero_mul, zero_mul]
          · rfl
      rw [hz, mul_zero]
    · rw [if_neg h1]
      have hpull : (1 - S)⁻¹ * ∑ c, (if c ≠ c' then p₁ c * p₂ c' * f c * h c' else 0) =
          (p₂ c' * h c' / (1 - S)) * ∑ c, (if c ≠ c' then p₁ c * f c else 0) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
      rw [hpull]
      field_simp [h1S, h1]
  have hR : ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c * edgeCond p₂ h c =
      (1 - S)⁻¹ * ∑ c, ∑ c', if c ≠ c' then p₁ c * p₂ c' * f c * h c' else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    dsimp only [edgeCond]
    by_cases h2 : 1 - p₂ c = 0
    · rw [if_pos h2, mul_zero]
      have hz : (∑ c', if c ≠ c' then p₁ c * p₂ c' * f c * h c' else 0) = 0 :=
        sum_eq_zero fun c' _ => by
          split_ifs with hne
          · rw [hp_c0 p₂ hp₂_nn hp₂_sum c h2 c' hne.symm, mul_zero, zero_mul, zero_mul]
          · rfl
      rw [hz, mul_zero]
    · rw [if_neg h2]
      have hpull : (1 - S)⁻¹ * ∑ c', (if c ≠ c' then p₁ c * p₂ c' * f c * h c' else 0) =
          (p₁ c * f c / (1 - S)) * ∑ c', (if c' ≠ c then p₂ c' * h c' else 0) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun c' _ => ?_
        by_cases hne : c ≠ c'
        · rw [if_pos hne, if_pos hne.symm]; ring
        · rw [if_neg hne, if_neg (fun h' => hne h'.symm), mul_zero, mul_zero]
      rw [hpull]
      field_simp [h1S, h2]
  rw [hL, hR, sum_comm]

private lemma edgeCond_l2_le_other_side {q : ℕ} (p₁ p₂ : Fin q → ℝ)
    (hp₁_nn : ∀ c, 0 ≤ p₁ c) (hp₂_nn : ∀ c, 0 ≤ p₂ c)
    (hp₁_sum : ∑ c, p₁ c = 1) (hp₂_sum : ∑ c, p₂ c = 1)
    (hS : ∑ c, p₁ c * p₂ c < 1)
    {m₂ : ℝ} (hm₂ : ∀ c', p₂ c' ≤ m₂) (hm₂_half : m₂ ≤ 1 / 2)
    (f : Fin q → ℝ)
    (hf0 : ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c = 0) :
    ∑ c', (p₂ c' * (1 - p₁ c') / (1 - ∑ a, p₁ a * p₂ a)) * edgeCond p₁ f c' ^ 2 ≤
      5 * m₂ * ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c ^ 2 := by
  set S := ∑ a, p₁ a * p₂ a
  have h1S_pos : 0 < 1 - S := sub_pos.mpr hS
  let ν₁ : Fin q → ℝ := fun c => p₁ c * (1 - p₂ c) / (1 - S)
  let ν₂ : Fin q → ℝ := fun c' => p₂ c' * (1 - p₁ c') / (1 - S)
  have hν₁_nn : ∀ c, 0 ≤ ν₁ c := fun c => by
    have hp₂_le1 : p₂ c ≤ 1 := by rw [← hp₂_sum]; exact single_le_sum (fun x _ => hp₂_nn x) (mem_univ c)
    exact div_nonneg (mul_nonneg (hp₁_nn c) (sub_nonneg.mpr hp₂_le1)) h1S_pos.le
  have hν₂_nn : ∀ c', 0 ≤ ν₂ c' := fun c' => by
    have hp₁_le1 : p₁ c' ≤ 1 := by rw [← hp₁_sum]; exact single_le_sum (fun x _ => hp₁_nn x) (mem_univ c')
    exact div_nonneg (mul_nonneg (hp₂_nn c') (sub_nonneg.mpr hp₁_le1)) h1S_pos.le
  let Vf := ∑ c, ν₁ c * f c ^ 2
  let Vh := ∑ c', ν₂ c' * edgeCond p₁ f c' ^ 2
  have hVf_nn : 0 ≤ Vf := sum_nonneg fun c _ => mul_nonneg (hν₁_nn c) (sq_nonneg _)
  have hVh_nn : 0 ≤ Vh := sum_nonneg fun c' _ => mul_nonneg (hν₂_nn c') (sq_nonneg _)
  have hm₂_nn : 0 ≤ m₂ := by
    by_cases hq : 0 < q
    · exact le_trans (hp₂_nn ⟨0, hq⟩) (hm₂ ⟨0, hq⟩)
    · have hq0 : q = 0 := by omega
      subst hq0; exact False.elim (by simp at hp₂_sum)
  by_cases hVh0 : Vh = 0
  · change Vh ≤ 5 * m₂ * Vf
    rw [hVh0]; exact mul_nonneg (mul_nonneg (by norm_num) hm₂_nn) hVf_nn
  · have hVh_pos : 0 < Vh := lt_of_le_of_ne hVh_nn (Ne.symm hVh0)
    have hh0 : ∑ c', ν₂ c' * edgeCond p₁ f c' = 0 := edgeCond_mean_zero p₁ p₂ hp₁_nn hp₁_sum hp₂_sum hS f hf0
    have hS_comm : ∑ a, p₂ a * p₁ a = S := sum_congr rfl fun a _ => mul_comm _ _
    have hS' : ∑ a, p₂ a * p₁ a < 1 := by rw [hS_comm]; exact hS
    have hrev := edgeCond_l2_le_one_side p₂ p₁ hp₂_nn hp₁_nn hp₂_sum hp₁_sum hS' hm₂ hm₂_half
      (edgeCond p₁ f) (by simp_rw [hS_comm]; exact hh0)
    simp_rw [hS_comm] at hrev
    have hadj : Vh = ∑ c, ν₁ c * f c * edgeCond p₂ (edgeCond p₁ f) c := by
      have h1 : Vh = ∑ c', ν₂ c' * edgeCond p₁ f c' * edgeCond p₁ f c' := by
        dsimp only [Vh]; refine sum_congr rfl fun c' _ => by ring
      rw [h1]
      exact edgeCond_adjoint p₁ p₂ hp₁_nn hp₂_nn hp₁_sum hp₂_sum hS f (edgeCond p₁ f)
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun c => Real.sqrt (ν₁ c) * f c)
      (fun c => Real.sqrt (ν₁ c) * edgeCond p₂ (edgeCond p₁ f) c)
    have hL : (∑ c, (Real.sqrt (ν₁ c) * f c) * (Real.sqrt (ν₁ c) * edgeCond p₂ (edgeCond p₁ f) c)) = Vh := by
      rw [hadj]
      refine sum_congr rfl fun c _ => ?_
      calc (Real.sqrt (ν₁ c) * f c) * (Real.sqrt (ν₁ c) * edgeCond p₂ (edgeCond p₁ f) c)
          = (Real.sqrt (ν₁ c) * Real.sqrt (ν₁ c)) * f c * edgeCond p₂ (edgeCond p₁ f) c := by ring
        _ = ν₁ c * f c * edgeCond p₂ (edgeCond p₁ f) c := by rw [Real.mul_self_sqrt (hν₁_nn c)]
    have hR1 : (∑ c, (Real.sqrt (ν₁ c) * f c) ^ 2) = Vf := by
      refine sum_congr rfl fun c _ => ?_; rw [mul_pow, Real.sq_sqrt (hν₁_nn c)]
    have hR2 : (∑ c, (Real.sqrt (ν₁ c) * edgeCond p₂ (edgeCond p₁ f) c) ^ 2) =
        ∑ c, ν₁ c * edgeCond p₂ (edgeCond p₁ f) c ^ 2 := by
      refine sum_congr rfl fun c _ => ?_; rw [mul_pow, Real.sq_sqrt (hν₁_nn c)]
    rw [hL, hR1, hR2] at hcs
    have hle : Vh ^ 2 ≤ Vf * (5 * m₂ * Vh) := le_trans hcs (mul_le_mul_of_nonneg_left hrev hVf_nn)
    change Vh ≤ 5 * m₂ * Vf
    nlinarith

-- Step 7: Expectation on the tree, Markov property, and path contraction
private noncomputable def nuExp {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (L : V → Finset (Fin q)) (F : (V → Fin q) → ℝ) : ℝ :=
  (∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, F τ.1) / (zTot T L univ : ℝ)

private lemma nuExp_edge_split {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn T L univ τ) {u v : V} (hadj : T.Adj u v) :
    let U₂ := subTree T hT v u
    let p₁ := tildePi T hT L u v
    let p₂ := tildePi T hT L v u
    let S := ∑ a, p₁ a * p₂ a
    S < 1 ∧
    (∀ f : Fin q → ℝ,
      nuExp T L (fun τ => f (τ u)) = ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c) ∧
    (∀ (z : V), z ∈ U₂ → ∀ (f h : Fin q → ℝ),
      nuExp T L (fun τ => f (τ u) * h (τ z)) =
        nuExp T L (fun τ => edgeCond p₁ f (τ v) * h (τ z))) := by
  intro U₂ p₁ p₂ S
  let U₁ := subTree T hT u v
  have hpart := subTree_partition T hT hadj
  let e : {τ : V → Fin q // IsProperOn T L univ τ} ≃
      {p : {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁} ×
           {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂} // p.1.1 u ≠ p.2.1 v} :=
    { toFun := fun x =>
        let τ := x.1
        let hτ := x.2
        let τ₁ : V → Fin q := fun w => if w ∈ U₁ then τ w else 0
        let τ₂ : V → Fin q := fun w => if w ∈ U₂ then τ w else 0
        ⟨⟨⟨τ₁, fun z hz => by simp only [τ₁, hz, ↓reduceIte]; exact hτ.1 z (mem_univ _),
             fun z₁ hz₁ z₂ hz₂ hadj' => by simp only [τ₁, hz₁, hz₂, ↓reduceIte]; exact hτ.2.1 z₁ (mem_univ _) z₂ (mem_univ _) hadj',
             fun z hz => by simp [τ₁, hz]⟩,
          ⟨τ₂, fun z hz => by simp only [τ₂, hz, ↓reduceIte]; exact hτ.1 z (mem_univ _),
             fun z₁ hz₁ z₂ hz₂ hadj' => by simp only [τ₂, hz₁, hz₂, ↓reduceIte]; exact hτ.2.1 z₁ (mem_univ _) z₂ (mem_univ _) hadj',
             fun z hz => by simp [τ₂, hz]⟩⟩,
         by
           have hu1 : u ∈ U₁ := mem_subTree_self T hT hadj.ne
           have hv2 : v ∈ U₂ := mem_subTree_self T hT hadj.ne'
           simp only [τ₁, τ₂, hu1, hv2, ↓reduceIte]
           exact hτ.2.1 u (mem_univ _) v (mem_univ _) hadj⟩
      invFun := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ =>
        let τ : V → Fin q := fun w => if w ∈ U₁ then τ₁ w else τ₂ w
        ⟨τ,
          ⟨fun x _ => by
            by_cases hx1 : x ∈ U₁
            · simp only [τ, hx1, ↓reduceIte]; exact hτ₁.1 x hx1
            · have hx2 : x ∈ U₂ := by
                have := hpart.2
                have hxU : x ∈ U₁ ∪ U₂ := by rw [this]; exact mem_univ _
                exact (mem_union.mp hxU).resolve_left hx1
              simp only [τ, hx1, ↓reduceIte]; exact hτ₂.1 x hx2,
           fun x _ y _ hadj' => by
             by_cases hx1 : x ∈ U₁ <;> by_cases hy1 : y ∈ U₁
             · simp only [τ, hx1, hy1, ↓reduceIte]; exact hτ₁.2.1 x hx1 y hy1 hadj'
             · have hy2 : y ∈ U₂ := by
                 have hyU : y ∈ U₁ ∪ U₂ := by rw [hpart.2]; exact mem_univ _
                 exact (mem_union.mp hyU).resolve_left hy1
               have hcut := subTree_adj_only_root T hT hadj hx1 hy2 hadj'
               simp only [τ, hx1, hy1, ↓reduceIte]
               rw [hcut.1, hcut.2]; exact hne
             · have hx2 : x ∈ U₂ := by
                 have hxU : x ∈ U₁ ∪ U₂ := by rw [hpart.2]; exact mem_univ _
                 exact (mem_union.mp hxU).resolve_left hx1
               have hcut := subTree_adj_only_root T hT hadj hy1 hx2 hadj'.symm
               simp only [τ, hx1, hy1, ↓reduceIte]
               rw [hcut.1, hcut.2]; exact hne.symm
             · have hx2 : x ∈ U₂ := by
                 have hxU : x ∈ U₁ ∪ U₂ := by rw [hpart.2]; exact mem_univ _
                 exact (mem_union.mp hxU).resolve_left hx1
               have hy2 : y ∈ U₂ := by
                 have hyU : y ∈ U₁ ∪ U₂ := by rw [hpart.2]; exact mem_univ _
                 exact (mem_union.mp hyU).resolve_left hy1
               simp only [τ, hx1, hy1, ↓reduceIte]; exact hτ₂.2.1 x hx2 y hy2 hadj',
           fun x hx => False.elim (hx (mem_univ _))⟩⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        refine Subtype.ext (funext fun w => ?_)
        by_cases hw1 : w ∈ U₁
        · simp [hw1]
        · have hw2 : w ∈ U₂ := by
            have hwU : w ∈ U₁ ∪ U₂ := by rw [hpart.2]; exact mem_univ _
            exact (mem_union.mp hwU).resolve_left hw1
          simp [hw1, hw2]
      right_inv := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ => by
        refine Subtype.ext (Prod.ext (Subtype.ext (funext fun w => ?_)) (Subtype.ext (funext fun w => ?_)))
        · by_cases hw1 : w ∈ U₁
          · simp [hw1]
          · simp [hw1, hτ₁.2.2 w hw1]
        · by_cases hw2 : w ∈ U₂
          · have hw1 : w ∉ U₁ := Finset.disjoint_right.mp hpart.1 hw2
            simp [hw1, hw2]
          · simp [hw2, hτ₂.2.2 w hw2] }
  have hz1_pos : (0 : ℝ) < zTot T L U₁ := by exact_mod_cast zTot_pos_of_univ T L hfeas U₁
  have hz2_pos : (0 : ℝ) < zTot T L U₂ := by exact_mod_cast zTot_pos_of_univ T L hfeas U₂
  have hztot_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas univ
  -- Sum of F(τ u) * H(τ) over τ using e (for H depending only on U₂)
  have hsum_gen : ∀ (F : Fin q → ℝ) (H : (V → Fin q) → ℝ),
      (∀ τ : V → Fin q, H (fun w => if w ∈ U₂ then τ w else 0) = H τ) →
      (∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, F (τ.1 u) * H τ.1) =
        ∑ c' : Fin q,
          (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) * F c else 0) *
          (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'}, H τ₂.1) := by
    intro F H hH_dep
    have he_sum : (∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, F (τ.1 u) * H τ.1) =
        ∑ p : {p : {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁} ×
                     {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂} // p.1.1 u ≠ p.2.1 v},
          F (p.1.1.1 u) * H p.1.2.1 := by
      rw [← Fintype.sum_equiv e]
      intro x
      have hu1 : u ∈ U₁ := mem_subTree_self T hT hadj.ne
      change F (x.1 u) * H x.1 = F (if u ∈ U₁ then x.1 u else 0) * H (fun w => if w ∈ U₂ then x.1 w else 0)
      rw [if_pos hu1, hH_dep x.1]
    rw [he_sum]
    let e2 : {p : {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁} ×
                  {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂} // p.1.1 u ≠ p.2.1 v} ≃
        Σ c' : Fin q, Σ c : {c : Fin q // c ≠ c'},
          {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁ ∧ τ₁ u = c.1} ×
          {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} :=
      { toFun := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ =>
          ⟨τ₂ v, ⟨τ₁ u, hne⟩, ⟨⟨τ₁, hτ₁, rfl⟩, ⟨τ₂, hτ₂, rfl⟩⟩⟩
        invFun := fun ⟨c', ⟨c, hne⟩, ⟨⟨τ₁, hτ₁, h1⟩, ⟨τ₂, hτ₂, h2⟩⟩⟩ =>
          ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, by change τ₁ u ≠ τ₂ v; rw [h1, h2]; exact hne⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨c', ⟨c, hne⟩, ⟨⟨τ₁, hτ₁, h1⟩, ⟨τ₂, hτ₂, h2⟩⟩⟩ => by
          dsimp at h1 h2 ⊢; cases h1; cases h2; rfl }
    rw [Fintype.sum_equiv e2 (fun p => F (p.1.1.1 u) * H p.1.2.1)
        (fun q_elem => F (q_elem.2.2.1.1 u) * H q_elem.2.2.2.1) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun c' _ => ?_
    rw [Fintype.sum_sigma]
    have hsplit : (∑ c : {c : Fin q // c ≠ c'},
        ∑ x : {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁ ∧ τ₁ u = c.1} ×
              {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'},
          F (x.1.1 u) * H x.2.1) =
        (∑ c : {c : Fin q // c ≠ c'}, (zCard T L U₁ u c.1 : ℝ) * F c.1) *
        (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'}, H τ₂.1) := by
      rw [sum_mul]
      refine sum_congr rfl fun ⟨c, hc⟩ _ => ?_
      rw [Fintype.sum_prod_type]
      have h1 : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁ ∧ τ₁ u = c},
          ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'}, F (τ₁.1 u) * H τ₂.1) =
          ∑ τ₁ : {τ₁ : V → Fin q // IsProperOn T L U₁ τ₁ ∧ τ₁ u = c},
            F c * ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'}, H τ₂.1 := by
        refine sum_congr rfl fun τ₁ _ => ?_
        rw [τ₁.2.2, ← mul_sum]
      rw [h1, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
      ring
    rw [hsplit]
    congr 1
    have hs1 : (∑ c : {c : Fin q // c ≠ c'}, (zCard T L U₁ u c.1 : ℝ) * F c.1) =
        ∑ c ∈ univ.erase c', (zCard T L U₁ u c : ℝ) * F c := by
      rw [← Finset.sum_subtype (univ.erase c') (fun x => by simp) (fun c => (zCard T L U₁ u c : ℝ) * F c)]
    rw [hs1, ← sum_filter]
    refine sum_congr (by ext c; simp [mem_erase]) fun _ _ => rfl
  have hz1_ne : (zTot T L (subTree T hT u v) : ℝ) ≠ 0 := hz1_pos.ne'
  have hz2_ne : (zTot T L (subTree T hT v u) : ℝ) ≠ 0 := hz2_pos.ne'
  -- Compute zTot T L univ = zTot U₁ * zTot U₂ * (1 - S)
  have hztot_eq : (zTot T L univ : ℝ) = (zTot T L U₁ : ℝ) * (zTot T L U₂ : ℝ) * (1 - S) := by
    have h1 := hsum_gen (fun _ => 1) (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h1
    have hL : (Fintype.card {τ : V → Fin q // IsProperOn T L univ τ} : ℝ) = (zTot T L univ : ℝ) := by
      rw [zTot, Nat.card_eq_fintype_card]
    have hR : ∑ c' : Fin q,
        (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) else 0) *
        (Fintype.card {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} : ℝ) =
        (zTot T L U₁ : ℝ) * (zTot T L U₂ : ℝ) * (1 - S) := by
      have ht : ∀ c' : Fin q,
          (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) else 0) *
          (Fintype.card {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} : ℝ) =
          (zTot T L U₁ : ℝ) * (zTot T L U₂ : ℝ) * ((1 - p₁ c') * p₂ c') := fun c' => by
        have hsum_ne : (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) else 0) =
            (zTot T L U₁ : ℝ) * (1 - p₁ c') := by
          rw [← sum_filter]
          have hf : univ.filter (fun c => c ≠ c') = univ.erase c' := by ext c; simp
          rw [hf]
          have hadd := Finset.add_sum_erase univ (fun c => (zCard T L U₁ u c : ℝ)) (mem_univ c')
          have htot : ∑ c : Fin q, (zCard T L U₁ u c : ℝ) = (zTot T L U₁ : ℝ) := by
            exact_mod_cast (zTot_eq_sum_zCard T L U₁ u).symm
          have hsub : ∑ c ∈ univ.erase c', (zCard T L U₁ u c : ℝ) =
              (zTot T L U₁ : ℝ) - (zCard T L U₁ u c' : ℝ) := by linarith
          rw [hsub]
          dsimp only [p₁, tildePi, U₁]
          field_simp [hz1_ne]
        have hcard2 : (Fintype.card {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} : ℝ) =
            (zTot T L U₂ : ℝ) * p₂ c' := by
          rw [← Nat.card_eq_fintype_card]; change (zCard T L U₂ v c' : ℝ) = _
          dsimp only [p₂, tildePi, U₂]; field_simp [hz2_ne]
        rw [hsum_ne, hcard2]; ring
      simp_rw [ht, ← mul_sum]
      congr 1
      have hs : ∑ c' : Fin q, (1 - p₁ c') * p₂ c' = 1 - S := by
        have hsub : ∀ c', (1 - p₁ c') * p₂ c' = p₂ c' - p₁ c' * p₂ c' := fun c' => by ring
        simp_rw [hsub, sum_sub_distrib]
        rw [tildePi_sum_one T hT L hfeas v u]
      rw [hs]
    linarith
  have hS_lt : S < 1 := by
    have hmul_pos : 0 < (zTot T L U₁ : ℝ) * (zTot T L U₂ : ℝ) * (1 - S) := by linarith
    have h1S : 0 < 1 - S := pos_of_mul_pos_right hmul_pos (mul_pos hz1_pos hz2_pos).le
    linarith
  refine ⟨hS_lt, ?_, ?_⟩
  · intro f
    have h1 := hsum_gen f (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h1
    dsimp only [nuExp]
    erw [h1]
    rw [hztot_eq]
    have hswap : (∑ c' : Fin q,
        (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) * f c else 0) *
        (Fintype.card {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} : ℝ)) =
        (zTot T L U₁ : ℝ) * (zTot T L U₂ : ℝ) * ∑ c : Fin q, p₁ c * (1 - p₂ c) * f c := by
      have hpull : ∀ c' : Fin q,
          (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) * f c else 0) *
          (Fintype.card {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} : ℝ) =
          (zTot T L U₁ : ℝ) * (zTot T L U₂ : ℝ) * ∑ c : Fin q, if c ≠ c' then p₁ c * p₂ c' * f c else 0 := by
        intro c'
        have hcard2 : (Fintype.card {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'} : ℝ) =
            (zTot T L U₂ : ℝ) * p₂ c' := by
          rw [← Nat.card_eq_fintype_card]; change (zCard T L U₂ v c' : ℝ) = _
          dsimp only [p₂, tildePi, U₂]; field_simp [hz2_ne]
        rw [hcard2, mul_sum, sum_mul]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : c ≠ c'
        · rw [if_pos hc, if_pos hc]
          dsimp only [p₁, tildePi, U₁]; field_simp [hz1_ne]
        · simp [hc]
      simp_rw [hpull, ← mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      have h1' : (∑ c' : Fin q, if c ≠ c' then p₁ c * p₂ c' * f c else 0) =
          (p₁ c * f c) * ∑ c' ∈ univ.erase c, p₂ c' := by
        have h2 : ∀ c', (if c ≠ c' then p₁ c * p₂ c' * f c else 0) =
            if c' ≠ c then (p₁ c * f c) * p₂ c' else 0 := fun c' => by
          by_cases h : c ≠ c'
          · rw [if_pos h, if_pos h.symm]; ring
          · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        simp_rw [h2, ← sum_filter, ← mul_sum]
        refine congrArg _ (sum_congr (by ext c'; simp [mem_erase]) fun _ _ => rfl)
      rw [h1']
      have hadd := Finset.add_sum_erase univ p₂ (mem_univ c)
      rw [tildePi_sum_one T hT L hfeas v u] at hadd
      have hsub : ∑ c' ∈ univ.erase c, p₂ c' = 1 - p₂ c := by linarith
      rw [hsub]; ring
    rw [hswap]
    have h1S : 1 - S ≠ 0 := (sub_pos.mpr hS_lt).ne'
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero hz1_pos.ne' hz2_pos.ne') h1S)]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    field_simp [h1S]
  · intro z hz f h
    have hv2 : v ∈ U₂ := mem_subTree_self T hT hadj.ne'
    have hL_eq := hsum_gen f (fun τ => h (τ z)) (fun τ => by simp [hz])
    have hR_eq := hsum_gen (fun _ => 1) (fun τ => edgeCond p₁ f (τ v) * h (τ z)) (fun τ => by simp [hv2, hz])
    simp only [one_mul] at hR_eq
    dsimp only [nuExp]
    erw [hL_eq, hR_eq]
    congr 1
    refine sum_congr rfl fun c' _ => ?_
    have hid : (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) * f c else 0) =
        (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) else 0) * edgeCond p₁ f c' := by
      have hsum_ne : (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) else 0) =
          (zTot T L U₁ : ℝ) * (1 - p₁ c') := by
        rw [← sum_filter]
        have hf : univ.filter (fun c => c ≠ c') = univ.erase c' := by ext c; simp
        rw [hf]
        have hadd := Finset.add_sum_erase univ (fun c => (zCard T L U₁ u c : ℝ)) (mem_univ c')
        have htot : ∑ c : Fin q, (zCard T L U₁ u c : ℝ) = (zTot T L U₁ : ℝ) := by
          exact_mod_cast (zTot_eq_sum_zCard T L U₁ u).symm
        have hsub : ∑ c ∈ univ.erase c', (zCard T L U₁ u c : ℝ) =
            (zTot T L U₁ : ℝ) - (zCard T L U₁ u c' : ℝ) := by linarith
        rw [hsub]; dsimp only [p₁, tildePi, U₁]; field_simp [hz1_ne]
      have hnum_ne : (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) * f c else 0) =
          (zTot T L U₁ : ℝ) * ∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        split_ifs
        · dsimp only [p₁, tildePi, U₁]; field_simp [hz1_ne]
        · rw [mul_zero]
      rw [hsum_ne, hnum_ne]
      dsimp only [edgeCond]
      by_cases h1 : 1 - p₁ c' = 0
      · rw [if_pos h1, mul_zero]
        have hp₁_c0 : ∀ c, c ≠ c' → p₁ c = 0 := fun c hne => by
          have hc1 : p₁ c' = 1 := by linarith
          have hadd := Finset.add_sum_erase univ p₁ (mem_univ c')
          rw [tildePi_sum_one T hT L hfeas u v] at hadd
          have hzero : ∑ x ∈ univ.erase c', p₁ x = 0 := by linarith
          exact le_antisymm (by
            rw [← hzero]
            exact Finset.single_le_sum (fun x _ => tildePi_nonneg T hT L u v x)
              (mem_erase.mpr ⟨hne, mem_univ c⟩)) (tildePi_nonneg T hT L u v c)
        have hz0 : (∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0) = 0 :=
          sum_eq_zero fun c _ => by split_ifs with hne; rw [hp₁_c0 c hne, zero_mul]; rfl
        rw [hz0]; ring
      · rw [if_neg h1]; field_simp [h1]
    have hid2 : (∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) * 1 else 0) =
        ∑ c : Fin q, if c ≠ c' then (zCard T L U₁ u c : ℝ) else 0 := by
      refine sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hid, hid2]
    have hpull_e : (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'},
        edgeCond p₁ f (τ₂.1 v) * h (τ₂.1 z)) =
        edgeCond p₁ f c' * ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn T L U₂ τ₂ ∧ τ₂ v = c'}, h (τ₂.1 z) := by
      rw [mul_sum]
      refine sum_congr rfl fun τ₂ _ => ?_
      rw [τ₂.2.2]
    rw [hpull_e]; ring

-- Step 8a: Path Markov contraction
private noncomputable def edgeTheta {V : Type*} (M : V → ℝ) (u v : V) : ℝ :=
  if M u ≤ 1 / 2 then
    (if M v ≤ 1 / 2 then 3 * Real.sqrt (M u * M v) else Real.sqrt (5 * M u))
  else
    (if M v ≤ 1 / 2 then Real.sqrt (5 * M v) else 1)

private lemma edgeTheta_nonneg {V : Type*} (M : V → ℝ) (u v : V) : 0 ≤ edgeTheta M u v := by
  dsimp only [edgeTheta]
  split_ifs <;> positivity

private lemma edgeTheta_symm {V : Type*} (M : V → ℝ) (u v : V) :
    edgeTheta M u v = edgeTheta M v u := by
  dsimp only [edgeTheta]
  by_cases hu : M u ≤ 1 / 2 <;> by_cases hv : M v ≤ 1 / 2
  · rw [if_pos hu, if_pos hv, if_pos hv, if_pos hu, mul_comm (M u) (M v)]
  · rw [if_pos hu, if_neg hv, if_neg hv, if_pos hu]
  · rw [if_neg hu, if_pos hv, if_pos hv, if_neg hu]
  · rw [if_neg hu, if_neg hv, if_neg hv, if_neg hu]

private lemma edgeTheta_sq_ge {V : Type*} (M : V → ℝ) (hM : ∀ v, 0 ≤ M v) (u v : V) :
    (edgeTheta M u v) ^ 2 =
      if M u ≤ 1 / 2 then
        (if M v ≤ 1 / 2 then 9 * M u * M v else 5 * M u)
      else
        (if M v ≤ 1 / 2 then 5 * M v else 1) := by
  dsimp only [edgeTheta]
  by_cases hu : M u ≤ 1 / 2 <;> by_cases hv : M v ≤ 1 / 2
  · rw [if_pos hu, if_pos hv, if_pos hu, if_pos hv, mul_pow, Real.sq_sqrt (mul_nonneg (hM u) (hM v))]
    ring
  · rw [if_pos hu, if_neg hv, if_pos hu, if_neg hv, Real.sq_sqrt (mul_nonneg (by norm_num) (hM u))]
  · rw [if_neg hu, if_pos hv, if_neg hu, if_pos hv, Real.sq_sqrt (mul_nonneg (by norm_num) (hM v))]
  · rw [if_neg hu, if_neg hv, if_neg hu, if_neg hv, one_pow]

private noncomputable def walkTheta {V : Type*} {T : SimpleGraph V} (M : V → ℝ) :
    ∀ {u w : V}, T.Walk u w → ℝ
  | _, _, SimpleGraph.Walk.nil => 1
  | _, _, SimpleGraph.Walk.cons (u := u) (v := v) _ p' => edgeTheta M u v * walkTheta M p'

private lemma walkTheta_nonneg {V : Type*} {T : SimpleGraph V} (M : V → ℝ)
    {u w : V} (p : T.Walk u w) : 0 ≤ walkTheta M p := by
  induction p with
  | nil => simp [walkTheta]
  | @cons u v w _ p' ih => exact mul_nonneg (edgeTheta_nonneg M u v) ih

private lemma walkTheta_append {V : Type*} {T : SimpleGraph V} (M : V → ℝ)
    {u v w : V} (p : T.Walk u v) (q : T.Walk v w) :
    walkTheta M (p.append q) = walkTheta M p * walkTheta M q := by
  induction p with
  | nil => simp [walkTheta]
  | @cons a b c hab p' ih =>
    simp only [SimpleGraph.Walk.cons_append, walkTheta]
    rw [ih q]; ring

private lemma walkTheta_reverse {V : Type*} {T : SimpleGraph V} (M : V → ℝ)
    {u w : V} (p : T.Walk u w) : walkTheta M p.reverse = walkTheta M p := by
  induction p with
  | nil => simp [walkTheta]
  | @cons u v w hadj p' ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkTheta_append, ih, walkTheta, walkTheta, mul_one,
      edgeTheta_symm M v u]
    dsimp only [walkTheta]
    ring

private lemma nuExp_nonneg {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (L : V → Finset (Fin q)) {F : (V → Fin q) → ℝ}
    (hF : ∀ τ, 0 ≤ F τ) : 0 ≤ nuExp T L F := by
  dsimp only [nuExp]
  exact div_nonneg (sum_nonneg fun τ _ => hF τ.1) (Nat.cast_nonneg _)

private lemma nuExp_path_cov {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (T : SimpleGraph V) (hT : T.IsTree) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn T L univ τ)
    (M : V → ℝ) (hM_nn : ∀ v, 0 ≤ M v)
    (hM_bd : ∀ u v, T.Adj u v → ∀ c, tildePi T hT L u v c ≤ M u)
    {u w : V} (p : T.Walk u w) (hp : p.IsPath)
    (f h : Fin q → ℝ)
    (hf0 : nuExp T L (fun τ => f (τ u)) = 0)
    (hh0 : nuExp T L (fun τ => h (τ w)) = 0) :
    |nuExp T L (fun τ => f (τ u) * h (τ w))| ≤
      walkTheta M p *
        Real.sqrt (nuExp T L (fun τ => f (τ u) ^ 2)) *
        Real.sqrt (nuExp T L (fun τ => h (τ w) ^ 2)) := by
  induction p generalizing f with
  | @nil u0 =>
    dsimp only [walkTheta]; rw [one_mul]
    dsimp only [nuExp]
    have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas univ
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun τ : {τ : V → Fin q // IsProperOn T L univ τ} => f (τ.1 u0))
      (fun τ : {τ : V → Fin q // IsProperOn T L univ τ} => h (τ.1 u0))
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun τ _ => sq_nonneg _)] at hsq
    rw [abs_div, abs_of_pos hz_pos, Real.sqrt_div (sum_nonneg fun τ _ => sq_nonneg _),
        Real.sqrt_div (sum_nonneg fun τ _ => sq_nonneg _), div_mul_div_comm,
        Real.mul_self_sqrt hz_pos.le]
    exact div_le_div_of_nonneg_right hsq hz_pos.le
  | @cons u v w hadj p' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hp'_path : p'.IsPath := hp.1
    have hu_notin : u ∉ p'.support := hp.2
    have hw_mem : w ∈ subTree T hT v u := by
      rw [subTree, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← treePath_eq_of_isPath T hT p' hp'_path]
      exact hu_notin
    have hsplit := nuExp_edge_split T hT L hfeas hadj
    have hsplit_rev := nuExp_edge_split T hT L hfeas hadj.symm
    have hS_lt := hsplit.1
    have hmarg_u := hsplit.2.1
    have hmarg_v := hsplit_rev.2.1
    have hmarkov := hsplit.2.2 w hw_mem f h
    let p₁ := tildePi T hT L u v
    let p₂ := tildePi T hT L v u
    let f' := edgeCond p₁ f
    have hS_comm : ∑ a, p₂ a * p₁ a = ∑ a, p₁ a * p₂ a := sum_congr rfl fun a _ => mul_comm _ _
    have hf0_sum : ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c = 0 := by
      rw [← hmarg_u f]; exact hf0
    have hf'0 : nuExp T L (fun τ => f' (τ v)) = 0 := by
      rw [hmarg_v f']
      have hSc : ∑ a, tildePi T hT L v u a * tildePi T hT L u v a = ∑ a, p₁ a * p₂ a := by
        dsimp only [p₁, p₂]; exact sum_congr rfl fun a _ => mul_comm _ _
      simp_rw [hSc]
      exact edgeCond_mean_zero p₁ p₂ (tildePi_nonneg T hT L u v)
        (tildePi_sum_one T hT L hfeas u v) (tildePi_sum_one T hT L hfeas v u) hS_lt f hf0_sum
    have ih' := ih hp'_path f' hf'0 hh0
    have hl2_sq : nuExp T L (fun τ => f' (τ v) ^ 2) ≤
        (edgeTheta M u v) ^ 2 * nuExp T L (fun τ => f (τ u) ^ 2) := by
      rw [hmarg_v (fun c' => f' c' ^ 2), hmarg_u (fun c => f c ^ 2), edgeTheta_sq_ge M hM_nn u v]
      have hSc : ∑ a, tildePi T hT L v u a * tildePi T hT L u v a = ∑ a, p₁ a * p₂ a := by
        dsimp only [p₁, p₂]; exact sum_congr rfl fun a _ => mul_comm _ _
      simp_rw [hSc]
      by_cases hu : M u ≤ 1 / 2 <;> by_cases hv : M v ≤ 1 / 2
      · rw [if_pos hu, if_pos hv]
        exact edgeCond_l2_le_two_side p₁ p₂ (tildePi_nonneg T hT L u v) (tildePi_nonneg T hT L v u)
          (tildePi_sum_one T hT L hfeas u v) (tildePi_sum_one T hT L hfeas v u) hS_lt
          (hM_bd u v hadj) (hM_bd v u hadj.symm) hu hv f hf0_sum
      · rw [if_pos hu, if_neg hv]
        exact edgeCond_l2_le_one_side p₁ p₂ (tildePi_nonneg T hT L u v) (tildePi_nonneg T hT L v u)
          (tildePi_sum_one T hT L hfeas u v) (tildePi_sum_one T hT L hfeas v u) hS_lt
          (hM_bd u v hadj) hu f hf0_sum
      · rw [if_neg hu, if_pos hv]
        exact edgeCond_l2_le_other_side p₁ p₂ (tildePi_nonneg T hT L u v) (tildePi_nonneg T hT L v u)
          (tildePi_sum_one T hT L hfeas u v) (tildePi_sum_one T hT L hfeas v u) hS_lt
          (hM_bd v u hadj.symm) hv f hf0_sum
      · rw [if_neg hu, if_neg hv, one_mul]
        exact edgeCond_l2_le_one p₁ p₂ (tildePi_nonneg T hT L u v) (tildePi_nonneg T hT L v u)
          (tildePi_sum_one T hT L hfeas u v) (tildePi_sum_one T hT L hfeas v u) hS_lt f
    have hl2 : Real.sqrt (nuExp T L (fun τ => f' (τ v) ^ 2)) ≤
        edgeTheta M u v * Real.sqrt (nuExp T L (fun τ => f (τ u) ^ 2)) := by
      have hsq := Real.sqrt_le_sqrt hl2_sq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (edgeTheta_nonneg M u v)] at hsq
      exact hsq
    rw [hmarkov, walkTheta]
    calc |nuExp T L (fun τ => f' (τ v) * h (τ w))|
        ≤ walkTheta M p' * Real.sqrt (nuExp T L (fun τ => f' (τ v) ^ 2)) *
            Real.sqrt (nuExp T L (fun τ => h (τ w) ^ 2)) := ih'
      _ ≤ walkTheta M p' * (edgeTheta M u v * Real.sqrt (nuExp T L (fun τ => f (τ u) ^ 2))) *
            Real.sqrt (nuExp T L (fun τ => h (τ w) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hl2 (walkTheta_nonneg M p')) (Real.sqrt_nonneg _)
      _ = edgeTheta M u v * walkTheta M p' *
            Real.sqrt (nuExp T L (fun τ => f (τ u) ^ 2)) *
            Real.sqrt (nuExp T L (fun τ => h (τ w) ^ 2)) := by ring

-- Step 8b: LCA subtree quadratic bound on a finite tree
private noncomputable def descTree {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u : V) : Finset V :=
  univ.filter fun w => u ∈ (treePath T hT r w).support

private noncomputable def childSet {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u : V) : Finset V :=
  (T.neighborFinset u).filter fun c =>
    (treePath T hT r c).length = (treePath T hT r u).length + 1

private lemma mem_descTree_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u : V) : u ∈ descTree T hT r u := by
  rw [descTree, mem_filter]
  exact ⟨mem_univ _, (treePath T hT r u).end_mem_support⟩

private lemma descTree_root {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) : descTree T hT r r = univ := by
  ext w; simp [descTree]

private lemma treePath_child_eq_concat {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u c : V) (hc : c ∈ childSet T hT r u) :
    ∃ hadj : T.Adj u c, treePath T hT r c = (treePath T hT r u).concat hadj := by
  rw [childSet, mem_filter, SimpleGraph.mem_neighborFinset] at hc
  rcases hc with ⟨hadj, hlen⟩
  refine ⟨hadj, ?_⟩
  have hnc : c ∉ (treePath T hT r u).support := by
    intro hmem
    have hpre := treePath_eq_of_isPath T hT ((treePath T hT r u).takeUntil c hmem)
      ((treePath_isPath T hT r u).takeUntil hmem)
    have hle := SimpleGraph.Walk.length_takeUntil_le_length (treePath T hT r u) hmem
    rw [hpre, hlen] at hle
    omega
  have hp_path : ((treePath T hT r u).concat hadj).IsPath := by
    rw [SimpleGraph.Walk.concat_isPath_iff]
    exact ⟨treePath_isPath T hT r u, hnc⟩
  exact (treePath_eq_of_isPath T hT _ hp_path).symm

private lemma descTree_child_getVert {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u c w : V)
    (hc : c ∈ childSet T hT r u) (hw : w ∈ descTree T hT r c) :
    c = (treePath T hT r w).getVert ((treePath T hT r u).length + 1) := by
  rw [descTree, mem_filter] at hw
  have hc_in := hw.2
  have hlen : (treePath T hT r c).length = (treePath T hT r u).length + 1 :=
    (mem_filter.mp hc).2
  have hpre := treePath_eq_of_isPath T hT ((treePath T hT r w).takeUntil c hc_in)
    ((treePath_isPath T hT r w).takeUntil hc_in)
  have hspec := (treePath T hT r w).take_spec hc_in
  have hidx : ((treePath T hT r w).takeUntil c hc_in).length = (treePath T hT r u).length + 1 := by
    rw [hpre, hlen]
  rw [← hspec, SimpleGraph.Walk.getVert_append, if_neg (by omega), hidx, Nat.sub_self]
  simp

private lemma descTree_children_partition {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u : V) :
    ((↑(childSet T hT r u) : Set V).PairwiseDisjoint (descTree T hT r)) ∧
      (childSet T hT r u).biUnion (descTree T hT r) = (descTree T hT r u).erase u := by
  have hdisj : (↑(childSet T hT r u) : Set V).PairwiseDisjoint (descTree T hT r) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [mem_coe] at hc₁ hc₂
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := descTree_child_getVert T hT r u c₁ w hc₁ hw₁
    have h2 := descTree_child_getVert T hT r u c₂ w hc₂ hw₂
    exact hne (h1.trans h2.symm)
  refine ⟨hdisj, ?_⟩
  ext w
  simp only [mem_biUnion, mem_erase]
  constructor
  · rintro ⟨c, hc, hwc⟩
    have hc_mem := hc
    rw [descTree, mem_filter] at hwc
    have hc_in := hwc.2
    obtain ⟨hadj, hcc⟩ := treePath_child_eq_concat T hT r u c hc_mem
    have hpre := treePath_eq_of_isPath T hT ((treePath T hT r w).takeUntil c hc_in)
      ((treePath_isPath T hT r w).takeUntil hc_in)
    have hspec := congrArg SimpleGraph.Walk.support ((treePath T hT r w).take_spec hc_in)
    rw [SimpleGraph.Walk.support_append] at hspec
    have hu_in_c : u ∈ (treePath T hT r c).support := by
      rw [hcc, SimpleGraph.Walk.support_concat, List.mem_append]
      exact Or.inl (treePath T hT r u).end_mem_support
    have hu_in_w : u ∈ (treePath T hT r w).support := by
      rw [← hspec]
      refine List.mem_append_left _ ?_
      rwa [hpre]
    have hwu : w ≠ u := by
      intro hweq; subst hweq
      have hle := SimpleGraph.Walk.length_takeUntil_le_length (treePath T hT r w) hc_in
      have hlen : (treePath T hT r c).length = (treePath T hT r w).length + 1 :=
        (mem_filter.mp hc_mem).2
      rw [hpre, hlen] at hle
      omega
    exact ⟨hwu, mem_filter.mpr ⟨mem_univ _, hu_in_w⟩⟩
  · rintro ⟨hwu, hw_mem⟩
    rw [descTree, mem_filter] at hw_mem
    have hu_in := hw_mem.2
    let p := treePath T hT r w
    have hp_path := treePath_isPath T hT r w
    let suf := p.dropUntil u hu_in
    have hsuf_path : suf.IsPath := hp_path.dropUntil hu_in
    cases hsuf : suf with
    | nil =>
      exact False.elim (hwu rfl)
    | @cons _ c _ hadj q' =>
      have hpre := treePath_eq_of_isPath T hT (p.takeUntil u hu_in) (hp_path.takeUntil hu_in)
      have hspec := congrArg SimpleGraph.Walk.support (p.take_spec hu_in)
      rw [SimpleGraph.Walk.support_append] at hspec
      have htail : c ∈ suf.support.tail := by
        rw [hsuf, SimpleGraph.Walk.support_cons, List.tail_cons]
        exact q'.start_mem_support
      have hc_in_p : c ∈ p.support := by
        rw [← hspec]
        exact List.mem_append_right _ htail
      have hnc : c ∉ (treePath T hT r u).support := by
        rw [← hpre]
        intro hmem
        have hnd := hp_path.support_nodup
        rw [← hspec] at hnd
        exact (List.nodup_append.mp hnd).2.2 c hmem c htail rfl
      have hcp_path : ((treePath T hT r u).concat hadj).IsPath := by
        rw [SimpleGraph.Walk.concat_isPath_iff]
        exact ⟨treePath_isPath T hT r u, hnc⟩
      have hcp_eq := treePath_eq_of_isPath T hT _ hcp_path
      have hlen_c : (treePath T hT r c).length = (treePath T hT r u).length + 1 := by
        rw [← hcp_eq, SimpleGraph.Walk.length_concat]
      refine ⟨c, mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj, hlen_c⟩, ?_⟩
      rw [descTree, mem_filter]
      exact ⟨mem_univ _, hc_in_p⟩

private lemma treePath_dropUntil_isPath {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (r u w : V) (hw : w ∈ descTree T hT r u) :
    let p := treePath T hT r w
    let hu := (mem_filter.mp hw).2
    treePath T hT u w = p.dropUntil u hu ∧
    ∀ z ∈ (treePath T hT u w).support, z ∈ descTree T hT r u := by
  intro p hu
  have hp_path := treePath_isPath T hT r w
  have hsuf_eq := (treePath_eq_of_isPath T hT (p.dropUntil u hu) (hp_path.dropUntil hu)).symm
  refine ⟨hsuf_eq, fun z hz => ?_⟩
  rw [hsuf_eq] at hz
  have hnd := hp_path.support_nodup
  have hspec := congrArg SimpleGraph.Walk.support (p.take_spec hu)
  rw [SimpleGraph.Walk.support_append] at hspec
  rw [← hspec] at hnd
  let qz := (p.dropUntil u hu).takeUntil z hz
  have hqz_path : qz.IsPath := (hp_path.dropUntil hu).takeUntil hz
  have hq_spec := congrArg SimpleGraph.Walk.support ((p.dropUntil u hu).take_spec hz)
  rw [SimpleGraph.Walk.support_append] at hq_spec
  have hqz_tail_sub : ∀ x ∈ qz.support.tail, x ∈ (p.dropUntil u hu).support.tail := by
    intro x hx
    cases hqz : qz with
    | nil => simp [hqz] at hx
    | cons _ _ =>
      have hx' : x ∈ qz.support := by rw [hqz] at hx ⊢; exact List.mem_cons_of_mem _ hx
      have hsub1 : x ∈ (p.dropUntil u hu).support := by
        rw [← hq_spec]; exact List.mem_append_left _ hx'
      have hhead : (p.dropUntil u hu).support = u :: (p.dropUntil u hu).support.tail := by
        cases hd : p.dropUntil u hu with
        | nil =>
          have huz : u = z := by
            rw [hd, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            exact hz.symm
          subst huz
          have hqz_nil : qz = SimpleGraph.Walk.nil := by
            dsimp only [qz]
            simp [hd]
          exact False.elim (by rw [hqz_nil] at hqz; cases hqz)
        | cons _ _ => simp
      rw [hhead, List.mem_cons] at hsub1
      rcases hsub1 with rfl | hx_tail
      · have hnd_qz : qz.support.Nodup := hqz_path.support_nodup
        rw [hqz, SimpleGraph.Walk.support_cons] at hnd_qz hx
        exact False.elim ((List.nodup_cons.mp hnd_qz).1 hx)
      · exact hx_tail
  let pq : T.Walk r z := (p.takeUntil u hu).append qz
  have hpq_nd : pq.support.Nodup := by
    rw [SimpleGraph.Walk.support_append]
    refine List.nodup_append.mpr ⟨(hp_path.takeUntil hu).support_nodup, hqz_path.support_nodup.tail, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (List.nodup_append.mp hnd).2.2 a ha a (hqz_tail_sub a hb) rfl
  have hpq_path : pq.IsPath := (SimpleGraph.Walk.isPath_def _).mpr hpq_nd
  have hpq_eq := treePath_eq_of_isPath T hT pq hpq_path
  rw [descTree, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [← hpq_eq, SimpleGraph.Walk.support_append]
  exact List.mem_append_left _ (p.takeUntil u hu).end_mem_support

private lemma walkTheta_child {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (M : V → ℝ) (r u c w : V)
    (hc : c ∈ childSet T hT r u) (hw : w ∈ descTree T hT r c) :
    walkTheta M (treePath T hT u w) =
      edgeTheta M u c * walkTheta M (treePath T hT c w) := by
  have hadj : T.Adj u c := (SimpleGraph.mem_neighborFinset ..).mp (mem_filter.mp hc).1
  have hc_sub := (treePath_dropUntil_isPath T hT r c w hw).2
  have hu_notin : u ∉ (treePath T hT c w).support := by
    intro hmem
    have hu_in := hc_sub u hmem
    have hsub : descTree T hT r c ⊆ (descTree T hT r u).erase u := by
      rw [← (descTree_children_partition T hT r u).2]
      exact subset_biUnion_of_mem (descTree T hT r) hc
    exact (mem_erase.mp (hsub hu_in)).1 rfl
  let q : T.Walk u w := SimpleGraph.Walk.cons hadj (treePath T hT c w)
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨treePath_isPath T hT c w, hu_notin⟩
  rw [← treePath_eq_of_isPath T hT q hq_path]
  rfl

private lemma walkTheta_lca {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (M : V → ℝ) (r u c₁ c₂ v₁ v₂ : V)
    (hc₁ : c₁ ∈ childSet T hT r u) (hc₂ : c₂ ∈ childSet T hT r u) (hne : c₁ ≠ c₂)
    (hv₁ : v₁ ∈ descTree T hT r c₁) (hv₂ : v₂ ∈ descTree T hT r c₂) :
    walkTheta M (treePath T hT v₁ v₂) =
      walkTheta M (treePath T hT u v₁) * walkTheta M (treePath T hT u v₂) := by
  have hpart := descTree_children_partition T hT r u
  have hv₁_sub := (treePath_dropUntil_isPath T hT r c₁ v₁ hv₁).2
  have hv₂_sub := (treePath_dropUntil_isPath T hT r c₂ v₂ hv₂).2
  have hadj₁ : T.Adj u c₁ := (SimpleGraph.mem_neighborFinset ..).mp (mem_filter.mp hc₁).1
  have hadj₂ : T.Adj u c₂ := (SimpleGraph.mem_neighborFinset ..).mp (mem_filter.mp hc₂).1
  have hu_notin₁ : u ∉ (treePath T hT c₁ v₁).support := by
    intro hmem
    have hsub : descTree T hT r c₁ ⊆ (descTree T hT r u).erase u := by
      rw [← hpart.2]; exact subset_biUnion_of_mem (descTree T hT r) hc₁
    exact (mem_erase.mp (hsub (hv₁_sub u hmem))).1 rfl
  have hu_notin₂ : u ∉ (treePath T hT c₂ v₂).support := by
    intro hmem
    have hsub : descTree T hT r c₂ ⊆ (descTree T hT r u).erase u := by
      rw [← hpart.2]; exact subset_biUnion_of_mem (descTree T hT r) hc₂
    exact (mem_erase.mp (hsub (hv₂_sub u hmem))).1 rfl
  let p₁ : T.Walk u v₁ := SimpleGraph.Walk.cons hadj₁ (treePath T hT c₁ v₁)
  let p₂ : T.Walk u v₂ := SimpleGraph.Walk.cons hadj₂ (treePath T hT c₂ v₂)
  have hp₁ : p₁.IsPath := by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT c₁ v₁, hu_notin₁⟩
  have hp₂ : p₂.IsPath := by rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT c₂ v₂, hu_notin₂⟩
  let q : T.Walk v₁ v₂ := p₁.reverse.append p₂
  have hq_nd : q.support.Nodup := by
    rw [SimpleGraph.Walk.support_append]
    refine List.nodup_append.mpr ⟨(hp₁.reverse).support_nodup, hp₂.support_nodup.tail, ?_⟩
    intro a ha b hb hab
    subst hab
    have ha' : a ∈ p₁.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha; exact ha
    have hb_tail : a ∈ (treePath T hT c₂ v₂).support := by
      dsimp only [p₂] at hb
      rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hb
      exact hb
    have ha_c2 : a ∈ descTree T hT r c₂ := hv₂_sub a hb_tail
    have ha_ne_u : a ≠ u := fun h => hu_notin₂ (h ▸ hb_tail)
    dsimp only [p₁] at ha'
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha'
    rcases ha' with rfl | ha_c1
    · exact ha_ne_u rfl
    · exact Finset.disjoint_left.mp (hpart.1 (mem_coe.mpr hc₁) (mem_coe.mpr hc₂) hne)
        (hv₁_sub a ha_c1) ha_c2
  have hq_path : q.IsPath := (SimpleGraph.Walk.isPath_def _).mpr hq_nd
  have hq_eq := treePath_eq_of_isPath T hT q hq_path
  rw [← hq_eq, walkTheta_append, walkTheta_reverse]
  rw [treePath_eq_of_isPath T hT p₁ hp₁, treePath_eq_of_isPath T hT p₂ hp₂]

private lemma tree_lca_quadratic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (M : V → ℝ) (r : V)
    (P : Finset V) (x : V → ℝ) (hx_nn : ∀ v, 0 ≤ x v) (hx_supp : ∀ v, v ∉ P → x v = 0)
    (lam : V → ℝ) (hlam_ge : ∀ v, 1 ≤ lam v) (hlam_port : ∀ ρ ∈ P, lam ρ = 1)
    {Θ : ℝ} (hΘ_nn : 0 ≤ Θ) (hΘ_le : Θ ^ 2 ≤ 1 / 4)
    (hlam_step : ∀ u : V, (∃ ρ ∈ P, ρ ∈ descTree T hT r u) →
      ∑ c ∈ (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
        (lam u * edgeTheta M u c / lam c) ^ 2 ≤ Θ ^ 2) :
    ∑ u : V, ∑ v : V, (if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) ≤
      (4 * Θ + 4 * Θ ^ 2) * ∑ v : V, x v ^ 2 := by
  let S : V → ℝ := fun w => ∑ u ∈ descTree T hT r w, x u * walkTheta M (treePath T hT w u)
  let Y : V → ℝ := fun w => ∑ c ∈ childSet T hT r w, edgeTheta M w c * S c
  have hS_nn : ∀ w, 0 ≤ S w := fun w =>
    sum_nonneg fun u _ => mul_nonneg (hx_nn u) (walkTheta_nonneg M _)
  have hY_nn : ∀ w, 0 ≤ Y w := fun w =>
    sum_nonneg fun c _ => mul_nonneg (edgeTheta_nonneg M w c) (hS_nn c)
  have hS_eq : ∀ w, S w = x w + Y w := by
    intro w
    have hpart := descTree_children_partition T hT r w
    dsimp only [S]
    rw [← Finset.add_sum_erase (descTree T hT r w) (fun u => x u * walkTheta M (treePath T hT w u))
      (mem_descTree_self T hT r w)]
    have hnil : treePath T hT w w = SimpleGraph.Walk.nil :=
      (treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
    have hw_term : x w * walkTheta M (treePath T hT w w) = x w := by
      rw [hnil]; simp [walkTheta]
    rw [hw_term, ← hpart.2, Finset.sum_biUnion hpart.1]
    congr 1
    dsimp only [Y, S]
    refine sum_congr rfl fun c hc => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [walkTheta_child T hT M r w c u hc hu]; ring
  have hlca_ind : ∀ k : ℕ, ∀ w : V, (descTree T hT r w).card ≤ k →
      ∑ u ∈ descTree T hT r w, ∑ v ∈ descTree T hT r w,
        (if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) =
      ∑ z ∈ descTree T hT r w,
        (2 * x z * Y z + ∑ c₁ ∈ childSet T hT r z, ∑ c₂ ∈ childSet T hT r z,
          if c₁ ≠ c₂ then (edgeTheta M z c₁ * S c₁) * (edgeTheta M z c₂ * S c₂) else 0) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hmem := mem_descTree_self T hT r w
      have hpos : 0 < (descTree T hT r w).card := card_pos.mpr ⟨w, hmem⟩
      omega
    | succ k ih =>
      intro w hw_card
      have hpart := descTree_children_partition T hT r w
      have hw_mem := mem_descTree_self T hT r w
      have hsplit_sum : ∀ (G : V → ℝ),
          ∑ u ∈ descTree T hT r w, G u =
            G w + ∑ c ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c, G u := fun G => by
        rw [← Finset.add_sum_erase (descTree T hT r w) G hw_mem, ← hpart.2, Finset.sum_biUnion hpart.1]
      have hLHS_split : (∑ u ∈ descTree T hT r w, ∑ v ∈ descTree T hT r w,
            if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) =
          (2 * x w * Y w + ∑ c₁ ∈ childSet T hT r w, ∑ c₂ ∈ childSet T hT r w,
            if c₁ ≠ c₂ then (edgeTheta M w c₁ * S c₁) * (edgeTheta M w c₂ * S c₂) else 0) +
          ∑ c ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c, ∑ v ∈ descTree T hT r c,
            if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0 := by
        rw [hsplit_sum]
        simp_rw [hsplit_sum (fun v => _)]
        have hww : (if w ≠ w then x w * x w * walkTheta M (treePath T hT w w) else 0) = 0 := by simp
        have hwc : (∑ c ∈ childSet T hT r w, ∑ v ∈ descTree T hT r c,
            if w ≠ v then x w * x v * walkTheta M (treePath T hT w v) else 0) = x w * Y w := by
          dsimp only [Y, S]; rw [mul_sum]
          refine sum_congr rfl fun c hc => ?_
          rw [← mul_assoc, mul_sum]
          refine sum_congr rfl fun v hv => ?_
          have hsub : descTree T hT r c ⊆ (descTree T hT r w).erase w := by
            rw [← hpart.2]; exact subset_biUnion_of_mem (descTree T hT r) hc
          have hne : w ≠ v := fun h => (mem_erase.mp (hsub (h ▸ hv))).1 rfl
          rw [if_pos hne, walkTheta_child T hT M r w c v hc hv]; ring
        have hcw : (∑ c ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c,
            if u ≠ w then x u * x w * walkTheta M (treePath T hT u w) else 0) = x w * Y w := by
          dsimp only [Y, S]; rw [mul_sum]
          refine sum_congr rfl fun c hc => ?_
          rw [← mul_assoc, mul_sum]
          refine sum_congr rfl fun u hu => ?_
          have hsub : descTree T hT r c ⊆ (descTree T hT r w).erase w := by
            rw [← hpart.2]; exact subset_biUnion_of_mem (descTree T hT r) hc
          have hne : u ≠ w := (mem_erase.mp (hsub hu)).1
          have hrev : treePath T hT u w = (treePath T hT w u).reverse :=
            (treePath_eq_of_isPath T hT _ (treePath_isPath T hT w u).reverse).symm
          rw [if_pos hne, hrev, walkTheta_reverse, walkTheta_child T hT M r w c u hc hu]; ring
        have hcc : (∑ c₁ ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c₁,
            ∑ c₂ ∈ childSet T hT r w, ∑ v ∈ descTree T hT r c₂,
              if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) =
            (∑ c₁ ∈ childSet T hT r w, ∑ c₂ ∈ childSet T hT r w,
              if c₁ ≠ c₂ then (edgeTheta M w c₁ * S c₁) * (edgeTheta M w c₂ * S c₂) else 0) +
            ∑ c ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c, ∑ v ∈ descTree T hT r c,
              if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0 := by
          have hswap1 : ∀ c₁ ∈ childSet T hT r w,
              (∑ u ∈ descTree T hT r c₁, ∑ c₂ ∈ childSet T hT r w, ∑ v ∈ descTree T hT r c₂,
                if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) =
              ∑ c₂ ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c₁, ∑ v ∈ descTree T hT r c₂,
                if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0 := fun c₁ _ => sum_comm
          rw [sum_congr rfl hswap1]
          have hsplit_c2 : ∀ c₁ ∈ childSet T hT r w,
              (∑ c₂ ∈ childSet T hT r w, ∑ u ∈ descTree T hT r c₁, ∑ v ∈ descTree T hT r c₂,
                if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) =
              (∑ c₂ ∈ childSet T hT r w, if c₁ ≠ c₂ then (edgeTheta M w c₁ * S c₁) * (edgeTheta M w c₂ * S c₂) else 0) +
              (∑ u ∈ descTree T hT r c₁, ∑ v ∈ descTree T hT r c₁,
                if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) := by
            intro c₁ hc₁
            have hdiag : (∑ u ∈ descTree T hT r c₁, ∑ v ∈ descTree T hT r c₁,
                  if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) =
                ∑ c₂ ∈ childSet T hT r w, if c₁ = c₂ then
                  ∑ u ∈ descTree T hT r c₁, ∑ v ∈ descTree T hT r c₁,
                    if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0 else 0 := by
              symm
              exact (Finset.sum_eq_single c₁ (fun c₂ _ hne => if_neg hne.symm)
                (fun hnc => False.elim (hnc hc₁))).trans (if_pos rfl)
            rw [hdiag, ← sum_add_distrib]
            refine sum_congr rfl fun c₂ hc₂ => ?_
            by_cases h12 : c₁ = c₂
            · subst h12; simp
            · rw [if_pos h12, if_neg h12, add_zero]
              have hprod_eq : (edgeTheta M w c₁ * S c₁) * (edgeTheta M w c₂ * S c₂) =
                  ∑ u ∈ descTree T hT r c₁, ∑ v ∈ descTree T hT r c₂,
                    x u * x v * (walkTheta M (treePath T hT w u) * walkTheta M (treePath T hT w v)) := by
                dsimp only [S]
                have h1 : edgeTheta M w c₁ * ∑ u ∈ descTree T hT r c₁, x u * walkTheta M (treePath T hT c₁ u) =
                    ∑ u ∈ descTree T hT r c₁, x u * walkTheta M (treePath T hT w u) := by
                  rw [mul_sum]; refine sum_congr rfl fun u hu => ?_
                  rw [walkTheta_child T hT M r w c₁ u hc₁ hu]; ring
                have h2 : edgeTheta M w c₂ * ∑ v ∈ descTree T hT r c₂, x v * walkTheta M (treePath T hT c₂ v) =
                    ∑ v ∈ descTree T hT r c₂, x v * walkTheta M (treePath T hT w v) := by
                  rw [mul_sum]; refine sum_congr rfl fun v hv => ?_
                  rw [walkTheta_child T hT M r w c₂ v hc₂ hv]; ring
                rw [h1, h2, sum_mul]
                refine sum_congr rfl fun u _ => ?_
                rw [mul_sum]
                refine sum_congr rfl fun v _ => by ring
              rw [hprod_eq]
              refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
              have hne_uv : u ≠ v := fun huv =>
                Finset.disjoint_left.mp (hpart.1 (mem_coe.mpr hc₁) (mem_coe.mpr hc₂) h12) hu (huv ▸ hv)
              rw [if_pos hne_uv, walkTheta_lca T hT M r w c₁ c₂ u v hc₁ hc₂ h12 hu hv]
          rw [sum_congr rfl hsplit_c2, sum_add_distrib]
        have hsum_add2 : (∑ x_1 ∈ childSet T hT r w, ∑ x_2 ∈ descTree T hT r x_1,
              ((if x_2 ≠ w then x x_2 * x w * walkTheta M (treePath T hT x_2 w) else 0) +
                ∑ c ∈ childSet T hT r w, ∑ v ∈ descTree T hT r c,
                  if x_2 ≠ v then x x_2 * x v * walkTheta M (treePath T hT x_2 v) else 0)) =
            (∑ x_1 ∈ childSet T hT r w, ∑ x_2 ∈ descTree T hT r x_1,
              if x_2 ≠ w then x x_2 * x w * walkTheta M (treePath T hT x_2 w) else 0) +
            ∑ x_1 ∈ childSet T hT r w, ∑ x_2 ∈ descTree T hT r x_1,
              ∑ c ∈ childSet T hT r w, ∑ v ∈ descTree T hT r c,
                if x_2 ≠ v then x x_2 * x v * walkTheta M (treePath T hT x_2 v) else 0 := by
          simp_rw [sum_add_distrib]
        rw [hww, zero_add, hsum_add2, hwc, hcw, hcc]
        ring
      have hRHS_split := hsplit_sum (fun z =>
        2 * x z * Y z + ∑ c₁ ∈ childSet T hT r z, ∑ c₂ ∈ childSet T hT r z,
          if c₁ ≠ c₂ then (edgeTheta M z c₁ * S c₁) * (edgeTheta M z c₂ * S c₂) else 0)
      rw [hLHS_split, hRHS_split]; congr 1
      refine sum_congr rfl fun c hc => ih c ?_
      have hsub : descTree T hT r c ⊆ (descTree T hT r w).erase w := by
        rw [← hpart.2]; exact subset_biUnion_of_mem (descTree T hT r) hc
      have hlt : (descTree T hT r c).card < (descTree T hT r w).card := by
        calc (descTree T hT r c).card ≤ ((descTree T hT r w).erase w).card := card_le_card hsub
          _ = (descTree T hT r w).card - 1 := card_erase_of_mem hw_mem
          _ < (descTree T hT r w).card := Nat.sub_lt (card_pos.mpr ⟨w, hw_mem⟩) Nat.zero_lt_one
      omega
  have hlca := hlca_ind (Fintype.card V) r (card_le_univ _)
  rw [descTree_root] at hlca
  have hlca_le : ∑ u : V, ∑ v : V, (if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0) ≤
      ∑ z : V, (2 * x z * Y z + Y z ^ 2) := by
    rw [hlca]
    refine sum_le_sum fun z _ => ?_
    have hY2 : ∑ c₁ ∈ childSet T hT r z, ∑ c₂ ∈ childSet T hT r z,
          (if c₁ ≠ c₂ then (edgeTheta M z c₁ * S c₁) * (edgeTheta M z c₂ * S c₂) else 0) ≤ Y z ^ 2 := by
      have hYsq : Y z ^ 2 = ∑ c₁ ∈ childSet T hT r z, ∑ c₂ ∈ childSet T hT r z,
          (edgeTheta M z c₁ * S c₁) * (edgeTheta M z c₂ * S c₂) := by
        dsimp only [Y]; rw [sq, sum_mul]
        refine sum_congr rfl fun c₁ _ => mul_sum ..
      rw [hYsq]
      refine sum_le_sum fun c₁ _ => sum_le_sum fun c₂ _ => ?_
      split_ifs
      · rfl
      · exact mul_nonneg (mul_nonneg (edgeTheta_nonneg M z c₁) (hS_nn c₁))
          (mul_nonneg (edgeTheta_nonneg M z c₂) (hS_nn c₂))
    linarith
  have hS_zero : ∀ w : V, ¬ (∃ ρ ∈ P, ρ ∈ descTree T hT r w) → S w = 0 := fun w hnex => by
    dsimp only [S]
    refine sum_eq_zero fun u hu => ?_
    have huP : u ∉ P := fun h => hnex ⟨u, h, hu⟩
    rw [hx_supp u huP, zero_mul]
  let S' : V → ℝ := fun w => lam w * S w
  let Y' : V → ℝ := fun w => lam w * Y w
  have hY'_sq : ∀ w, Y' w ^ 2 ≤ Θ ^ 2 * ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
      S' c ^ 2 := by
    intro w
    by_cases hw_port : ∃ ρ ∈ P, ρ ∈ descTree T hT r w
    · let ch' := (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c)
      have hY'_eq : Y' w = ∑ c ∈ ch', (lam w * edgeTheta M w c / lam c) * S' c := by
        dsimp only [Y', Y, S']
        rw [mul_sum]
        have hrest : ∑ c ∈ (childSet T hT r w).filter (fun c => ¬ ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
            lam w * (edgeTheta M w c * S c) = 0 :=
          sum_eq_zero fun c hc => by
            rw [mem_filter] at hc
            rw [hS_zero c hc.2, mul_zero, mul_zero]
        have hsum_f := sum_filter_add_sum_filter_not (childSet T hT r w)
          (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c) (fun c => lam w * (edgeTheta M w c * S c))
        rw [← hsum_f, hrest, add_zero]
        refine sum_congr rfl fun c _ => ?_
        have hc_ne : lam c ≠ 0 := by linarith [hlam_ge c]
        field_simp [hc_ne]
      rw [hY'_eq]
      have hcs := sum_mul_sq_le_sq_mul_sq ch'
        (fun c => lam w * edgeTheta M w c / lam c) (fun c => S' c)
      calc (∑ c ∈ ch', (lam w * edgeTheta M w c / lam c) * S' c) ^ 2
          ≤ (∑ c ∈ ch', (lam w * edgeTheta M w c / lam c) ^ 2) * ∑ c ∈ ch', S' c ^ 2 := hcs
        _ ≤ Θ ^ 2 * ∑ c ∈ ch', S' c ^ 2 :=
            mul_le_mul_of_nonneg_right (hlam_step w hw_port) (sum_nonneg fun c _ => sq_nonneg _)
    · have hY0 : Y w = 0 := by
        dsimp only [Y]
        refine sum_eq_zero fun c hc => ?_
        have hc_not : ¬ (∃ ρ ∈ P, ρ ∈ descTree T hT r c) := by
          rintro ⟨ρ, hρP, hρc⟩
          have hsub : descTree T hT r c ⊆ (descTree T hT r w).erase w := by
            rw [← (descTree_children_partition T hT r w).2]
            exact subset_biUnion_of_mem (descTree T hT r) hc
          exact hw_port ⟨ρ, hρP, (mem_erase.mp (hsub hρc)).2⟩
        rw [hS_zero c hc_not, mul_zero]
      dsimp only [Y']; rw [hY0, mul_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun c _ => sq_nonneg _)
  have hS'_sum : ∑ w : V, S' w ^ 2 ≤ 4 * ∑ w : V, x w ^ 2 := by
    have hpt : ∀ w : V, S' w ^ 2 ≤ 2 * x w ^ 2 + 2 * Y' w ^ 2 := fun w => by
      have hlam_x : lam w * x w = x w := by
        by_cases hwP : w ∈ P
        · rw [hlam_port w hwP, one_mul]
        · rw [hx_supp w hwP, mul_zero]
      have h1 : S' w = x w + Y' w := by
        dsimp only [S', Y']; rw [hS_eq w, mul_add, hlam_x]
      rw [h1]
      nlinarith [sq_nonneg (x w - Y' w)]
    have hsum_ch : ∑ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
          S' c ^ 2 ≤ ∑ c : V, S' c ^ 2 := by
      have hle_all : ∀ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
            S' c ^ 2 ≤ ∑ c ∈ childSet T hT r w, S' c ^ 2 := fun w =>
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => sq_nonneg _)
      have hdisj_ch : (↑(univ : Finset V) : Set V).PairwiseDisjoint (childSet T hT r) := by
        intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro c hc₁ hc₂
        obtain ⟨hadj₁, hc1_eq⟩ := treePath_child_eq_concat T hT r w₁ c hc₁
        obtain ⟨hadj₂, hc2_eq⟩ := treePath_child_eq_concat T hT r w₂ c hc₂
        have hw₁_len := (mem_filter.mp hc₁).2
        have hw₂_len := (mem_filter.mp hc₂).2
        have hlen_eq : (treePath T hT r w₁).length = (treePath T hT r w₂).length := by omega
        have hget : ∀ {a : V} (p : T.Walk r a) (hadj : T.Adj a c),
            (p.concat hadj).getVert p.length = a := fun p hadj => by
          rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append,
            if_neg (lt_irrefl _), Nat.sub_self]
          rfl
        have hw₁_gv : w₁ = (treePath T hT r c).getVert (treePath T hT r w₁).length := by
          rw [hc1_eq]; exact (hget (treePath T hT r w₁) hadj₁).symm
        have hw₂_gv : w₂ = (treePath T hT r c).getVert (treePath T hT r w₂).length := by
          rw [hc2_eq]; exact (hget (treePath T hT r w₂) hadj₂).symm
        exact hne (hw₁_gv.trans (hlen_eq ▸ hw₂_gv.symm))
      calc ∑ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c), S' c ^ 2
          ≤ ∑ w : V, ∑ c ∈ childSet T hT r w, S' c ^ 2 := sum_le_sum fun w _ => hle_all w
        _ = ∑ c ∈ univ.biUnion (childSet T hT r), S' c ^ 2 := (Finset.sum_biUnion hdisj_ch).symm
        _ ≤ ∑ c : V, S' c ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => sq_nonneg _)
    have hsum_Y' : ∑ w : V, Y' w ^ 2 ≤ Θ ^ 2 * ∑ c : V, S' c ^ 2 := by
      calc ∑ w : V, Y' w ^ 2
          ≤ ∑ w : V, Θ ^ 2 * ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c), S' c ^ 2 :=
            sum_le_sum fun w _ => hY'_sq w
        _ = Θ ^ 2 * ∑ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c), S' c ^ 2 :=
            (mul_sum ..).symm
        _ ≤ Θ ^ 2 * ∑ c : V, S' c ^ 2 := mul_le_mul_of_nonneg_left hsum_ch (sq_nonneg _)
    have hle2 : ∑ w : V, S' w ^ 2 ≤ 2 * ∑ w : V, x w ^ 2 + (1 / 2 : ℝ) * ∑ w : V, S' w ^ 2 := by
      have hnn : 0 ≤ ∑ w : V, S' w ^ 2 := sum_nonneg fun w _ => sq_nonneg _
      calc ∑ w : V, S' w ^ 2
          ≤ ∑ w : V, (2 * x w ^ 2 + 2 * Y' w ^ 2) := sum_le_sum fun w _ => hpt w
        _ = 2 * ∑ w : V, x w ^ 2 + 2 * ∑ w : V, Y' w ^ 2 := by
              rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 2 * ∑ w : V, x w ^ 2 + 2 * (Θ ^ 2 * ∑ w : V, S' w ^ 2) := by linarith
        _ ≤ 2 * ∑ w : V, x w ^ 2 + (1 / 2 : ℝ) * ∑ w : V, S' w ^ 2 := by nlinarith
    linarith
  have hY_sum : ∑ w : V, Y w ^ 2 ≤ 4 * Θ ^ 2 * ∑ w : V, x w ^ 2 := by
    have hle1 : ∑ w : V, Y w ^ 2 ≤ ∑ w : V, Y' w ^ 2 := by
      refine sum_le_sum fun w _ => ?_
      have h1 : Y w ^ 2 ≤ (lam w * Y w) ^ 2 := by
        have hY_le : Y w ≤ lam w * Y w := by
          calc Y w = 1 * Y w := (one_mul _).symm
            _ ≤ lam w * Y w := mul_le_mul_of_nonneg_right (hlam_ge w) (hY_nn w)
        exact by rw [sq, sq]; exact mul_self_le_mul_self (hY_nn w) hY_le
      exact h1
    have hle2 : ∑ w : V, Y' w ^ 2 ≤ Θ ^ 2 * ∑ c : V, S' c ^ 2 := by
      have hsum_ch : ∑ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
            S' c ^ 2 ≤ ∑ c : V, S' c ^ 2 := by
        have hle_all : ∀ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
              S' c ^ 2 ≤ ∑ c ∈ childSet T hT r w, S' c ^ 2 := fun w =>
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun c _ _ => sq_nonneg _)
        have hdisj_ch : (↑(univ : Finset V) : Set V).PairwiseDisjoint (childSet T hT r) := by
          intro w₁ _ w₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro c hc₁ hc₂
          obtain ⟨hadj₁, hc1_eq⟩ := treePath_child_eq_concat T hT r w₁ c hc₁
          obtain ⟨hadj₂, hc2_eq⟩ := treePath_child_eq_concat T hT r w₂ c hc₂
          have hw₁_len := (mem_filter.mp hc₁).2
          have hw₂_len := (mem_filter.mp hc₂).2
          have hlen_eq : (treePath T hT r w₁).length = (treePath T hT r w₂).length := by omega
          have hget : ∀ {a : V} (p : T.Walk r a) (hadj : T.Adj a c),
              (p.concat hadj).getVert p.length = a := fun p hadj => by
            rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append,
              if_neg (lt_irrefl _), Nat.sub_self]; rfl
          have hw₁_gv : w₁ = (treePath T hT r c).getVert (treePath T hT r w₁).length := by
            rw [hc1_eq]; exact (hget (treePath T hT r w₁) hadj₁).symm
          have hw₂_gv : w₂ = (treePath T hT r c).getVert (treePath T hT r w₂).length := by
            rw [hc2_eq]; exact (hget (treePath T hT r w₂) hadj₂).symm
          exact hne (hw₁_gv.trans (hlen_eq ▸ hw₂_gv.symm))
        calc ∑ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c), S' c ^ 2
            ≤ ∑ w : V, ∑ c ∈ childSet T hT r w, S' c ^ 2 := sum_le_sum fun w _ => hle_all w
          _ = ∑ c ∈ univ.biUnion (childSet T hT r), S' c ^ 2 := (Finset.sum_biUnion hdisj_ch).symm
          _ ≤ ∑ c : V, S' c ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => sq_nonneg _)
      calc ∑ w : V, Y' w ^ 2
          ≤ ∑ w : V, Θ ^ 2 * ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c), S' c ^ 2 :=
            sum_le_sum fun w _ => hY'_sq w
        _ = Θ ^ 2 * ∑ w : V, ∑ c ∈ (childSet T hT r w).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c), S' c ^ 2 :=
            (mul_sum ..).symm
        _ ≤ Θ ^ 2 * ∑ c : V, S' c ^ 2 := mul_le_mul_of_nonneg_left hsum_ch (sq_nonneg _)
    calc ∑ w : V, Y w ^ 2 ≤ ∑ w : V, Y' w ^ 2 := hle1
      _ ≤ Θ ^ 2 * ∑ c : V, S' c ^ 2 := hle2
      _ ≤ Θ ^ 2 * (4 * ∑ c : V, x c ^ 2) := mul_le_mul_of_nonneg_left hS'_sum (sq_nonneg _)
      _ = 4 * Θ ^ 2 * ∑ w : V, x w ^ 2 := by ring
  have hcs_xy : ∑ z : V, 2 * x z * Y z ≤ 4 * Θ * ∑ z : V, x z ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ x Y
    have hsum_nn1 : 0 ≤ ∑ z : V, x z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
    have hsum_nn2 : 0 ≤ ∑ z : V, Y z ^ 2 := sum_nonneg fun z _ => sq_nonneg _
    have hxy_le : ∑ z : V, x z * Y z ≤ 2 * Θ * ∑ z : V, x z ^ 2 := by
      have hsq : (∑ z : V, x z * Y z) ^ 2 ≤ (2 * Θ * ∑ z : V, x z ^ 2) ^ 2 := by
        calc (∑ z : V, x z * Y z) ^ 2
            ≤ (∑ z : V, x z ^ 2) * ∑ z : V, Y z ^ 2 := hcs
          _ ≤ (∑ z : V, x z ^ 2) * (4 * Θ ^ 2 * ∑ z : V, x z ^ 2) :=
              mul_le_mul_of_nonneg_left hY_sum hsum_nn1
          _ = (2 * Θ * ∑ z : V, x z ^ 2) ^ 2 := by ring
      have hrhs_nn : 0 ≤ 2 * Θ * ∑ z : V, x z ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hΘ_nn) hsum_nn1
      exact le_of_sq_le_sq hsq hrhs_nn
    calc ∑ z : V, 2 * x z * Y z = 2 * ∑ z : V, x z * Y z := by
          rw [mul_sum]; refine sum_congr rfl fun z _ => by ring
      _ ≤ 2 * (2 * Θ * ∑ z : V, x z ^ 2) := by linarith
      _ = 4 * Θ * ∑ z : V, x z ^ 2 := by ring
  calc ∑ u : V, ∑ v : V, (if u ≠ v then x u * x v * walkTheta M (treePath T hT u v) else 0)
      ≤ ∑ z : V, (2 * x z * Y z + Y z ^ 2) := hlca_le
    _ = ∑ z : V, 2 * x z * Y z + ∑ z : V, Y z ^ 2 := sum_add_distrib
    _ ≤ 4 * Θ * ∑ v : V, x v ^ 2 + 4 * Θ ^ 2 * ∑ v : V, x v ^ 2 := add_le_add hcs_xy hY_sum
    _ = (4 * Θ + 4 * Θ ^ 2) * ∑ v : V, x v ^ 2 := by ring

-- Step 9: Generalized tree covariance lemma for any tree T on V injecting into B
private lemma log_le_rpow_of_pos {C p d : ℝ} (hC : 0 < C) (hp : 0 < p) (hd1 : 1 ≤ d)
    (hd_pow : C / p ≤ d ^ p) :
    C * Real.log d ≤ d ^ (2 * p) := by
  have hd_pos : 0 < d := by linarith
  have hdp_pos : 0 < d ^ p := Real.rpow_pos_of_pos hd_pos p
  have h1 : Real.log (d ^ p) ≤ d ^ p - 1 := Real.log_le_sub_one_of_pos hdp_pos
  have h2 : Real.log (d ^ p) = p * Real.log d := Real.log_rpow hd_pos p
  have h3 : Real.log d ≤ d ^ p / p := by
    rw [le_div_iff₀ hp, mul_comm]; linarith
  calc C * Real.log d ≤ C * (d ^ p / p) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = (C / p) * d ^ p := by ring
    _ ≤ d ^ p * d ^ p := mul_le_mul_of_nonneg_right hd_pow hdp_pos.le
    _ = d ^ (p + p) := (Real.rpow_add hd_pos p p).symm
    _ = d ^ (2 * p) := by ring_nf

private noncomputable def edgeK {n : ℕ} (G : SimpleGraph (Fin n)) (d η γ : ℝ)
    {V : Type*} (val : V → Fin n) (u v : V) : ℝ :=
  if (G.degree (val u) : ℝ) ≤ deltaBar d η then
    (if (G.degree (val v) : ℝ) ≤ deltaBar d η then d ^ γ else d ^ (-(1 : ℝ) / 2))
  else (d ^ γ * (G.degree (val u) : ℝ)) ^ (-(1 : ℝ) / 2)

private lemma edgeK_pos {n : ℕ} (G : SimpleGraph (Fin n)) {d η γ : ℝ} (hd : 0 < d)
    {V : Type*} (val : V → Fin n) (u v : V) :
    0 < edgeK G d η γ val u v := by
  dsimp only [edgeK]
  split_ifs with hu hv
  · exact Real.rpow_pos_of_pos hd _
  · exact Real.rpow_pos_of_pos hd _
  · have hΔ : 0 < deltaBar d η := by
      dsimp only [deltaBar]; have := Real.rpow_pos_of_pos hd ((1 : ℝ) / 2 + η); linarith
    have hdeg : (0 : ℝ) < G.degree (val u) := by linarith [not_le.mp hu]
    exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hd _) hdeg) _

private noncomputable def walkK {n : ℕ} (G : SimpleGraph (Fin n)) (d η γ : ℝ)
    {V : Type*} (val : V → Fin n) (T : SimpleGraph V) :
    ∀ {u w : V}, T.Walk u w → ℝ
  | _, _, SimpleGraph.Walk.nil => 1
  | _, _, SimpleGraph.Walk.cons (u := u) (v := v) _ p' => edgeK G d η γ val u v * walkK G d η γ val T p'

private lemma walkK_pos {n : ℕ} (G : SimpleGraph (Fin n)) {d η γ : ℝ} (hd : 0 < d)
    {V : Type*} (val : V → Fin n) (T : SimpleGraph V)
    {u w : V} (p : T.Walk u w) : 0 < walkK G d η γ val T p := by
  induction p with
  | nil => simp [walkK]
  | @cons u v w _ p' ih => exact mul_pos (edgeK_pos G hd val u v) ih

private lemma walkK_append {n : ℕ} (G : SimpleGraph (Fin n)) (d η γ : ℝ)
    {V : Type*} (val : V → Fin n) (T : SimpleGraph V)
    {u v w : V} (p : T.Walk u v) (q : T.Walk v w) :
    walkK G d η γ val T (p.append q) = walkK G d η γ val T p * walkK G d η γ val T q := by
  induction p with
  | nil => simp [walkK]
  | @cons a b c hab p' ih =>
    simp only [SimpleGraph.Walk.cons_append, walkK]
    rw [ih q]; ring

private lemma walkK_ge_one_of_breakpoint {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D γ : ℝ} {S : Finset (Fin n)} (hd : 1 ≤ d)
    (hα : 1 < alphaW C d) (hα_le : alphaW C d ≤ d ^ (γ / 4))
    (hγ_pos : 0 < γ) (hA_ge : 4 / γ + 10 ≤ A + 1)
    (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S)
    {V : Type*} [Fintype V] [DecidableEq V] (val : V → Fin n)
    (hval_inj : Function.Injective val) (hvalB : ∀ v, val v ∈ B)
    (T : SimpleGraph V) (hT_sub : ∀ u v, T.Adj u v → G.Adj (val u) (val v))
    {u ρ : V} (hρ : val ρ ∈ ports G B)
    (p : T.Walk u ρ) (hp : p.IsPath) :
    1 ≤ walkK G d η γ val T p := by
  have hd_pos : 0 < d := by linarith
  have hA_gt1 : 1 < A := by
    have : 0 < 4 / γ := by positivity
    linarith
  have hρ_mem := hρ
  rw [ports, mem_filter] at hρ_mem
  rcases hρ_mem with ⟨_, s, hs_ext, hadj_ρs⟩
  have hsB : s ∉ B := by
    rw [extBoundary, mem_filter] at hs_ext; exact hs_ext.2.1
  have hsS : s ∈ S := by
    rw [extBoundary, mem_filter] at hs_ext
    rcases hs_ext with ⟨_, hsB', w, hwB, hadj_sw⟩
    by_contra hns
    rw [blocks, mem_image] at hB
    rcases hB with ⟨v0, _, rfl⟩
    simp only [blockOf, mem_filter, mem_univ, true_and] at hwB
    rcases hwB with ⟨hv0, q, hq⟩
    exact hsB' (mem_filter.mpr ⟨mem_univ _, hv0, q.concat hadj_sw.symm, fun z hz => by
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl <;> [exact hq z hz; exact hns]⟩)
  have hρ_not_hub : (G.degree (val ρ) : ℝ) ≤ deltaBar d η :=
    port_not_hub G hd_pos hα hA_gt1 hS hB hρ
  have hs_not_hub : (G.degree s : ℝ) ≤ deltaBar d η := by
    by_contra hgt
    have hbp := isRBreakpoint_of_mem_S G hS hsS 0 s SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp)
    simp only [SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at hbp
    have hW := vertexWeight_hub_ge G d η A C hd_pos hα (by linarith) (lt_of_not_ge hgt)
    have h1 : 1 ≤ alphaW C d ^ A := Real.one_le_rpow hα.le (by linarith)
    linarith
  let fHom : T →g G := ⟨val, fun h => hT_sub _ _ h⟩
  let pG_rev : G.Walk (val ρ) (val u) := p.reverse.map fHom
  let P : G.Walk s (val u) := SimpleGraph.Walk.cons hadj_ρs.symm pG_rev
  have hp_rev_path : p.reverse.IsPath := hp.reverse
  have hmap_supp : pG_rev.support = p.reverse.support.map val :=
    SimpleGraph.Walk.support_map _ _
  have hpG_path : pG_rev.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hmap_supp]
    exact hp_rev_path.support_nodup.map hval_inj
  have hP_path : P.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hpG_path, fun hmem => ?_⟩
    rw [hmap_supp, List.mem_map] at hmem
    rcases hmem with ⟨x, _, hxs⟩
    exact hsB (hxs ▸ hvalB x)
  have hbp := isRBreakpoint_of_mem_S G hS hsS P.length (val u) P hP_path le_rfl
  let isHub : V → Prop := fun v => deltaBar d η < (G.degree (val v) : ℝ)
  let H_set : Finset V := p.support.toFinset.filter isHub
  let h : ℕ := H_set.card
  let m : ℕ := p.length
  by_cases hh0 : h = 0
  · have hno_hub : ∀ v ∈ p.support, (G.degree (val v) : ℝ) ≤ deltaBar d η := fun v hv => by
      by_contra hgt
      have hv_mem : v ∈ H_set := mem_filter.mpr ⟨List.mem_toFinset.mpr hv, lt_of_not_ge hgt⟩
      have hpos : 0 < h := card_pos.mpr ⟨v, hv_mem⟩
      omega
    have hwalk_ge : ∀ {a b : V} (q : T.Walk a b),
        (∀ v ∈ q.support, (G.degree (val v) : ℝ) ≤ deltaBar d η) → 1 ≤ walkK G d η γ val T q := by
      intro a b q hq
      induction q with
      | nil => simp [walkK]
      | @cons x y z _ q' ih =>
        dsimp only [walkK]
        have hx : (G.degree (val x) : ℝ) ≤ deltaBar d η := hq x (SimpleGraph.Walk.start_mem_support _)
        have hy : (G.degree (val y) : ℝ) ≤ deltaBar d η := hq y (by simp [SimpleGraph.Walk.support_cons, q'.start_mem_support])
        have hK : 1 ≤ edgeK G d η γ val x y := by
          dsimp only [edgeK]; rw [if_pos hx, if_pos hy]
          exact Real.one_le_rpow hd hγ_pos.le
        have ih' := ih (fun v hv => hq v (by simp [SimpleGraph.Walk.support_cons, hv]))
        exact one_le_mul_of_one_le_of_one_le hK ih'
    exact hwalk_ge p hno_hub
  · have hh_pos : 0 < h := Nat.pos_of_ne_zero hh0
    have hprod_P : (P.support.map (vertexWeight G d η A C)).prod =
        vertexWeight G d η A C s * ∏ v ∈ p.support.toFinset, vertexWeight G d η A C (val v) := by
      have hp_rev_nd : p.reverse.support.Nodup := hp_rev_path.support_nodup
      have hmap_P : P.support.map (vertexWeight G d η A C) =
          vertexWeight G d η A C s :: (p.reverse.support.map (fun v => vertexWeight G d η A C (val v))) := by
        dsimp only [P]
        rw [SimpleGraph.Walk.support_cons, List.map_cons, hmap_supp, List.map_map]
        rfl
      rw [hmap_P, List.prod_cons]
      congr 1
      have hto : p.reverse.support.toFinset = p.support.toFinset := by
        ext v; simp [SimpleGraph.Walk.support_reverse]
      rw [← hto]
      exact (List.prod_toFinset _ hp_rev_nd).symm
    have hH_sub : H_set ⊆ p.support.toFinset := filter_subset _ _
    have hnon_card : (p.support.toFinset \ H_set).card = m + 1 - h := by
      have hlen : p.support.toFinset.card = m + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
      rw [card_sdiff_of_subset hH_sub, hlen]
    have hH_le_len : h ≤ m + 1 := by
      calc h = H_set.card := rfl
        _ ≤ p.support.toFinset.card := card_le_card hH_sub
        _ = m + 1 := by rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
    have hα_pos : 0 < alphaW C d := by linarith
    have hWs : vertexWeight G d η A C s = (alphaW C d)⁻¹ := by
      dsimp only [vertexWeight]; rw [if_pos hs_not_hub]
    have hW_non : ∏ v ∈ p.support.toFinset \ H_set, vertexWeight G d η A C (val v) =
        (alphaW C d) ^ (-(m + 1 - h : ℝ)) := by
      have ht : ∀ v ∈ p.support.toFinset \ H_set, vertexWeight G d η A C (val v) = (alphaW C d)⁻¹ := by
        intro v hv
        rw [mem_sdiff, mem_filter] at hv
        have hnot : (G.degree (val v) : ℝ) ≤ deltaBar d η := by
          by_contra hgt; exact hv.2 ⟨hv.1, lt_of_not_ge hgt⟩
        dsimp only [vertexWeight]; rw [if_pos hnot]
      rw [prod_congr rfl ht, prod_const, hnon_card, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hα_pos.le]
      congr 1; push_cast [hH_le_len]; rfl
    have hW_hub : ∏ v ∈ H_set, vertexWeight G d η A C (val v) =
        (alphaW C d) ^ (A * (h : ℝ)) * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) := by
      have ht : ∀ v ∈ H_set, vertexWeight G d η A C (val v) =
          alphaW C d ^ A * ((G.degree (val v) : ℝ) / d) := fun v hv => by
        have hgt : deltaBar d η < (G.degree (val v) : ℝ) := (mem_filter.mp hv).2
        dsimp only [vertexWeight]; rw [if_neg (not_le.mpr hgt)]; ring
      rw [prod_congr rfl ht, prod_mul_distrib, prod_const, ← Real.rpow_natCast,
        ← Real.rpow_mul hα_pos.le]
    have hdeg_gt1 : ∀ v ∈ H_set, 1 < (G.degree (val v) : ℝ) / d := fun v hv => by
      have hgt : deltaBar d η < (G.degree (val v) : ℝ) := (mem_filter.mp hv).2
      have hΔ : d < deltaBar d η := by
        dsimp only [deltaBar]; have := Real.rpow_pos_of_pos hd_pos ((1 : ℝ) / 2 + η); linarith
      exact (one_lt_div hd_pos).mpr (lt_trans hΔ hgt)
    have hprod_deg_ge1 : 1 ≤ ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) :=
      Finset.one_le_prod fun v hv => (hdeg_gt1 v hv).le
    have hbp_eq : (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) *
        ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) ≤ 1 := by
      have h1 : (P.support.map (vertexWeight G d η A C)).prod =
          (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) *
          ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) := by
        rw [hprod_P, ← Finset.prod_sdiff hH_sub, hWs, hW_non, hW_hub]
        have h2 : (alphaW C d)⁻¹ * ((alphaW C d) ^ (-(m + 1 - h : ℝ)) *
            ((alphaW C d) ^ (A * (h : ℝ)) * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d))) =
            ((alphaW C d) ^ (-1 : ℝ) * (alphaW C d) ^ (-(m + 1 - h : ℝ)) * (alphaW C d) ^ (A * (h : ℝ))) *
            ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) := by
          rw [Real.rpow_neg_one]; ring
        rw [h2, ← Real.rpow_add hα_pos, ← Real.rpow_add hα_pos]
        congr 2; ring
      linarith [hbp]
    have hA_hub_bound : (A + 1) * (h : ℝ) ≤ (m : ℝ) + 2 := by
      have hle1 : (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) ≤ 1 := by
        have hpow_pos : 0 < (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) :=
          Real.rpow_pos_of_pos hα_pos _
        nlinarith
      have hexp_le : -(m + 2 - h : ℝ) + A * (h : ℝ) ≤ 0 := by
        by_contra hgt
        have : 1 < (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) :=
          Real.one_lt_rpow hα (lt_of_not_ge hgt)
        linarith
      linarith
    have hprod_deg_le : ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) ≤ alphaW C d ^ ((m : ℝ) + 2) := by
      have hA_nn : 0 ≤ A := by
        have : 0 < 4 / γ + 10 := by positivity
        linarith
      have h1 : alphaW C d ^ (-(m + 2 : ℝ)) * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) ≤ 1 := by
        have hle_exp : -(m + 2 : ℝ) ≤ -(m + 2 - h : ℝ) + A * (h : ℝ) := by
          have : 0 ≤ (h : ℝ) + A * (h : ℝ) := add_nonneg (Nat.cast_nonneg _) (mul_nonneg hA_nn (Nat.cast_nonneg _))
          linarith
        have hpow_le : alphaW C d ^ (-(m + 2 : ℝ)) ≤ alphaW C d ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hα.le hle_exp
        calc alphaW C d ^ (-(m + 2 : ℝ)) * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)
            ≤ alphaW C d ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) :=
              mul_le_mul_of_nonneg_right hpow_le (by linarith)
          _ ≤ 1 := hbp_eq
      rw [Real.rpow_neg hα_pos.le] at h1
      have hpow_pos : 0 < alphaW C d ^ ((m : ℝ) + 2) := Real.rpow_pos_of_pos hα_pos _
      calc ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)
          = alphaW C d ^ ((m : ℝ) + 2) * ((alphaW C d ^ ((m : ℝ) + 2))⁻¹ * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) := by
              field_simp [hpow_pos.ne']
        _ ≤ alphaW C d ^ ((m : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left h1 hpow_pos.le
        _ = alphaW C d ^ ((m : ℝ) + 2) := mul_one _
    let pen₁ : V → ℝ := fun v => if v ∈ H_set then d ^ (-γ - 1 / 2 : ℝ) else 1
    let pen₂ : V → ℝ := fun v =>
      if v ∈ H_set then d ^ (-(3 : ℝ) * γ / 2) * (G.degree (val v) : ℝ) ^ (-(1 : ℝ) / 2) else 1
    have hpen₁_pos : ∀ v, 0 < pen₁ v := fun v => by
      dsimp only [pen₁]; split_ifs; exact Real.rpow_pos_of_pos hd_pos _; exact one_pos
    have hpen₂_pos : ∀ v, 0 < pen₂ v := fun v => by
      dsimp only [pen₂]; split_ifs with hv
      · have hdeg : (0 : ℝ) < G.degree (val v) := by
          have hgt := (mem_filter.mp hv).2
          have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
          linarith
        exact mul_pos (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hdeg _)
      · exact one_pos
    have hpen₁_le1 : ∀ v, pen₁ v ≤ 1 := fun v => by
      dsimp only [pen₁]; split_ifs
      · exact Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)
      · exact le_rfl
    have hwalk_lb : ∀ {a b : V} (q : T.Walk a b),
        q.IsPath → q.support.toFinset ⊆ p.support.toFinset →
        d ^ (γ * (q.length : ℝ)) *
          (∏ v ∈ q.support.toFinset, pen₁ v) * (∏ v ∈ q.support.toFinset, pen₂ v) ≤
          walkK G d η γ val T q * pen₁ a * pen₂ b := by
      intro a b q hq hq_sub
      induction q with
      | @nil a0 => simp [walkK]
      | @cons x y z hadj_xy q' ih =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        have hq'_sub : q'.support.toFinset ⊆ p.support.toFinset := fun v hv =>
          hq_sub (List.mem_toFinset.mpr (by simp [SimpleGraph.Walk.support_cons, List.mem_toFinset.mp hv]))
        have ih' := ih hq.1 hq'_sub
        have hx_notin : x ∉ q'.support.toFinset := fun h => hq.2 (List.mem_toFinset.mp h)
        have hto : (SimpleGraph.Walk.cons hadj_xy q').support.toFinset = insert x q'.support.toFinset := by
          ext v; simp [SimpleGraph.Walk.support_cons]
        have hlen : ((SimpleGraph.Walk.cons hadj_xy q').length : ℝ) = (q'.length : ℝ) + 1 := by simp
        rw [hto, prod_insert hx_notin, prod_insert hx_notin, hlen, mul_add, mul_one,
          Real.rpow_add hd_pos, walkK]
        have hstep : d ^ γ * pen₂ x * pen₁ y ≤ edgeK G d η γ val x y := by
          have hx_iff : x ∈ H_set ↔ ¬ (G.degree (val x) : ℝ) ≤ deltaBar d η := by
            have hx_in : x ∈ p.support.toFinset := hq_sub (by simp)
            simp only [H_set, mem_filter, isHub, not_le]
            exact ⟨fun h => h.2, fun h => ⟨hx_in, h⟩⟩
          have hy_iff : y ∈ H_set ↔ ¬ (G.degree (val y) : ℝ) ≤ deltaBar d η := by
            have hy_in : y ∈ p.support.toFinset := hq'_sub (by simp [q'.start_mem_support])
            simp only [H_set, mem_filter, isHub, not_le]
            exact ⟨fun h => h.2, fun h => ⟨hy_in, h⟩⟩
          dsimp only [pen₂, pen₁, edgeK]
          by_cases hx : (G.degree (val x) : ℝ) ≤ deltaBar d η <;> by_cases hy : (G.degree (val y) : ℝ) ≤ deltaBar d η
          · have hx' : x ∉ H_set := fun h => hx_iff.mp h hx
            have hy' : y ∉ H_set := fun h => hy_iff.mp h hy
            rw [if_neg hx', if_neg hy', if_pos hx, if_pos hy, mul_one, mul_one]
          · have hx' : x ∉ H_set := fun h => hx_iff.mp h hx
            have hy' : y ∈ H_set := hy_iff.mpr hy
            rw [if_neg hx', if_pos hy', if_pos hx, if_neg hy, mul_one, ← Real.rpow_add hd_pos]
            apply le_of_eq; congr 1; ring
          · have hx' : x ∈ H_set := hx_iff.mpr hx
            have hy' : y ∉ H_set := fun h => hy_iff.mp h hy
            rw [if_pos hx', if_neg hy', if_neg hx, mul_one]
            have hdeg_pos : (0 : ℝ) < G.degree (val x) := by
              have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
              linarith [not_le.mp hx]
            rw [Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le hdeg_pos.le,
              ← Real.rpow_mul hd_pos.le, ← mul_assoc, ← Real.rpow_add hd_pos]
            have hexp : γ + -(3 : ℝ) * γ / 2 = γ * (-(1 : ℝ) / 2) := by ring
            rw [hexp]
          · have hx' : x ∈ H_set := hx_iff.mpr hx
            have hy' : y ∈ H_set := hy_iff.mpr hy
            rw [if_pos hx', if_pos hy', if_neg hx]
            have hdeg_pos : (0 : ℝ) < G.degree (val x) := by
              have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
              linarith [not_le.mp hx]
            have hpen_le : d ^ (-γ - 1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)
            calc d ^ γ * (d ^ (-(3 : ℝ) * γ / 2) * (G.degree (val x) : ℝ) ^ (-(1 : ℝ) / 2)) * d ^ (-γ - 1 / 2 : ℝ)
                ≤ d ^ γ * (d ^ (-(3 : ℝ) * γ / 2) * (G.degree (val x) : ℝ) ^ (-(1 : ℝ) / 2)) * 1 :=
                    mul_le_mul_of_nonneg_left hpen_le (by positivity)
              _ = (d ^ γ * (G.degree (val x) : ℝ)) ^ (-(1 : ℝ) / 2) := by
                    rw [mul_one, Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le hdeg_pos.le,
                      ← Real.rpow_mul hd_pos.le, ← mul_assoc, ← Real.rpow_add hd_pos]
                    have hexp : γ + -(3 : ℝ) * γ / 2 = γ * (-(1 : ℝ) / 2) := by ring
                    rw [hexp]
        calc (d ^ (γ * (q'.length : ℝ)) * d ^ γ) * (pen₁ x * ∏ v ∈ q'.support.toFinset, pen₁ v) *
              (pen₂ x * ∏ v ∈ q'.support.toFinset, pen₂ v)
            = (d ^ (γ * (q'.length : ℝ)) * (∏ v ∈ q'.support.toFinset, pen₁ v) *
                (∏ v ∈ q'.support.toFinset, pen₂ v)) * (d ^ γ * pen₂ x) * pen₁ x := by ring
          _ ≤ (walkK G d η γ val T q' * pen₁ y * pen₂ z) * (d ^ γ * pen₂ x) * pen₁ x := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ih' (mul_nonneg (Real.rpow_pos_of_pos hd_pos _).le (hpen₂_pos x).le))
                  (hpen₁_pos x).le
          _ = walkK G d η γ val T q' * (d ^ γ * pen₂ x * pen₁ y) * pen₁ x * pen₂ z := by ring
          _ ≤ walkK G d η γ val T q' * edgeK G d η γ val x y * pen₁ x * pen₂ z := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hstep (walkK_pos G hd_pos val T q').le)
                  (hpen₁_pos x).le) (hpen₂_pos z).le
          _ = edgeK G d η γ val x y * walkK G d η γ val T q' * pen₁ x * pen₂ z := by ring
    have hlb := hwalk_lb p hp Subset.rfl
    have hpen₂_ρ : pen₂ ρ = 1 := by
      have hρ_not : ρ ∉ H_set := fun h => not_lt.mpr hρ_not_hub (mem_filter.mp h).2
      simp [pen₂, hρ_not]
    have hpen₁_split : ∏ v ∈ p.support.toFinset, pen₁ v =
        d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) := by
      rw [← Finset.prod_sdiff hH_sub]
      have hnon1 : ∏ v ∈ p.support.toFinset \ H_set, pen₁ v = 1 :=
        prod_eq_one fun v hv => by simp [pen₁, (mem_sdiff.mp hv).2]
      have hhub1 : ∏ v ∈ H_set, pen₁ v = d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) := by
        have ht : ∀ v ∈ H_set, pen₁ v = d ^ (-γ - 1 / 2 : ℝ) := fun v hv => by simp [pen₁, hv]
        rw [prod_congr rfl ht, prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      rw [hnon1, one_mul, hhub1]
    have hpen₂_split : ∏ v ∈ p.support.toFinset, pen₂ v =
        d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) *
          (∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) ^ (-(1 : ℝ) / 2) := by
      rw [← Finset.prod_sdiff hH_sub]
      have hnon2 : ∏ v ∈ p.support.toFinset \ H_set, pen₂ v = 1 :=
        prod_eq_one fun v hv => by simp [pen₂, (mem_sdiff.mp hv).2]
      have hhub2 : ∏ v ∈ H_set, pen₂ v =
          d ^ ((-(3 : ℝ) * γ / 2) * (h : ℝ)) *
            (∏ v ∈ H_set, (G.degree (val v) : ℝ)) ^ (-(1 : ℝ) / 2) := by
        have ht : ∀ v ∈ H_set, pen₂ v =
            d ^ (-(3 : ℝ) * γ / 2) * (G.degree (val v) : ℝ) ^ (-(1 : ℝ) / 2) :=
          fun v hv => by simp [pen₂, hv]
        rw [prod_congr rfl ht, prod_mul_distrib, prod_const, ← Real.rpow_natCast,
          ← Real.rpow_mul hd_pos.le]
        congr 1
        rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
      have hdeg_split : (∏ v ∈ H_set, (G.degree (val v) : ℝ)) =
          d ^ (h : ℝ) * ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) := by
        have ht : ∀ v ∈ H_set, (G.degree (val v) : ℝ) = d * ((G.degree (val v) : ℝ) / d) :=
          fun v _ => by field_simp [hd_pos.ne']
        rw [prod_congr rfl ht, prod_mul_distrib, prod_const, ← Real.rpow_natCast]
      rw [hnon2, one_mul, hhub2, hdeg_split,
        Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le (by linarith),
        ← Real.rpow_mul hd_pos.le, ← mul_assoc, ← Real.rpow_add hd_pos]
      congr 2; ring
    have hm_ge_2 : 2 ≤ m := by
      have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh_pos
      have hm1 : A + 1 ≤ (m : ℝ) + 2 := by nlinarith only [hh1, hA_hub_bound, hA_gt1]
      have hA_gt9 : (9 : ℝ) ≤ A := by
        have h4g : 0 < 4 / γ := by positivity
        linarith only [hA_ge, h4g]
      have hm_r : (8 : ℝ) ≤ m := by linarith only [hm1, hA_gt9]
      have : 8 ≤ m := by exact_mod_cast hm_r
      omega
    have hα_bd : (∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) ^ (-(1 : ℝ) / 2) ≥
        d ^ (-(γ / 4 : ℝ) * (m : ℝ)) := by
      have hpow_le : ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d) ≤ d ^ ((γ / 4) * ((m : ℝ) + 2)) := by
        calc ∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)
            ≤ alphaW C d ^ ((m : ℝ) + 2) := hprod_deg_le
          _ ≤ (d ^ (γ / 4)) ^ ((m : ℝ) + 2) :=
              Real.rpow_le_rpow hα_pos.le hα_le (by positivity)
          _ = d ^ ((γ / 4) * ((m : ℝ) + 2)) := (Real.rpow_mul hd_pos.le _ _).symm
      have hm_le : (m : ℝ) + 2 ≤ 2 * (m : ℝ) := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge_2
        linarith only [this]
      have hpow_le2 : d ^ ((γ / 4) * ((m : ℝ) + 2)) ≤ d ^ ((γ / 2) * (m : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hd ?_
        nlinarith only [hm_le, hγ_pos]
      have hinv : (d ^ ((γ / 2) * (m : ℝ))) ^ (-(1 : ℝ) / 2) ≤
          (∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (le_trans hpow_le hpow_le2) (by norm_num)
      rw [← Real.rpow_mul hd_pos.le] at hinv
      calc d ^ (-(γ / 4 : ℝ) * (m : ℝ))
          = d ^ ((γ / 2) * (m : ℝ) * (-(1 : ℝ) / 2)) := by congr 1; ring
        _ ≤ (∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) ^ (-(1 : ℝ) / 2) := hinv
    have hRHS_le : walkK G d η γ val T p * pen₁ u * pen₂ ρ ≤ walkK G d η γ val T p := by
      rw [hpen₂_ρ, mul_one]
      exact mul_le_of_le_one_right (walkK_pos G hd_pos val T p).le (hpen₁_le1 u)
    have hLHS_ge1 : 1 ≤ d ^ (γ * (m : ℝ)) * (∏ v ∈ p.support.toFinset, pen₁ v) *
        (∏ v ∈ p.support.toFinset, pen₂ v) := by
      rw [hpen₁_split, hpen₂_split]
      have hmul1 : d ^ (γ * (m : ℝ) + (-γ - 1 / 2 : ℝ) * (h : ℝ) +
              (-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ) - (γ / 4 : ℝ) * (m : ℝ)) ≤
            d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) *
                (∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) ^ (-(1 : ℝ) / 2)) := by
        have hmul0 : d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) * d ^ (-(γ / 4 : ℝ) * (m : ℝ))) ≤
            d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) *
                (∏ v ∈ H_set, ((G.degree (val v) : ℝ) / d)) ^ (-(1 : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_bd
            (Real.rpow_pos_of_pos hd_pos _).le) (mul_nonneg (Real.rpow_pos_of_pos hd_pos _).le
              (Real.rpow_pos_of_pos hd_pos _).le)
        have hcomb : d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) * d ^ (-(γ / 4 : ℝ) * (m : ℝ))) =
            d ^ (γ * (m : ℝ) + (-γ - 1 / 2 : ℝ) * (h : ℝ) +
              (-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ) - (γ / 4 : ℝ) * (m : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
          congr 1; ring
        rw [← hcomb]
        exact hmul0
      have hexp_ge0 : 0 ≤ γ * (m : ℝ) + (-γ - 1 / 2 : ℝ) * (h : ℝ) +
          (-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ) - (γ / 4 : ℝ) * (m : ℝ) := by
        have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge_2
        have hcoef : (1 + 5 * γ / 2) * (h : ℝ) ≤ (γ / 2) * (m : ℝ) := by
          have hA_mul : (4 / γ + 10) * γ ≤ (A + 1) * γ := mul_le_mul_of_nonneg_right hA_ge hγ_pos.le
          have h4 : 4 + 10 * γ = (4 / γ + 10) * γ := by field_simp [hγ_pos.ne']
          have h1' : (1 + 5 * γ / 2) * ((m : ℝ) + 2) ≤ (γ / 2) * (A + 1) * (m : ℝ) := by
            nlinarith only [hA_mul, h4, hm_r, hγ_pos]
          have h2' : (1 + 5 * γ / 2) * ((A + 1) * (h : ℝ)) ≤ (1 + 5 * γ / 2) * ((m : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hA_hub_bound (by positivity)
          have hA_pos : 0 < A + 1 := by linarith only [hA_gt1]
          nlinarith only [h1', h2', hA_pos]
        have hγm_nn : 0 ≤ γ * (m : ℝ) := mul_nonneg hγ_pos.le (by linarith only [hm_r])
        linarith only [hcoef, hγm_nn]
      exact le_trans (Real.one_le_rpow hd hexp_ge0) hmul1
    linarith only [hlb, hRHS_le, hLHS_ge1]

private lemma lemma_tree_edgeK_step {n : ℕ} (G : SimpleGraph (Fin n))
    {V : Type*} [Fintype V] [DecidableEq V] (val : V → Fin n) (hval_inj : Function.Injective val)
    (T : SimpleGraph V)
    (hT_sub : ∀ u v, T.Adj u v → G.Adj (val u) (val v))
    (d η γ ε a : ℝ) (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (M : V → ℝ)
    (hM_eq : ∀ v, M v = if (G.degree (val v) : ℝ) ≤ deltaBar d η then a⁻¹ else 1)
    (hM_nn : ∀ v, 0 ≤ M v)
    (u : V) (ch' : Finset V) (hch'_sub : ch' ⊆ T.neighborFinset u) :
    ∑ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 ≤ (Real.sqrt (92 * d ^ (-γ))) ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have ha_pos : 0 < a := by linarith
  rw [Real.sq_sqrt (by positivity)]
  have hT_deg : T.degree u ≤ G.degree (val u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn val (fun w hw => ?_) (fun _ _ _ _ h => hval_inj h)
    rw [mem_coe, SimpleGraph.mem_neighborFinset] at hw
    exact (SimpleGraph.mem_neighborFinset ..).mpr (hT_sub _ _ hw)
  have hch_deg : ch'.card ≤ G.degree (val u) := by
    have h1 : ch'.card ≤ (T.neighborFinset u).card := card_le_card hch'_sub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact le_trans h1 hT_deg
  by_cases hu_hub : (G.degree (val u) : ℝ) ≤ deltaBar d η
  · have hch_card : (ch'.card : ℝ) ≤ 2 * d := by
      have h3 : deltaBar d η ≤ 2 * d := by
        dsimp only [deltaBar]
        have hle_exp : (1 : ℝ) / 2 + η ≤ 1 := by linarith
        have hle1 : d ^ ((1 : ℝ) / 2 + η) ≤ d := by
          calc d ^ ((1 : ℝ) / 2 + η) ≤ d ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hle_exp
            _ = d := Real.rpow_one d
        linarith
      have : (ch'.card : ℝ) ≤ (G.degree (val u) : ℝ) := by exact_mod_cast hch_deg
      linarith
    have hterm_bd : ∀ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 ≤ 46 * d ^ (-γ - 1) := by
      intro c _
      have ha_inv_half : a⁻¹ ≤ 1 / 2 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by linarith)
      have hMu_eq : M u = a⁻¹ := by rw [hM_eq u, if_pos hu_hub]
      have hMu_le : M u ≤ 1 / 2 := hMu_eq ▸ ha_inv_half
      dsimp only [edgeK]
      rw [if_pos hu_hub]
      by_cases hc_hub : (G.degree (val c) : ℝ) ≤ deltaBar d η
      · have hMc_eq : M c = a⁻¹ := by rw [hM_eq c, if_pos hc_hub]
        have hMc_le : M c ≤ 1 / 2 := hMc_eq ▸ ha_inv_half
        rw [if_pos hc_hub, mul_pow, edgeTheta_sq_ge M hM_nn u c, if_pos hMu_le, if_pos hMc_le,
          hMu_eq, hMc_eq]
        have hK2 : (d ^ γ) ^ 2 = d ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num; linarith
        have hda_pos : 0 < d ^ ((1 : ℝ) / 2 + ε) := Real.rpow_pos_of_pos hd_pos _
        have hpow_sum : (d ^ ((1 : ℝ) / 2 + ε)) ^ 2 = d ^ (1 + 2 * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num; ring
        have hinv_le : a⁻¹ * a⁻¹ ≤ 4 * d ^ (-1 - 2 * ε) := by
          have h1_le : a⁻¹ ≤ 2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹ := by
            have h1' : (2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹)⁻¹ = d ^ ((1 : ℝ) / 2 + ε) / 2 := by
              field_simp [hda_pos.ne']
            exact (inv_le_comm₀ ha_pos (by positivity)).mpr (by rw [h1']; exact ha_half)
          have hsq1 : a⁻¹ * a⁻¹ ≤ (2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹) * (2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹) :=
            mul_self_le_mul_self (inv_nonneg.mpr ha_pos.le) h1_le
          have h2 : (2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹) * (2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹) =
              4 * ((d ^ ((1 : ℝ) / 2 + ε)) ^ 2)⁻¹ := by ring
          rw [h2, hpow_sum, ← Real.rpow_neg hd_pos.le, show -(1 + 2 * ε) = -1 - 2 * ε by ring] at hsq1
          exact hsq1
        have hexp_le : d ^ (-1 - ε) ≤ d ^ (-γ - 1) := by
          refine Real.rpow_le_rpow_of_exponent_le hd1 ?_; linarith
        calc (d ^ γ) ^ 2 * (9 * a⁻¹ * a⁻¹)
            ≤ d ^ ε * (9 * (4 * d ^ (-1 - 2 * ε))) := by
                rw [hK2]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hd_pos _).le
          _ = 36 * (d ^ ε * d ^ (-1 - 2 * ε)) := by ring
          _ = 36 * d ^ (-1 - ε) := by rw [← Real.rpow_add hd_pos]; congr 2; ring
          _ ≤ 36 * d ^ (-γ - 1) := by linarith [Real.rpow_pos_of_pos hd_pos (-1 - ε)]
          _ ≤ 46 * d ^ (-γ - 1) := by linarith [Real.rpow_pos_of_pos hd_pos (-γ - 1)]
      · have hMc_eq : M c = 1 := by rw [hM_eq c, if_neg hc_hub]
        have hMc_gt : ¬ M c ≤ 1 / 2 := by rw [hMc_eq]; norm_num
        rw [if_neg hc_hub, mul_pow, edgeTheta_sq_ge M hM_nn u c, if_pos hMu_le, if_neg hMc_gt,
          hMu_eq]
        have hK2 : (d ^ (-(1 : ℝ) / 2)) ^ 2 = d ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num
        have hda_pos : 0 < d ^ ((1 : ℝ) / 2 + ε) := Real.rpow_pos_of_pos hd_pos _
        have hinv_le : a⁻¹ ≤ 2 * d ^ (-(1 : ℝ) / 2 - ε) := by
          rw [show (-(1 : ℝ) / 2 - ε : ℝ) = -((1 : ℝ) / 2 + ε) by ring, Real.rpow_neg hd_pos.le]
          have h1 : (2 * (d ^ ((1 : ℝ) / 2 + ε))⁻¹)⁻¹ = d ^ ((1 : ℝ) / 2 + ε) / 2 := by
            field_simp [hda_pos.ne']
          exact (inv_le_comm₀ ha_pos (by positivity)).mpr (by rw [h1]; exact ha_half)
        have hexp_le : d ^ (-(3 : ℝ) / 2 - ε) ≤ d ^ (-γ - 1) := by
          refine Real.rpow_le_rpow_of_exponent_le hd1 ?_; linarith
        calc (d ^ (-(1 : ℝ) / 2)) ^ 2 * (5 * a⁻¹)
            ≤ d ^ (-1 : ℝ) * (5 * (2 * d ^ (-(1 : ℝ) / 2 - ε))) := by
                rw [hK2]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hd_pos _).le
          _ = 10 * (d ^ (-1 : ℝ) * d ^ (-(1 : ℝ) / 2 - ε)) := by ring
          _ = 10 * d ^ (-(3 : ℝ) / 2 - ε) := by rw [← Real.rpow_add hd_pos]; congr 2; ring
          _ ≤ 10 * d ^ (-γ - 1) := by linarith [Real.rpow_pos_of_pos hd_pos (-(3 : ℝ) / 2 - ε)]
          _ ≤ 46 * d ^ (-γ - 1) := by linarith [Real.rpow_pos_of_pos hd_pos (-γ - 1)]
    calc ∑ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2
        ≤ ∑ _c ∈ ch', (46 * d ^ (-γ - 1)) := sum_le_sum hterm_bd
      _ = (ch'.card : ℝ) * (46 * d ^ (-γ - 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * d) * (46 * d ^ (-γ - 1)) := mul_le_mul_of_nonneg_right hch_card (by positivity)
      _ = 92 * (d ^ (1 : ℝ) * d ^ (-γ - 1)) := by rw [Real.rpow_one]; ring
      _ = 92 * d ^ (-γ) := by rw [← Real.rpow_add hd_pos]; congr 2; ring
  · have hch_card : (ch'.card : ℝ) ≤ (G.degree (val u) : ℝ) := by exact_mod_cast hch_deg
    have hdeg_pos : (0 : ℝ) < G.degree (val u) := by
      have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
      linarith [not_le.mp hu_hub]
    have hterm_bd : ∀ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 ≤
        (d ^ γ * (G.degree (val u) : ℝ))⁻¹ := by
      intro c _
      have hMu_eq : M u = 1 := by rw [hM_eq u, if_neg hu_hub]
      have hMu_gt : ¬ M u ≤ 1 / 2 := by rw [hMu_eq]; norm_num
      have htheta_sq : (edgeTheta M u c) ^ 2 ≤ 1 := by
        rw [edgeTheta_sq_ge M hM_nn u c, if_neg hMu_gt]
        by_cases hc_hub : (G.degree (val c) : ℝ) ≤ deltaBar d η
        · have hMc_eq : M c = a⁻¹ := by rw [hM_eq c, if_pos hc_hub]
          have ha_inv_half : a⁻¹ ≤ 1 / 2 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by linarith)
          have hMc_le : M c ≤ 1 / 2 := hMc_eq ▸ ha_inv_half
          rw [if_pos hMc_le, hMc_eq]
          have : a⁻¹ ≤ 1 / 8 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by norm_num; exact ha_ge_8)
          linarith
        · have hMc_eq : M c = 1 := by rw [hM_eq c, if_neg hc_hub]
          have hMc_gt : ¬ M c ≤ 1 / 2 := by rw [hMc_eq]; norm_num
          rw [if_neg hMc_gt]
      have hK2 : (edgeK G d η γ val u c) ^ 2 = (d ^ γ * (G.degree (val u) : ℝ))⁻¹ := by
        dsimp only [edgeK]; rw [if_neg hu_hub]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [mul_pow, hK2]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) htheta_sq
    calc ∑ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2
        ≤ ∑ _c ∈ ch', (d ^ γ * (G.degree (val u) : ℝ))⁻¹ := sum_le_sum hterm_bd
      _ = (ch'.card : ℝ) * (d ^ γ * (G.degree (val u) : ℝ))⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (G.degree (val u) : ℝ) * (d ^ γ * (G.degree (val u) : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hch_card (inv_nonneg.mpr (by positivity))
      _ = d ^ (-γ) := by
          rw [Real.rpow_neg hd_pos.le, mul_inv_rev]; field_simp [(Real.rpow_pos_of_pos hd_pos γ).ne', hdeg_pos.ne']
      _ ≤ 92 * d ^ (-γ) := by linarith [Real.rpow_pos_of_pos hd_pos (-γ)]

private lemma lemma_tree_lam_step {n : ℕ} (G : SimpleGraph (Fin n))
    {V : Type*} [Fintype V] [DecidableEq V] (val : V → Fin n) (hval_inj : Function.Injective val)
    (T : SimpleGraph V) (hT : T.IsTree)
    (hT_sub : ∀ u v, T.Adj u v → G.Adj (val u) (val v))
    (d η γ ε a : ℝ) (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (r : V) (P : Finset V)
    (M : V → ℝ)
    (hM_eq : ∀ v, M v = if (G.degree (val v) : ℝ) ≤ deltaBar d η then a⁻¹ else 1)
    (hM_nn : ∀ v, 0 ≤ M v)
    (lam : V → ℝ)
    (hlam_ge : ∀ v, 1 ≤ lam v)
    (hlam_eq : ∀ u : V, ∀ h : (P.filter (fun ρ => ρ ∈ descTree T hT r u)).Nonempty,
      lam u = ((P.filter (fun ρ => ρ ∈ descTree T hT r u)).image
        (fun ρ => walkK G d η γ val T (treePath T hT u ρ))).min' (h.image _))
    (u : V) :
    ∑ c ∈ (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
      (lam u * edgeTheta M u c / lam c) ^ 2 ≤ (Real.sqrt (92 * d ^ (-γ))) ^ 2 := by
  let ch' := (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c)
  have hterm_K : ∀ c ∈ ch', (lam u * edgeTheta M u c / lam c) ^ 2 ≤
      (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 := by
    intro c hc
    rw [mem_filter] at hc
    rcases hc.2 with ⟨ρ, hρP, hρc⟩
    have hne_c : (P.filter (fun ρ' => ρ' ∈ descTree T hT r c)).Nonempty :=
      ⟨ρ, mem_filter.mpr ⟨hρP, hρc⟩⟩
    have hmin_c := Finset.min'_mem ((P.filter (fun ρ' => ρ' ∈ descTree T hT r c)).image
      (fun ρ' => walkK G d η γ val T (treePath T hT c ρ'))) (hne_c.image _)
    rw [mem_image] at hmin_c
    rcases hmin_c with ⟨ρc, hρc_mem, hρc_eq⟩
    have hlam_c_eq : lam c = walkK G d η γ val T (treePath T hT c ρc) := by
      rw [hlam_eq c hne_c, ← hρc_eq]
    rw [mem_filter] at hρc_mem
    have hsub_u : descTree T hT r c ⊆ (descTree T hT r u).erase u := by
      rw [← (descTree_children_partition T hT r u).2]
      exact subset_biUnion_of_mem (descTree T hT r) hc.1
    have hne_u : (P.filter (fun ρ' => ρ' ∈ descTree T hT r u)).Nonempty :=
      ⟨ρc, mem_filter.mpr ⟨hρc_mem.1, (mem_erase.mp (hsub_u hρc_mem.2)).2⟩⟩
    have hlam_u_le : lam u ≤ walkK G d η γ val T (treePath T hT u ρc) := by
      rw [hlam_eq u hne_u]
      exact Finset.min'_le _ _ (mem_image.mpr ⟨ρc, mem_filter.mpr ⟨hρc_mem.1,
        (mem_erase.mp (hsub_u hρc_mem.2)).2⟩, rfl⟩)
    have huc_walk : walkK G d η γ val T (treePath T hT u ρc) =
        edgeK G d η γ val u c * walkK G d η γ val T (treePath T hT c ρc) := by
      have hadj : T.Adj u c := (SimpleGraph.mem_neighborFinset ..).mp (mem_filter.mp hc.1).1
      have hc_sub := (treePath_dropUntil_isPath T hT r c ρc hρc_mem.2).2
      have hu_notin : u ∉ (treePath T hT c ρc).support := fun hmem =>
        (mem_erase.mp (hsub_u (hc_sub u hmem))).1 rfl
      let q : T.Walk u ρc := SimpleGraph.Walk.cons hadj (treePath T hT c ρc)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT c ρc, hu_notin⟩
      rw [← treePath_eq_of_isPath T hT q hq_path]
      rfl
    have hlam_ratio : lam u / lam c ≤ edgeK G d η γ val u c := by
      have hlc_pos : 0 < lam c := by linarith [hlam_ge c]
      rw [div_le_iff₀ hlc_pos, hlam_c_eq, ← huc_walk]
      exact hlam_u_le
    have hprod_le : 0 ≤ lam u * edgeTheta M u c / lam c :=
      div_nonneg (mul_nonneg (by linarith [hlam_ge u]) (edgeTheta_nonneg M u c)) (by linarith [hlam_ge c])
    have hle_rhs : lam u * edgeTheta M u c / lam c ≤ edgeK G d η γ val u c * edgeTheta M u c := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hlam_ratio (edgeTheta_nonneg M u c)
    rw [sq, sq]; exact mul_self_le_mul_self hprod_le hle_rhs
  have hch_sub : ch' ⊆ T.neighborFinset u :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  exact le_trans (sum_le_sum hterm_K)
    (lemma_tree_edgeK_step G val hval_inj T hT_sub d η γ ε a hd1 hη_le hε hγ_pos ha_half ha_ge_8
      M hM_eq hM_nn u ch' hch_sub)

private lemma nuExp_tree_cov_of_sub {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    {d η A C D ε γ δ : ℝ} {S : Finset (Fin n)}
    (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (hα : 1 < alphaW C d) (hα_le : alphaW C d ≤ d ^ (γ / 4))
    (hA_ge : 4 / γ + 10 ≤ A + 1) (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S)
    {V : Type*} [Fintype V] [DecidableEq V] (val : V → Fin n)
    (hval_inj : Function.Injective val) (hvalB : ∀ v, val v ∈ B)
    (T : SimpleGraph V) (hT : T.IsTree) (hT_sub : ∀ u v, T.Adj u v → G.Adj (val u) (val v))
    (L : V → Finset (Fin q)) (hfeas_T : ∃ τ, IsProperOn T L univ τ)
    {a : ℝ} (ha_pos : 0 < a) (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (hL_deg : ∀ u v : V, T.Adj u v → (G.degree (val u) : ℝ) ≤ deltaBar d η →
      a ≤ ((L u).card : ℝ) - (((T.neighborFinset u).erase v).card : ℝ))
    (hδ_th : 4 * Real.sqrt (92 * d ^ (-γ)) + 4 * (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ δ)
    (hΘ_le : (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ 1 / 4)
    (P : Finset V) (hP_sub : ∀ ρ ∈ P, val ρ ∈ ports G B)
    (g : V → Fin q → ℝ) :
    let g_cent : V → Fin q → ℝ := fun v c => g v c - nuExp T L (fun τ => g v (τ v))
    nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) ≤
      (1 + δ) * ∑ v ∈ P, nuExp T L (fun τ => g_cent v (τ v) ^ 2) := by
  intro g_cent
  have hd_pos : 0 < d := by linarith
  by_cases hP_ne : P.Nonempty
  · obtain ⟨r, hr⟩ := hP_ne
    let M : V → ℝ := fun v => if (G.degree (val v) : ℝ) ≤ deltaBar d η then a⁻¹ else 1
    have hM_nn : ∀ v, 0 ≤ M v := fun v => by
      dsimp only [M]; split_ifs; exact inv_nonneg.mpr ha_pos.le; exact zero_le_one
    have hM_bd : ∀ u v, T.Adj u v → ∀ c, tildePi T hT L u v c ≤ M u := by
      intro u v hadj c
      dsimp only [M]
      split_ifs with hdeg
      · exact tildePi_le_inv_a T hT L hfeas_T hadj ha_pos (hL_deg u v hadj hdeg) c
      · rw [← tildePi_sum_one T hT L hfeas_T u v]
        exact single_le_sum (fun x _ => tildePi_nonneg T hT L u v x) (mem_univ c)
    let lam : V → ℝ := fun u =>
      if h : (P.filter (fun ρ => ρ ∈ descTree T hT r u)).Nonempty then
        ((P.filter (fun ρ => ρ ∈ descTree T hT r u)).image
          (fun ρ => walkK G d η γ val T (treePath T hT u ρ))).min' (h.image _)
      else 1
    have hlam_ge : ∀ u, 1 ≤ lam u := fun u => by
      dsimp only [lam]; split_ifs with h
      · rw [Finset.le_min'_iff]
        intro val_k hval; rw [mem_image] at hval; rcases hval with ⟨ρ, hρ, rfl⟩
        rw [mem_filter] at hρ
        exact walkK_ge_one_of_breakpoint G hd1 hα hα_le hγ_pos hA_ge hS hB val hval_inj hvalB T hT_sub (hP_sub ρ hρ.1)
          (treePath T hT u ρ) (treePath_isPath T hT u ρ)
      · exact le_rfl
    have hlam_port : ∀ ρ ∈ P, lam ρ = 1 := fun ρ hρ => by
      have hne : (P.filter (fun ρ' => ρ' ∈ descTree T hT r ρ)).Nonempty :=
        ⟨ρ, mem_filter.mpr ⟨hρ, mem_descTree_self T hT r ρ⟩⟩
      have hle1 : lam ρ ≤ 1 := by
        dsimp only [lam]; rw [dif_pos hne]
        refine Finset.min'_le _ _ (mem_image.mpr ⟨ρ, mem_filter.mpr ⟨hρ, mem_descTree_self T hT r ρ⟩, ?_⟩)
        have hnil : treePath T hT ρ ρ = SimpleGraph.Walk.nil :=
          (treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hnil, walkK]
      exact le_antisymm hle1 (hlam_ge ρ)
    let Θ : ℝ := Real.sqrt (92 * d ^ (-γ))
    have hΘ_nn : 0 ≤ Θ := Real.sqrt_nonneg _
    have hlam_step : ∀ u : V, (∃ ρ ∈ P, ρ ∈ descTree T hT r u) →
        ∑ c ∈ (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
          (lam u * edgeTheta M u c / lam c) ^ 2 ≤ Θ ^ 2 := fun u _ =>
      lemma_tree_lam_step G val hval_inj T hT hT_sub d η γ ε a hd1 hη_le hε hγ_pos ha_half ha_ge_8 r P M
        (fun _ => rfl) hM_nn lam hlam_ge (fun v hv => by dsimp only [lam]; exact dif_pos hv) u
    let x_vec : V → ℝ := fun v =>
      if v ∈ P then Real.sqrt (nuExp T L (fun τ => g_cent v (τ v) ^ 2)) else 0
    have hx_nn : ∀ v, 0 ≤ x_vec v := fun v => by
      dsimp only [x_vec]; split_ifs; exact Real.sqrt_nonneg _; exact le_rfl
    have hx_supp : ∀ v, v ∉ P → x_vec v = 0 := fun v hv => by dsimp only [x_vec]; rw [if_neg hv]
    have hg_cent0 : ∀ v, nuExp T L (fun τ => g_cent v (τ v)) = 0 := fun v => by
      dsimp only [g_cent, nuExp]
      have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas_T univ
      have hcard_eq : (Fintype.card {τ : V → Fin q // IsProperOn T L univ τ} : ℝ) =
          (zTot T L univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard_eq]
      field_simp [hz_pos.ne']; ring
    have hcov_pair : ∀ u v, u ∈ P → v ∈ P → u ≠ v →
        nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) ≤
          x_vec u * x_vec v * walkTheta M (treePath T hT u v) := fun u v huP hvP _ => by
      have h1 := nuExp_path_cov T hT L hfeas_T M hM_nn hM_bd (treePath T hT u v)
        (treePath_isPath T hT u v) (g_cent u) (g_cent v) (hg_cent0 u) (hg_cent0 v)
      have h2 := le_trans (le_abs_self _) h1
      dsimp only [x_vec]; rw [if_pos huP, if_pos hvP]
      linarith
    have hsum_x : ∑ v : V, x_vec v ^ 2 = ∑ v ∈ P, nuExp T L (fun τ => g_cent v (τ v) ^ 2) := by
      have h1 : ∑ v ∈ P, x_vec v ^ 2 = ∑ v ∈ P, nuExp T L (fun τ => g_cent v (τ v) ^ 2) :=
        sum_congr rfl fun v hv => by
          dsimp only [x_vec]; rw [if_pos hv, Real.sq_sqrt (nuExp_nonneg T L fun _ => sq_nonneg _)]
      rw [← h1]
      have hrest : ∑ v ∈ univ.filter (fun v => v ∉ P), x_vec v ^ 2 = 0 :=
        sum_eq_zero fun v hv => by dsimp only [x_vec]; rw [if_neg (mem_filter.mp hv).2, zero_pow two_ne_zero]
      have hsplit := sum_filter_add_sum_filter_not univ (fun v : V => v ∈ P) (fun v => x_vec v ^ 2)
      have hP_eq : univ.filter (fun v : V => v ∈ P) = P := by ext v; simp
      rw [hP_eq, hrest, add_zero] at hsplit
      exact hsplit.symm
    have hexpand_sq : nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) ≤
        ∑ v : V, x_vec v ^ 2 +
        ∑ u : V, ∑ v : V,
          if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
      have hsq : ∀ τ : V → Fin q, (∑ v ∈ P, g_cent v (τ v)) ^ 2 =
          ∑ u ∈ P, ∑ v ∈ P, g_cent u (τ u) * g_cent v (τ v) := fun τ => by
        rw [sq, sum_mul]; refine sum_congr rfl fun u _ => mul_sum ..
      have hnu_eq : nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) =
          ∑ u ∈ P, ∑ v ∈ P, nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) := by
        dsimp only [nuExp]; simp_rw [hsq]; rw [sum_comm]
        have hswap2 : (∑ u ∈ P, ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ},
              ∑ v ∈ P, g_cent u (τ.1 u) * g_cent v (τ.1 v)) =
            ∑ u ∈ P, ∑ v ∈ P, ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ},
              g_cent u (τ.1 u) * g_cent v (τ.1 v) := sum_congr rfl fun u _ => sum_comm
        rw [hswap2, sum_div]
        refine sum_congr rfl fun u _ => sum_div ..
      have hsplit_P : ∀ u ∈ P, ∑ v ∈ P, nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) =
          nuExp T L (fun τ => g_cent u (τ u) ^ 2) +
          ∑ v ∈ P, if u ≠ v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0 := fun u hu => by
        have hd : nuExp T L (fun τ => g_cent u (τ u) ^ 2) =
            ∑ v ∈ P, if u = v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0 := by
          symm
          refine (Finset.sum_eq_single u (fun v _ hne => if_neg hne.symm) (fun hn => False.elim (hn hu))).trans ?_
          rw [if_pos rfl]
          dsimp only [nuExp]; congr 1; refine sum_congr rfl fun τ _ => by ring
        rw [hd, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases huv : u = v <;> simp [huv]
      have hdiag_eq : ∑ u ∈ P, nuExp T L (fun τ => g_cent u (τ u) ^ 2) = ∑ v : V, x_vec v ^ 2 :=
        hsum_x.symm
      have hoff_le : ∑ u ∈ P, ∑ v ∈ P, (if u ≠ v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0) ≤
          ∑ u : V, ∑ v : V,
            if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
        have h1 : ∑ u ∈ P, ∑ v ∈ P, (if u ≠ v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0) ≤
            ∑ u ∈ P, ∑ v ∈ P, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
          refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
          split_ifs with huv
          · exact hcov_pair u v hu hv huv
          · exact le_rfl
        have h2 : ∑ u ∈ P, ∑ v ∈ P, (if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0) ≤
            ∑ u : V, ∑ v : V,
              if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 :=
          le_trans (sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ P)
            (fun v _ _ => by split_ifs; exact mul_nonneg (mul_nonneg (hx_nn u) (hx_nn v)) (walkTheta_nonneg M _); rfl))
            (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun u _ _ =>
              sum_nonneg fun v _ => by split_ifs; exact mul_nonneg (mul_nonneg (hx_nn u) (hx_nn v)) (walkTheta_nonneg M _); rfl))
        exact le_trans h1 h2
      rw [hnu_eq, sum_congr rfl hsplit_P, sum_add_distrib, hdiag_eq]
      exact add_le_add le_rfl hoff_le
    have hlca := tree_lca_quadratic_bound T hT M r P x_vec hx_nn hx_supp lam hlam_ge hlam_port
      hΘ_nn hΘ_le hlam_step
    have hsum_nn : 0 ≤ ∑ v : V, x_vec v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
    rw [← hsum_x]
    calc nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2)
        ≤ ∑ v, x_vec v ^ 2 + ∑ u, ∑ v, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 :=
            hexpand_sq
      _ ≤ ∑ v, x_vec v ^ 2 + (4 * Θ + 4 * Θ ^ 2) * ∑ v, x_vec v ^ 2 := add_le_add le_rfl hlca
      _ = (1 + (4 * Θ + 4 * Θ ^ 2)) * ∑ v, x_vec v ^ 2 := by ring
      _ ≤ (1 + δ) * ∑ v, x_vec v ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hδ_th]) hsum_nn
  · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hP_ne
    simp [hPe, nuExp]


-- Step 10: Cut-splitting, general cavity bound, bridge-path covariance, and root branching sum
private noncomputable def piSub {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q)) (U : Finset V) (u : V) (c : Fin q) : ℝ :=
  (zCard H L U u c : ℝ) / (zTot H L U : ℝ)

private lemma piSub_nonneg {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q)) (U : Finset V) (u : V) (c : Fin q) :
    0 ≤ piSub H L U u c := by
  dsimp only [piSub]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma piSub_sum_one {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn H L univ τ) (U : Finset V) (u : V) :
    ∑ c : Fin q, piSub H L U u c = 1 := by
  dsimp only [piSub]
  rw [← sum_div, ← Nat.cast_sum, ← zTot_eq_sum_zCard H L U u]
  have hpos : (0 : ℝ) < zTot H L U := by exact_mod_cast zTot_pos_of_univ H L hfeas U
  exact div_self hpos.ne'

private lemma piSub_le_inv_a {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn H L univ τ) (U : Finset V) {u : V} (hu : u ∈ U)
    {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ ((L u).card : ℝ) - (((H.neighborFinset u).filter (· ∈ U)).card : ℝ))
    (c : Fin q) :
    piSub H L U u c ≤ a⁻¹ := by
  let Ω := {τ : V → Fin q // IsProperOn H L U τ}
  let Ω₀ := {τ₀ : V → Fin q // IsProperOn H L (U.erase u) τ₀}
  let proj : Ω → Ω₀ := fun x =>
    ⟨fun w => if w ∈ U.erase u then x.1 w else 0,
     ⟨fun w hw => by simp only [hw, ↓reduceIte]; exact x.2.1 w (mem_erase.mp hw).2,
      fun w hw y hy hadj => by
        simp only [hw, hy, ↓reduceIte]
        exact x.2.2.1 w (mem_erase.mp hw).2 y (mem_erase.mp hy).2 hadj,
      fun w hw => by simp only [hw, ↓reduceIte]⟩⟩
  let Avail : Ω₀ → Finset (Fin q) := fun τ₀ =>
    (L u).filter (fun c' => ∀ w ∈ U.erase u, H.Adj u w → τ₀.1 w ≠ c')
  have hAvail_ge : ∀ τ₀ : Ω₀, a ≤ ((Avail τ₀).card : ℝ) := fun τ₀ => by
    let N_U := (H.neighborFinset u).filter (· ∈ U)
    have hsub : (L u \ Avail τ₀) ⊆ N_U.image τ₀.1 := by
      intro c' hc'
      rw [mem_sdiff, mem_filter] at hc'
      have hnot : ¬ ∀ w ∈ U.erase u, H.Adj u w → τ₀.1 w ≠ c' := fun h => hc'.2 ⟨hc'.1, h⟩
      push Not at hnot
      rcases hnot with ⟨w, hw_er, hadj, htc⟩
      rw [mem_image]
      refine ⟨w, mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj, (mem_erase.mp hw_er).2⟩, htc⟩
    have hcard_le : (L u \ Avail τ₀).card ≤ N_U.card :=
      le_trans (card_le_card hsub) card_image_le
    have hsplit : (Avail τ₀).card + (L u \ Avail τ₀).card = (L u).card := by
      rw [add_comm]
      exact card_sdiff_add_card_eq_card (filter_subset _ _)
    have h1 : ((Avail τ₀).card : ℝ) + ((L u \ Avail τ₀).card : ℝ) = (L u).card := by exact_mod_cast hsplit
    have h2 : ((L u \ Avail τ₀).card : ℝ) ≤ (N_U.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  let toF : Ω → Σ τ₀ : Ω₀, Avail τ₀ := fun x =>
    ⟨proj x, ⟨x.1 u, mem_filter.mpr ⟨x.2.1 u hu, fun w hw hadj => by
      have h1 : (proj x).1 w = x.1 w := by simp [proj, hw]
      rw [h1]
      exact x.2.2.1 w (mem_erase.mp hw).2 u hu hadj.symm⟩⟩⟩
  let invF : (Σ τ₀ : Ω₀, Avail τ₀) → Ω := fun ⟨τ₀, c'⟩ =>
    ⟨fun x => if x = u then c'.1 else τ₀.1 x,
     ⟨fun x hx => by
        by_cases hxu : x = u
        · subst hxu; simp only [↓reduceIte]; exact (mem_filter.mp c'.2).1
        · simp only [if_neg hxu]; exact τ₀.2.1 x (mem_erase.mpr ⟨hxu, hx⟩),
      fun x hx y hy hadj => by
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · subst hxu; subst hyu; exact False.elim (H.loopless.irrefl _ hadj)
        · subst hxu; simp only [↓reduceIte, if_neg hyu]
          exact ((mem_filter.mp c'.2).2 y (mem_erase.mpr ⟨hyu, hy⟩) hadj).symm
        · subst hyu; simp only [if_neg hxu, ↓reduceIte]
          exact (mem_filter.mp c'.2).2 x (mem_erase.mpr ⟨hxu, hx⟩) hadj.symm
        · simp only [if_neg hxu, if_neg hyu]
          exact τ₀.2.2.1 x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hadj,
      fun x hx => by
        have hxu : x ≠ u := fun h => hx (h ▸ hu)
        have hxer : x ∉ U.erase u := fun h => hx (mem_erase.mp h).2
        simp only [if_neg hxu, τ₀.2.2.2 x hxer]⟩⟩
  let eTot : Ω ≃ Σ τ₀ : Ω₀, Avail τ₀ :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨τ, hτ⟩ => by
        refine Subtype.ext (funext fun x => ?_)
        by_cases hxu : x = u
        · subst hxu; simp [toF, invF]
        · by_cases hx : x ∈ U
          · simp [toF, invF, proj, hxu, mem_erase.mpr ⟨hxu, hx⟩]
          · simp [toF, invF, proj, hxu, hτ.2.2 x hx]
      right_inv := fun ⟨⟨τ₀, hτ₀⟩, ⟨c', hc'⟩⟩ => by
        have hfst : (toF (invF ⟨⟨τ₀, hτ₀⟩, ⟨c', hc'⟩⟩)).1 = ⟨τ₀, hτ₀⟩ := by
          refine Subtype.ext (funext fun x => ?_)
          by_cases hx : x ∈ U.erase u
          · have hxu : x ≠ u := (mem_erase.mp hx).1
            simp [toF, invF, proj, hx, hxu]
          · simp [toF, proj, hx, hτ₀.2.2 x hx]
        refine Sigma.ext hfst ?_
        rw [Subtype.heq_iff_coe_eq (fun _ => by rw [hfst])]
        simp [toF, invF] }
  have hzTot_eq : (zTot H L U : ℝ) = ∑ τ₀ : Ω₀, ((Avail τ₀).card : ℝ) := by
    rw [zTot, Nat.card_congr eTot, Nat.card_sigma]
    push_cast
    refine sum_congr rfl fun τ₀ _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  let eCard1 : {τ : Ω // τ.1 u = c} ≃ {z : Σ τ₀ : Ω₀, Avail τ₀ // z.2.1 = c} :=
    Equiv.subtypeEquiv eTot (fun _ => Iff.rfl)
  let eCard2 : {z : Σ τ₀ : Ω₀, Avail τ₀ // z.2.1 = c} ≃ Σ τ₀ : Ω₀, {d' : Avail τ₀ // d'.1 = c} :=
    { toFun := fun ⟨⟨τ₀, d'⟩, hd'⟩ => ⟨τ₀, ⟨d', hd'⟩⟩
      invFun := fun ⟨τ₀, ⟨d', hd'⟩⟩ => ⟨⟨τ₀, d'⟩, hd'⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let eCard : {τ : Ω // τ.1 u = c} ≃ Σ τ₀ : Ω₀, {d' : Avail τ₀ // d'.1 = c} :=
    eCard1.trans eCard2
  have hzCard_eq : (zCard H L U u c : ℝ) =
      ∑ τ₀ : Ω₀, ((if c ∈ Avail τ₀ then (1 : ℕ) else 0) : ℝ) := by
    have hcard_c : zCard H L U u c = Nat.card {τ : Ω // τ.1 u = c} := by
      let e0 : {τ : V → Fin q // IsProperOn H L U τ ∧ τ u = c} ≃ {τ : Ω // τ.1 u = c} :=
        { toFun := fun ⟨τ, h1, h2⟩ => ⟨⟨τ, h1⟩, h2⟩
          invFun := fun ⟨⟨τ, h1⟩, h2⟩ => ⟨τ, h1, h2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      exact Nat.card_congr e0
    rw [hcard_c, Nat.card_congr eCard, Nat.card_sigma]
    push_cast
    refine sum_congr rfl fun τ₀ _ => ?_
    by_cases hcA : c ∈ Avail τ₀
    · rw [if_pos hcA]
      have : Unique {d' : Avail τ₀ // d'.1 = c} :=
        ⟨⟨⟨⟨c, hcA⟩, rfl⟩⟩, fun ⟨⟨d', hd'⟩, heq⟩ => Subtype.ext (Subtype.ext heq)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_unique, Nat.cast_one]
    · rw [if_neg hcA]
      have : IsEmpty {d' : Avail τ₀ // d'.1 = c} := ⟨fun ⟨⟨d', hd'⟩, heq⟩ => hcA (heq ▸ hd')⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, Nat.cast_zero]
  have hzTot_pos : (0 : ℝ) < zTot H L U := by exact_mod_cast zTot_pos_of_univ H L hfeas U
  have hle_sum : a * (zCard H L U u c : ℝ) ≤ (zTot H L U : ℝ) := by
    rw [hzCard_eq, hzTot_eq, mul_sum]
    refine sum_le_sum fun τ₀ _ => ?_
    by_cases hcA : c ∈ Avail τ₀
    · simp only [if_pos hcA, Nat.cast_one, mul_one]; exact hAvail_ge τ₀
    · simp only [if_neg hcA, mul_zero]; positivity
  dsimp only [piSub]
  rw [div_le_iff₀ hzTot_pos]
  calc (zCard H L U u c : ℝ) = a⁻¹ * (a * (zCard H L U u c : ℝ)) := by field_simp [ha_pos.ne']
    _ ≤ a⁻¹ * (zTot H L U : ℝ) := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr ha_pos.le)

private lemma nuExp_cut_split {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn H L univ τ)
    (U₁ U₂ : Finset V) (hdisj : Disjoint U₁ U₂) (huniv : U₁ ∪ U₂ = univ)
    {u v : V} (hu1 : u ∈ U₁) (hv2 : v ∈ U₂) (hadj : H.Adj u v)
    (hcut : ∀ x ∈ U₁, ∀ y ∈ U₂, H.Adj x y → x = u ∧ y = v) :
    let p₁ := piSub H L U₁ u
    let p₂ := piSub H L U₂ v
    let S := ∑ a, p₁ a * p₂ a
    S < 1 ∧
    (∀ f : Fin q → ℝ,
      nuExp H L (fun τ => f (τ u)) = ∑ c, (p₁ c * (1 - p₂ c) / (1 - S)) * f c) ∧
    (∀ (z : V), z ∈ U₂ → ∀ (f h : Fin q → ℝ),
      nuExp H L (fun τ => f (τ u) * h (τ z)) =
        nuExp H L (fun τ => edgeCond p₁ f (τ v) * h (τ z))) := by
  intro p₁ p₂ S
  let e : {τ : V → Fin q // IsProperOn H L univ τ} ≃
      {p : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁} ×
           {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂} // p.1.1 u ≠ p.2.1 v} :=
    { toFun := fun x =>
        let τ := x.1
        let hτ := x.2
        let τ₁ : V → Fin q := fun w => if w ∈ U₁ then τ w else 0
        let τ₂ : V → Fin q := fun w => if w ∈ U₂ then τ w else 0
        ⟨⟨⟨τ₁, fun z hz => by simp only [τ₁, hz, ↓reduceIte]; exact hτ.1 z (mem_univ _),
             fun z₁ hz₁ z₂ hz₂ hadj' => by simp only [τ₁, hz₁, hz₂, ↓reduceIte]; exact hτ.2.1 z₁ (mem_univ _) z₂ (mem_univ _) hadj',
             fun z hz => by simp [τ₁, hz]⟩,
          ⟨τ₂, fun z hz => by simp only [τ₂, hz, ↓reduceIte]; exact hτ.1 z (mem_univ _),
             fun z₁ hz₁ z₂ hz₂ hadj' => by simp only [τ₂, hz₁, hz₂, ↓reduceIte]; exact hτ.2.1 z₁ (mem_univ _) z₂ (mem_univ _) hadj',
             fun z hz => by simp [τ₂, hz]⟩⟩,
         by
           simp only [τ₁, τ₂, hu1, hv2, ↓reduceIte]
           exact hτ.2.1 u (mem_univ _) v (mem_univ _) hadj⟩
      invFun := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ =>
        let τ : V → Fin q := fun w => if w ∈ U₁ then τ₁ w else τ₂ w
        ⟨τ,
          ⟨fun x _ => by
            by_cases hx1 : x ∈ U₁
            · simp only [τ, hx1, ↓reduceIte]; exact hτ₁.1 x hx1
            · have hx2 : x ∈ U₂ := by
                have hxU : x ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                exact (mem_union.mp hxU).resolve_left hx1
              simp only [τ, hx1, ↓reduceIte]; exact hτ₂.1 x hx2,
           fun x _ y _ hadj' => by
             by_cases hx1 : x ∈ U₁ <;> by_cases hy1 : y ∈ U₁
             · simp only [τ, hx1, hy1, ↓reduceIte]; exact hτ₁.2.1 x hx1 y hy1 hadj'
             · have hy2 : y ∈ U₂ := by
                 have hyU : y ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hyU).resolve_left hy1
               have hc := hcut x hx1 y hy2 hadj'
               simp only [τ, hx1, hy1, ↓reduceIte]
               rw [hc.1, hc.2]; exact hne
             · have hx2 : x ∈ U₂ := by
                 have hxU : x ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hxU).resolve_left hx1
               have hc := hcut y hy1 x hx2 hadj'.symm
               simp only [τ, hx1, hy1, ↓reduceIte]
               rw [hc.1, hc.2]; exact hne.symm
             · have hx2 : x ∈ U₂ := by
                 have hxU : x ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hxU).resolve_left hx1
               have hy2 : y ∈ U₂ := by
                 have hyU : y ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hyU).resolve_left hy1
               simp only [τ, hx1, hy1, ↓reduceIte]; exact hτ₂.2.1 x hx2 y hy2 hadj',
           fun x hx => False.elim (hx (mem_univ _))⟩⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        refine Subtype.ext (funext fun w => ?_)
        by_cases hw1 : w ∈ U₁
        · simp [hw1]
        · have hw2 : w ∈ U₂ := by
            have hwU : w ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
            exact (mem_union.mp hwU).resolve_left hw1
          simp [hw1, hw2]
      right_inv := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ => by
        refine Subtype.ext (Prod.ext (Subtype.ext (funext fun w => ?_)) (Subtype.ext (funext fun w => ?_)))
        · by_cases hw1 : w ∈ U₁
          · simp [hw1]
          · simp [hw1, hτ₁.2.2 w hw1]
        · by_cases hw2 : w ∈ U₂
          · have hw1 : w ∉ U₁ := Finset.disjoint_right.mp hdisj hw2
            simp [hw1, hw2]
          · simp [hw2, hτ₂.2.2 w hw2] }
  have hz1_pos : (0 : ℝ) < zTot H L U₁ := by exact_mod_cast zTot_pos_of_univ H L hfeas U₁
  have hz2_pos : (0 : ℝ) < zTot H L U₂ := by exact_mod_cast zTot_pos_of_univ H L hfeas U₂
  have hztot_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas univ
  have hsum_gen : ∀ (F : Fin q → ℝ) (Gfun : (V → Fin q) → ℝ),
      (∀ τ : V → Fin q, Gfun (fun w => if w ∈ U₂ then τ w else 0) = Gfun τ) →
      (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, F (τ.1 u) * Gfun τ.1) =
        ∑ c' : Fin q,
          (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * F c else 0) *
          (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, Gfun τ₂.1) := by
    intro F Gfun hG_dep
    have he_sum : (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, F (τ.1 u) * Gfun τ.1) =
        ∑ p : {p : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁} ×
                     {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂} // p.1.1 u ≠ p.2.1 v},
          F (p.1.1.1 u) * Gfun p.1.2.1 := by
      rw [← Fintype.sum_equiv e]
      intro x
      change F (x.1 u) * Gfun x.1 = F (if u ∈ U₁ then x.1 u else 0) * Gfun (fun w => if w ∈ U₂ then x.1 w else 0)
      rw [if_pos hu1, hG_dep x.1]
    rw [he_sum]
    let e2 : {p : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁} ×
                  {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂} // p.1.1 u ≠ p.2.1 v} ≃
        Σ c' : Fin q, Σ c : {c : Fin q // c ≠ c'},
          {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c.1} ×
          {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'} :=
      { toFun := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ =>
          ⟨τ₂ v, ⟨τ₁ u, hne⟩, ⟨⟨τ₁, hτ₁, rfl⟩, ⟨τ₂, hτ₂, rfl⟩⟩⟩
        invFun := fun ⟨c', ⟨c, hne⟩, ⟨⟨τ₁, hτ₁, h1⟩, ⟨τ₂, hτ₂, h2⟩⟩⟩ =>
          ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, by change τ₁ u ≠ τ₂ v; rw [h1, h2]; exact hne⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨c', ⟨c, hne⟩, ⟨⟨τ₁, hτ₁, h1⟩, ⟨τ₂, hτ₂, h2⟩⟩⟩ => by
          dsimp at h1 h2 ⊢; cases h1; cases h2; rfl }
    rw [Fintype.sum_equiv e2 (fun p => F (p.1.1.1 u) * Gfun p.1.2.1)
        (fun q_elem => F (q_elem.2.2.1.1 u) * Gfun q_elem.2.2.2.1) (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun c' _ => ?_
    rw [Fintype.sum_sigma]
    have hsplit : (∑ c : {c : Fin q // c ≠ c'},
        ∑ x : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c.1} ×
              {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'},
          F (x.1.1 u) * Gfun x.2.1) =
        (∑ c : {c : Fin q // c ≠ c'}, (zCard H L U₁ u c.1 : ℝ) * F c.1) *
        (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, Gfun τ₂.1) := by
      rw [sum_mul]
      refine sum_congr rfl fun ⟨c, hc⟩ _ => ?_
      rw [Fintype.sum_prod_type]
      have h1 : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c},
          ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, F (τ₁.1 u) * Gfun τ₂.1) =
          ∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c},
            F c * ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, Gfun τ₂.1 := by
        refine sum_congr rfl fun τ₁ _ => ?_
        rw [τ₁.2.2, ← mul_sum]
      rw [h1, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
      ring
    rw [hsplit]
    congr 1
    have hs1 : (∑ c : {c : Fin q // c ≠ c'}, (zCard H L U₁ u c.1 : ℝ) * F c.1) =
        ∑ c ∈ univ.erase c', (zCard H L U₁ u c : ℝ) * F c := by
      rw [← Finset.sum_subtype (univ.erase c') (fun x => by simp) (fun c => (zCard H L U₁ u c : ℝ) * F c)]
    rw [hs1, ← sum_filter]
    refine sum_congr (by ext c; simp [mem_erase]) fun _ _ => rfl
  have hz1_ne : (zTot H L U₁ : ℝ) ≠ 0 := hz1_pos.ne'
  have hz2_ne : (zTot H L U₂ : ℝ) ≠ 0 := hz2_pos.ne'
  have hztot_eq : (zTot H L univ : ℝ) = (zTot H L U₁ : ℝ) * (zTot H L U₂ : ℝ) * (1 - S) := by
    have h1 := hsum_gen (fun _ => 1) (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at h1
    have hL : (Fintype.card {τ : V → Fin q // IsProperOn H L univ τ} : ℝ) = (zTot H L univ : ℝ) := by
      rw [zTot, Nat.card_eq_fintype_card]
    have h2 : ∀ c' : Fin q,
        (Fintype.card {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'} : ℝ) =
          (zCard H L U₂ v c' : ℝ) := fun c' => by
      rw [zCard, Nat.card_eq_fintype_card]
    have h3 : ∀ c' : Fin q,
        (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) else 0) =
          (zTot H L U₁ : ℝ) - (zCard H L U₁ u c' : ℝ) := fun c' => by
      have hsub := zTot_eq_sum_zCard H L U₁ u
      have hsub' : (zTot H L U₁ : ℝ) = ∑ c : Fin q, (zCard H L U₁ u c : ℝ) := by exact_mod_cast hsub
      rw [hsub', ← Finset.add_sum_erase univ (fun c => (zCard H L U₁ u c : ℝ)) (mem_univ c')]
      have hfilt : (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) else 0) =
          ∑ c ∈ univ.erase c', (zCard H L U₁ u c : ℝ) := by
        rw [← sum_filter]; refine sum_congr (by ext c; simp [mem_erase]) fun _ _ => rfl
      rw [hfilt]; ring
    rw [hL] at h1
    simp_rw [h2, h3] at h1
    have h4 : (∑ c' : Fin q, ((zTot H L U₁ : ℝ) - (zCard H L U₁ u c' : ℝ)) * (zCard H L U₂ v c' : ℝ)) =
        (zTot H L U₁ : ℝ) * (zTot H L U₂ : ℝ) -
        ∑ c' : Fin q, (zCard H L U₁ u c' : ℝ) * (zCard H L U₂ v c' : ℝ) := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
      have hsum2 : (∑ c' : Fin q, (zCard H L U₂ v c' : ℝ)) = (zTot H L U₂ : ℝ) := by
        exact_mod_cast (zTot_eq_sum_zCard H L U₂ v).symm
      rw [hsum2]
    rw [h4] at h1
    rw [h1]
    have hS_eq : S = (∑ c' : Fin q, (zCard H L U₁ u c' : ℝ) * (zCard H L U₂ v c' : ℝ)) /
        ((zTot H L U₁ : ℝ) * (zTot H L U₂ : ℝ)) := by
      dsimp only [S, p₁, p₂, piSub]
      simp_rw [div_mul_div_comm]
      rw [← sum_div]
    rw [hS_eq]
    field_simp [hz1_ne, hz2_ne]
  have hS_lt : S < 1 := by
    have hprod_pos : 0 < (zTot H L U₁ : ℝ) * (zTot H L U₂ : ℝ) := mul_pos hz1_pos hz2_pos
    nlinarith [hztot_eq, hztot_pos]
  refine ⟨hS_lt, ?_, ?_⟩
  · intro f
    have h1 := hsum_gen f (fun _ => 1) (fun _ => rfl)
    simp only [mul_one] at h1
    have h2 : ∀ c' : Fin q,
        (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, (1 : ℝ)) =
          (zCard H L U₂ v c' : ℝ) := fun c' => by
      simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, zCard, Nat.card_eq_fintype_card]
    simp_rw [h2] at h1
    have hswap : (∑ c' : Fin q, (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c else 0) *
          (zCard H L U₂ v c' : ℝ)) =
        ∑ c : Fin q, ((zCard H L U₁ u c : ℝ) * f c) *
          ((zTot H L U₂ : ℝ) - (zCard H L U₂ v c : ℝ)) := by
      have h3 : (∑ c' : Fin q, (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c else 0) *
            (zCard H L U₂ v c' : ℝ)) =
          ∑ c' : Fin q, ∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c * (zCard H L U₂ v c' : ℝ) else 0 := by
        refine sum_congr rfl fun c' _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun c _ => by split_ifs <;> ring
      rw [h3, sum_comm]
      refine sum_congr rfl fun c _ => ?_
      have hsum2 : (zTot H L U₂ : ℝ) = ∑ c' : Fin q, (zCard H L U₂ v c' : ℝ) := by
        exact_mod_cast zTot_eq_sum_zCard H L U₂ v
      have h4 : (∑ c' : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c * (zCard H L U₂ v c' : ℝ) else 0) =
          (zCard H L U₁ u c : ℝ) * f c * ∑ c' ∈ univ.erase c, (zCard H L U₂ v c' : ℝ) := by
        rw [mul_sum, ← sum_filter]
        refine sum_congr (by ext c'; simp [mem_erase, ne_comm]) fun c' _ => rfl
      rw [h4, hsum2, ← Finset.add_sum_erase univ (fun c' => (zCard H L U₂ v c' : ℝ)) (mem_univ c)]
      ring
    rw [hswap] at h1
    dsimp only [nuExp]
    rw [h1, hztot_eq, sum_div]
    refine sum_congr rfl fun c _ => ?_
    dsimp only [p₁, p₂, piSub]
    have h1S : 1 - S ≠ 0 := by linarith
    field_simp [hz1_ne, hz2_ne, h1S]
  · intro z hz f h
    let Hfun : (V → Fin q) → ℝ := fun τ => h (τ z)
    have hH_dep : ∀ τ : V → Fin q, Hfun (fun w => if w ∈ U₂ then τ w else 0) = Hfun τ := fun τ => by
      dsimp only [Hfun]; simp [hz]
    have hLHS := hsum_gen f Hfun hH_dep
    have hRHS := hsum_gen (fun _ => 1) (fun τ => edgeCond p₁ f (τ v) * Hfun τ) (fun τ => by
      dsimp only [Hfun]; simp [hv2, hz])
    have heq_sums : (∑ c' : Fin q,
          (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c else 0) *
          (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, Hfun τ₂.1)) =
        (∑ c' : Fin q,
          (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * (1 : ℝ) else 0) *
          (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'},
            edgeCond p₁ f (τ₂.1 v) * Hfun τ₂.1)) := by
      refine sum_congr rfl fun c' _ => ?_
      have hconst : (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'},
            edgeCond p₁ f (τ₂.1 v) * Hfun τ₂.1) =
          edgeCond p₁ f c' *
            ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'}, Hfun τ₂.1 := by
        rw [mul_sum]
        refine sum_congr rfl fun τ₂ _ => by rw [τ₂.2.2]
      rw [hconst]
      by_cases hden_pos : 0 < 1 - p₁ c'
      · have h1 : (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c else 0) =
            (zTot H L U₁ : ℝ) * (1 - p₁ c') * edgeCond p₁ f c' := by
          dsimp only [edgeCond]
          rw [if_neg hden_pos.ne']
          have hsub : (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * f c else 0) =
              (zTot H L U₁ : ℝ) * ∑ c : Fin q, if c ≠ c' then p₁ c * f c else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun c _ => ?_
            split_ifs with hne
            · dsimp only [p₁, piSub]; field_simp [hz1_ne]
            · rw [mul_zero]
          rw [hsub]
          field_simp [hden_pos.ne']
        have h2 : (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * (1 : ℝ) else 0) =
            (zTot H L U₁ : ℝ) * (1 - p₁ c') := by
          have hsub : (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * (1 : ℝ) else 0) =
              (zTot H L U₁ : ℝ) * ∑ c : Fin q, if c ≠ c' then p₁ c else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun c _ => ?_
            split_ifs with hne
            · dsimp only [p₁, piSub]; field_simp [hz1_ne]
            · rw [mul_zero]
          rw [hsub]
          congr 1
          have hsum1 := piSub_sum_one H L hfeas U₁ u
          rw [← add_sum_erase univ p₁ (mem_univ c')] at hsum1
          have hf1 : (∑ c : Fin q, if c ≠ c' then p₁ c else 0) = ∑ c ∈ univ.erase c', p₁ c := by
            rw [← sum_filter]; refine sum_congr (by ext c; simp [mem_erase]) fun _ _ => rfl
          rw [hf1]; linarith
        rw [h1, h2]
        ring
      · have hsum1 : ∑ c, p₁ c = 1 := piSub_sum_one H L hfeas U₁ u
        have hp_le : p₁ c' ≤ 1 := by
          rw [← hsum1]
          exact single_le_sum (fun x _ => piSub_nonneg H L U₁ u x) (mem_univ c')
        have hp1 : p₁ c' = 1 := by linarith
        have hothers : ∀ c ≠ c', p₁ c = 0 := fun c hc => by
          have := add_sum_erase univ p₁ (mem_univ c')
          rw [hsum1, hp1] at this
          have hsum_er : ∑ x ∈ univ.erase c', p₁ x = 0 := by linarith
          have hge0 : ∀ x ∈ univ.erase c', 0 ≤ p₁ x := fun x _ => piSub_nonneg H L U₁ u x
          exact (sum_eq_zero_iff_of_nonneg hge0).mp hsum_er c (mem_erase.mpr ⟨hc, mem_univ _⟩)
        have hsum_c : ∀ Gf : Fin q → ℝ,
            (∑ c : Fin q, if c ≠ c' then (zCard H L U₁ u c : ℝ) * Gf c else 0) = 0 := fun Gf => by
          refine sum_eq_zero fun c _ => ?_
          split_ifs with hne
          · have h0' := hothers c hne
            dsimp only [p₁, piSub] at h0'
            rw [(div_eq_zero_iff.mp h0').resolve_right hz1_ne, zero_mul]
          · rfl
        rw [hsum_c f, hsum_c (fun _ => 1), zero_mul, zero_mul]
    dsimp only [nuExp, Hfun] at hLHS hRHS ⊢
    have h1' : (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, f (τ.1 u) * h (τ.1 z)) =
        ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, edgeCond p₁ f (τ.1 v) * h (τ.1 z) := by
      have h0 : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (1 : ℝ) * (edgeCond p₁ f (τ.1 v) * h (τ.1 z)) =
          ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, edgeCond p₁ f (τ.1 v) * h (τ.1 z) := by
        refine sum_congr rfl fun _ _ => one_mul _
      rw [hLHS, heq_sums, ← hRHS, h0]
    rw [h1']

private lemma nuExp_bridge_path_cov {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H T : SimpleGraph V) (hT : T.IsTree) (hTH : T ≤ H)
    (L : V → Finset (Fin q)) (hfeas : ∃ τ, IsProperOn H L univ τ)
    (M : V → ℝ) (hM_nn : ∀ v, 0 ≤ M v)
    (hcut_all : ∀ x y : V, T.Adj x y →
      (∀ a ∈ subTree T hT x y, ∀ b ∈ subTree T hT y x, H.Adj a b → a = x ∧ b = y) →
      (∀ c, piSub H L (subTree T hT x y) x c ≤ M x) ∧
      (∀ c, piSub H L (subTree T hT y x) y c ≤ M y))
    {z ρ : V} (p : T.Walk z ρ) (hp : p.IsPath)
    (hp_cut : ∀ (x y : V) (_hadj : T.Adj x y),
      s(x, y) ∈ p.edges → ρ ∈ subTree T hT y x →
      ∀ a ∈ subTree T hT x y, ∀ b ∈ subTree T hT y x, H.Adj a b → a = x ∧ b = y)
    (f h : Fin q → ℝ)
    (hf0 : nuExp H L (fun τ => f (τ z)) = 0)
    (hh0 : nuExp H L (fun τ => h (τ ρ)) = 0) :
    |nuExp H L (fun τ => f (τ z) * h (τ ρ))| ≤
      walkTheta M p *
        Real.sqrt (nuExp H L (fun τ => f (τ z) ^ 2)) *
        Real.sqrt (nuExp H L (fun τ => h (τ ρ) ^ 2)) := by
  induction p generalizing f with
  | @nil u0 =>
    dsimp only [walkTheta]; rw [one_mul]
    dsimp only [nuExp]
    have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas univ
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun τ : {τ : V → Fin q // IsProperOn H L univ τ} => f (τ.1 u0))
      (fun τ : {τ : V → Fin q // IsProperOn H L univ τ} => h (τ.1 u0))
    have hsq := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun τ _ => sq_nonneg _)] at hsq
    rw [abs_div, abs_of_pos hz_pos, Real.sqrt_div (sum_nonneg fun τ _ => sq_nonneg _),
        Real.sqrt_div (sum_nonneg fun τ _ => sq_nonneg _), div_mul_div_comm,
        Real.mul_self_sqrt hz_pos.le]
    exact div_le_div_of_nonneg_right hsq hz_pos.le
  | @cons u v w hadj p' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hp'_path : p'.IsPath := hp.1
    have hu_notin : u ∉ p'.support := hp.2
    have hw_mem : w ∈ subTree T hT v u := by
      rw [subTree, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← treePath_eq_of_isPath T hT p' hp'_path]
      exact hu_notin
    have hpart := subTree_partition T hT hadj
    have hcut_uv : ∀ a ∈ subTree T hT u v, ∀ b ∈ subTree T hT v u, H.Adj a b → a = u ∧ b = v :=
      hp_cut u v hadj (by simp) hw_mem
    have hpart_rev := subTree_partition T hT hadj.symm
    have hcut_vu : ∀ a ∈ subTree T hT v u, ∀ b ∈ subTree T hT u v, H.Adj a b → a = v ∧ b = u :=
      fun a ha b hb hab => by
        have hc := hcut_uv b hb a ha hab.symm
        exact ⟨hc.2, hc.1⟩
    have hsplit := nuExp_cut_split H L hfeas (subTree T hT u v) (subTree T hT v u)
      hpart.1 hpart.2 (mem_subTree_self T hT hadj.ne) (mem_subTree_self T hT hadj.ne') (hTH hadj) hcut_uv
    have hsplit_rev := nuExp_cut_split H L hfeas (subTree T hT v u) (subTree T hT u v)
      hpart_rev.1 hpart_rev.2 (mem_subTree_self T hT hadj.ne') (mem_subTree_self T hT hadj.ne) (hTH hadj.symm) hcut_vu
    have hS_lt := hsplit.1
    have hmarg_u := hsplit.2.1
    have hmarg_v := hsplit_rev.2.1
    have hmarkov := hsplit.2.2 w hw_mem f h
    let p₁ := piSub H L (subTree T hT u v) u
    let p₂ := piSub H L (subTree T hT v u) v
    let f' := edgeCond p₁ f
    have hS_comm : ∑ a, p₂ a * p₁ a = ∑ a, p₁ a * p₂ a := sum_congr rfl fun a _ => mul_comm _ _
    have hf0_sum : ∑ c, (p₁ c * (1 - p₂ c) / (1 - ∑ a, p₁ a * p₂ a)) * f c = 0 := by
      rw [← hmarg_u f]; exact hf0
    have hf'0 : nuExp H L (fun τ => f' (τ v)) = 0 := by
      rw [hmarg_v f']
      have hSc : ∑ a, piSub H L (subTree T hT v u) v a * piSub H L (subTree T hT u v) u a =
          ∑ a, p₁ a * p₂ a := by
        dsimp only [p₁, p₂]; exact sum_congr rfl fun a _ => mul_comm _ _
      simp_rw [hSc]
      exact edgeCond_mean_zero p₁ p₂ (piSub_nonneg H L (subTree T hT u v) u)
        (piSub_sum_one H L hfeas (subTree T hT u v) u) (piSub_sum_one H L hfeas (subTree T hT v u) v)
        hS_lt f hf0_sum
    have hp'_cut : ∀ (x y : V) (hadj' : T.Adj x y),
        s(x, y) ∈ p'.edges → w ∈ subTree T hT y x →
        ∀ a ∈ subTree T hT x y, ∀ b ∈ subTree T hT y x, H.Adj a b → a = x ∧ b = y :=
      fun x y hadj' he hw' => hp_cut x y hadj' (by simp [he]) hw'
    have ih' := ih hp'_path hp'_cut f' hf'0 hh0
    have hM_bd := hcut_all u v hadj hcut_uv
    have hl2_sq : nuExp H L (fun τ => f' (τ v) ^ 2) ≤
        (edgeTheta M u v) ^ 2 * nuExp H L (fun τ => f (τ u) ^ 2) := by
      rw [hmarg_v (fun c' => f' c' ^ 2), hmarg_u (fun c => f c ^ 2), edgeTheta_sq_ge M hM_nn u v]
      have hSc : ∑ a, piSub H L (subTree T hT v u) v a * piSub H L (subTree T hT u v) u a =
          ∑ a, p₁ a * p₂ a := by
        dsimp only [p₁, p₂]; exact sum_congr rfl fun a _ => mul_comm _ _
      simp_rw [hSc]
      by_cases hu : M u ≤ 1 / 2 <;> by_cases hv : M v ≤ 1 / 2
      · rw [if_pos hu, if_pos hv]
        exact edgeCond_l2_le_two_side p₁ p₂ (piSub_nonneg H L _ u) (piSub_nonneg H L _ v)
          (piSub_sum_one H L hfeas _ u) (piSub_sum_one H L hfeas _ v) hS_lt
          hM_bd.1 hM_bd.2 hu hv f hf0_sum
      · rw [if_pos hu, if_neg hv]
        exact edgeCond_l2_le_one_side p₁ p₂ (piSub_nonneg H L _ u) (piSub_nonneg H L _ v)
          (piSub_sum_one H L hfeas _ u) (piSub_sum_one H L hfeas _ v) hS_lt
          hM_bd.1 hu f hf0_sum
      · rw [if_neg hu, if_pos hv]
        exact edgeCond_l2_le_other_side p₁ p₂ (piSub_nonneg H L _ u) (piSub_nonneg H L _ v)
          (piSub_sum_one H L hfeas _ u) (piSub_sum_one H L hfeas _ v) hS_lt
          hM_bd.2 hv f hf0_sum
      · rw [if_neg hu, if_neg hv, one_mul]
        exact edgeCond_l2_le_one p₁ p₂ (piSub_nonneg H L _ u) (piSub_nonneg H L _ v)
          (piSub_sum_one H L hfeas _ u) (piSub_sum_one H L hfeas _ v) hS_lt f
    have hl2 : Real.sqrt (nuExp H L (fun τ => f' (τ v) ^ 2)) ≤
        edgeTheta M u v * Real.sqrt (nuExp H L (fun τ => f (τ u) ^ 2)) := by
      have hsq := Real.sqrt_le_sqrt hl2_sq
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (edgeTheta_nonneg M u v)] at hsq
      exact hsq
    rw [hmarkov, walkTheta]
    calc |nuExp H L (fun τ => f' (τ v) * h (τ w))|
        ≤ walkTheta M p' * Real.sqrt (nuExp H L (fun τ => f' (τ v) ^ 2)) *
            Real.sqrt (nuExp H L (fun τ => h (τ w) ^ 2)) := ih'
      _ ≤ walkTheta M p' * (edgeTheta M u v * Real.sqrt (nuExp H L (fun τ => f (τ u) ^ 2))) *
            Real.sqrt (nuExp H L (fun τ => h (τ w) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hl2 (walkTheta_nonneg M p')) (Real.sqrt_nonneg _)
      _ = edgeTheta M u v * walkTheta M p' *
            Real.sqrt (nuExp H L (fun τ => f (τ u) ^ 2)) *
            Real.sqrt (nuExp H L (fun τ => h (τ w) ^ 2)) := by ring

private lemma tree_root_branch_sum_le {n : ℕ} (G : SimpleGraph (Fin n)) (d η γ : ℝ)
    {V : Type*} [Fintype V] [DecidableEq V] (val : V → Fin n)
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (M : V → ℝ)
    {Θ : ℝ} (_hΘ_nn : 0 ≤ Θ) (hΘ_le : Θ ^ 2 ≤ 1 / 2)
    (P : Finset V)
    (hstep : ∀ u : V,
      ∑ c ∈ (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
        (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 ≤ Θ ^ 2) :
    ∀ k : ℕ, ∀ u : V, (descTree T hT r u).card ≤ k →
      ∑ ρ ∈ P.filter (fun ρ => ρ ∈ descTree T hT r u ∧ ρ ≠ u),
        (walkK G d η γ val T (treePath T hT u ρ) * walkTheta M (treePath T hT u ρ)) ^ 2 ≤
          Θ ^ 2 / (1 - Θ ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro u hk
    have hmem : u ∈ descTree T hT r u := mem_descTree_self T hT r u
    have hpos : 0 < (descTree T hT r u).card := card_pos.mpr ⟨u, hmem⟩
    omega
  | succ k ih =>
    intro u hk
    let ch' := (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c)
    let P_u := P.filter (fun ρ => ρ ∈ descTree T hT r u ∧ ρ ≠ u)
    have hpart := descTree_children_partition T hT r u
    have hPu_eq : P_u = ch'.biUnion (fun c => P.filter (fun ρ => ρ ∈ descTree T hT r c)) := by
      ext ρ
      simp only [P_u, ch', mem_filter, mem_biUnion]
      constructor
      · rintro ⟨hρP, hρu, hρne⟩
        have h1 : ρ ∈ (descTree T hT r u).erase u := mem_erase.mpr ⟨hρne, hρu⟩
        rw [← hpart.2, mem_biUnion] at h1
        rcases h1 with ⟨c, hc, hρc⟩
        exact ⟨c, ⟨hc, ⟨ρ, hρP, hρc⟩⟩, hρP, hρc⟩
      · rintro ⟨c, ⟨hc, _⟩, hρP, hρc⟩
        have h1 : ρ ∈ (descTree T hT r u).erase u := by
          rw [← hpart.2, mem_biUnion]; exact ⟨c, hc, hρc⟩
        exact ⟨hρP, (mem_erase.mp h1).2, (mem_erase.mp h1).1⟩
    have hdisj : Set.PairwiseDisjoint (ch' : Set V) (fun c => P.filter (fun ρ => ρ ∈ descTree T hT r c)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ρ h1 h2
      have hd := hpart.1 (mem_coe.mpr (mem_filter.mp hc₁).1) (mem_coe.mpr (mem_filter.mp hc₂).1) hne
      exact Finset.disjoint_left.mp hd (mem_filter.mp h1).2 (mem_filter.mp h2).2
    change ∑ ρ ∈ P_u, (walkK G d η γ val T (treePath T hT u ρ) * walkTheta M (treePath T hT u ρ)) ^ 2 ≤
      Θ ^ 2 / (1 - Θ ^ 2)
    rw [hPu_eq, sum_biUnion hdisj]
    have h1Θ_pos : 0 < 1 - Θ ^ 2 := by linarith
    have hchild_sum : ∀ c ∈ ch',
        ∑ ρ ∈ P.filter (fun ρ => ρ ∈ descTree T hT r c),
          (walkK G d η γ val T (treePath T hT u ρ) * walkTheta M (treePath T hT u ρ)) ^ 2 ≤
          (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 * (1 / (1 - Θ ^ 2)) := by
      intro c hc
      have hc_ch : c ∈ childSet T hT r u := (mem_filter.mp hc).1
      have hadj : T.Adj u c := (SimpleGraph.mem_neighborFinset ..).mp (mem_filter.mp hc_ch).1
      have hc_card : (descTree T hT r c).card ≤ k := by
        have hsub : descTree T hT r c ⊆ (descTree T hT r u).erase u := by
          rw [← hpart.2]; exact subset_biUnion_of_mem _ hc_ch
        have hlt : (descTree T hT r c).card < (descTree T hT r u).card :=
          lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem (mem_descTree_self T hT r u))
        omega
      have ih_c := ih c hc_card
      have hterm_eq : ∀ ρ ∈ P.filter (fun ρ => ρ ∈ descTree T hT r c),
          (walkK G d η γ val T (treePath T hT u ρ) * walkTheta M (treePath T hT u ρ)) ^ 2 =
          (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 *
            (walkK G d η γ val T (treePath T hT c ρ) * walkTheta M (treePath T hT c ρ)) ^ 2 := by
        intro ρ hρ
        have hρc : ρ ∈ descTree T hT r c := (mem_filter.mp hρ).2
        have hsub_u : descTree T hT r c ⊆ (descTree T hT r u).erase u := by
          rw [← hpart.2]; exact subset_biUnion_of_mem _ hc_ch
        have hc_sub := (treePath_dropUntil_isPath T hT r c ρ hρc).2
        have hu_notin : u ∉ (treePath T hT c ρ).support := fun hmem =>
          (mem_erase.mp (hsub_u (hc_sub u hmem))).1 rfl
        let q : T.Walk u ρ := SimpleGraph.Walk.cons hadj (treePath T hT c ρ)
        have hq_path : q.IsPath := by
          rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT c ρ, hu_notin⟩
        have hpath_eq : treePath T hT u ρ = q := (treePath_eq_of_isPath T hT q hq_path).symm
        rw [hpath_eq]
        change (edgeK G d η γ val u c * walkK G d η γ val T (treePath T hT c ρ) *
            (edgeTheta M u c * walkTheta M (treePath T hT c ρ))) ^ 2 = _
        ring
      rw [sum_congr rfl hterm_eq, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsplit_c : P.filter (fun ρ => ρ ∈ descTree T hT r c) =
          (if c ∈ P then {c} else ∅) ∪ P.filter (fun ρ => ρ ∈ descTree T hT r c ∧ ρ ≠ c) := by
        ext ρ
        by_cases hρc_eq : ρ = c
        · subst hρc_eq; by_cases hcP : ρ ∈ P <;> simp [hcP, mem_descTree_self T hT r ρ]
        · by_cases hcP : c ∈ P <;> simp [hρc_eq, hcP]
      have hdisj_c : Disjoint (if c ∈ P then ({c} : Finset V) else ∅)
          (P.filter (fun ρ => ρ ∈ descTree T hT r c ∧ ρ ≠ c)) := by
        split_ifs <;> simp
      rw [hsplit_c, sum_union hdisj_c]
      have hself_le : ∑ ρ ∈ (if c ∈ P then ({c} : Finset V) else ∅),
          (walkK G d η γ val T (treePath T hT c ρ) * walkTheta M (treePath T hT c ρ)) ^ 2 ≤ 1 := by
        split_ifs with hcP
        · have hnil : treePath T hT c c = SimpleGraph.Walk.nil :=
            (treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
          simp [hnil, walkK, walkTheta]
        · simp
      have h1' : 1 + Θ ^ 2 / (1 - Θ ^ 2) = 1 / (1 - Θ ^ 2) := by field_simp [h1Θ_pos.ne']; ring
      linarith [hself_le, ih_c]
    calc ∑ c ∈ ch', ∑ ρ ∈ P.filter (fun ρ => ρ ∈ descTree T hT r c),
            (walkK G d η γ val T (treePath T hT u ρ) * walkTheta M (treePath T hT u ρ)) ^ 2
        ≤ ∑ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2 * (1 / (1 - Θ ^ 2)) :=
            sum_le_sum hchild_sum
      _ = (∑ c ∈ ch', (edgeK G d η γ val u c * edgeTheta M u c) ^ 2) * (1 / (1 - Θ ^ 2)) :=
            (sum_mul ..).symm
      _ ≤ Θ ^ 2 * (1 / (1 - Θ ^ 2)) := mul_le_mul_of_nonneg_right (hstep u) (by positivity)
      _ = Θ ^ 2 / (1 - Θ ^ 2) := by ring


-- Step 11a: Unicyclic block decomposition (spanning tree + extra edge, unique cycle, forest after deleting a cycle vertex)
private lemma unicyclic_tree_plus_edge {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (hUni : IsUnicyclicBlock G B) :
    ∃ (T : SimpleGraph ↥(B : Set (Fin n))) (_ : T.IsTree) (u₁ u₂ : ↥(B : Set (Fin n))),
      T ≤ G.induce (B : Set (Fin n)) ∧ u₁ ≠ u₂ ∧
      (G.induce (B : Set (Fin n))).Adj u₁ u₂ ∧ ¬ T.Adj u₁ u₂ ∧
      (∀ x y, (G.induce (B : Set (Fin n))).Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂)) := by
  let H := G.induce (B : Set (Fin n))
  obtain ⟨T, hTH, hT⟩ := hUni.1.exists_isTree_le
  have hT_sub : T.edgeFinset ⊆ H.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact hTH he
  have hH_card : H.edgeFinset.card = B.card := by
    change (G.induce (B : Set (Fin n))).edgeFinset.card = B.card
    rw [← inducedEdgeCount_eq_card_edgeFinset G B]
    exact hUni.2
  have hT_card : T.edgeFinset.card + 1 = B.card := by
    have h1 := hT.card_edgeFinset
    have h2 : Fintype.card ↥(B : Set (Fin n)) = B.card := Fintype.card_coe B
    omega
  have hdiff_card : (H.edgeFinset \ T.edgeFinset).card = 1 := by
    rw [card_sdiff_of_subset hT_sub, hH_card, ← hT_card]
    omega
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have he_mem : e ∈ H.edgeFinset \ T.edgeFinset := by rw [he_eq]; exact mem_singleton_self e
  rw [mem_sdiff] at he_mem
  induction e using Sym2.ind with
  | _ u₁ u₂ =>
    have he1 : H.Adj u₁ u₂ := (SimpleGraph.mem_edgeFinset ..).mp he_mem.1
    have he2 : ¬ T.Adj u₁ u₂ := fun h => he_mem.2 ((SimpleGraph.mem_edgeFinset ..).mpr h)
    have hne : u₁ ≠ u₂ := H.ne_of_adj he1
    refine ⟨T, hT, u₁, u₂, hTH, hne, he1, he2, fun x y => ?_⟩
    constructor
    · intro hxy
      by_cases hTxy : T.Adj x y
      · exact Or.inl hTxy
      · right
        have hs_mem : s(x, y) ∈ H.edgeFinset \ T.edgeFinset := by
          rw [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
          exact ⟨hxy, hTxy⟩
        rw [he_eq, mem_singleton] at hs_mem
        exact hs_mem
    · rintro (hTxy | hseq)
      · exact hTH hTxy
      · have : s(x, y) ∈ H.edgeFinset := by
          rw [hseq, SimpleGraph.mem_edgeFinset]; exact he1
        rwa [SimpleGraph.mem_edgeFinset] at this

private lemma cycle_vertices_in_every_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (H T : SimpleGraph V) (hT : T.IsTree) (_hTH : T ≤ H) {u₁ u₂ : V}
    (hadj_H : H.Adj u₁ u₂)
    (hadj_iff : ∀ x y, H.Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    {v : V} (q : H.Walk v v) (hq : q.IsCycle) :
    (treePath T hT u₁ u₂).support.toFinset ⊆ q.support.toFinset := by
  have he_mem : s(u₁, u₂) ∈ q.edges := by
    by_contra hnot
    have hT_edges : ∀ e ∈ q.edges, e ∈ T.edgeSet := fun e he => by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := q.adj_of_mem_edges he
        exact ((hadj_iff a b).mp hab).resolve_right (fun heq => hnot (heq ▸ he))
    let qT : T.Walk v v := q.transfer T hT_edges
    have hqT_cyc : qT.IsCycle := hq.transfer hT_edges
    exact hT.isAcyclic qT hqT_cyc
  have hu1_mem : u₁ ∈ q.support := SimpleGraph.Walk.mem_support_of_mem_edges he_mem (Sym2.mem_mk_left u₁ u₂)
  let q₁ : H.Walk u₁ u₁ := q.rotate u₁ hu1_mem
  have hq₁ : q₁.IsCycle := hq.rotate hu1_mem
  have hq₁_supp : q₁.support.toFinset = q.support.toFinset := by
    have hrot := q.support_rotate u₁ hu1_mem
    ext w
    rw [List.mem_toFinset, List.mem_toFinset]
    have hw_rot : w ∈ q₁.support.tail ↔ w ∈ q.support.tail := List.IsRotated.mem_iff hrot
    have mem_tail_of_mem : ∀ {a : V} (c : H.Walk a a), c ≠ SimpleGraph.Walk.nil →
        w ∈ c.support → w ∈ c.support.tail := by
      intro a c hc_ne hw
      cases c with
      | nil => exact False.elim (hc_ne rfl)
      | cons _ p' =>
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hwp
        · exact p'.end_mem_support
        · exact hwp
    constructor
    · intro hw
      exact List.mem_of_mem_tail (hw_rot.mp (mem_tail_of_mem q₁ hq₁.ne_nil hw))
    · intro hw
      exact List.mem_of_mem_tail (hw_rot.mpr (mem_tail_of_mem q hq.ne_nil hw))
  have he_mem₁ : s(u₁, u₂) ∈ q₁.edges := by
    have hsp := congrArg SimpleGraph.Walk.edges (q.take_spec hu1_mem)
    rw [SimpleGraph.Walk.edges_append] at hsp
    have hrot_ed : q₁.edges = (q.dropUntil u₁ hu1_mem).edges ++ (q.takeUntil u₁ hu1_mem).edges :=
      SimpleGraph.Walk.edges_append _ _
    rw [hrot_ed, List.mem_append]
    rw [← hsp, List.mem_append] at he_mem
    exact he_mem.symm
  suffices h_aux : ∀ (c : H.Walk u₁ u₁), c.IsCycle → s(u₁, u₂) ∈ c.edges →
      (treePath T hT u₁ u₂).support.toFinset ⊆ c.support.toFinset by
    rw [← hq₁_supp]
    exact h_aux q₁ hq₁ he_mem₁
  intro c hc hce
  cases hc_eq : c with
  | nil => exact False.elim (hc.ne_nil hc_eq)
  | @cons _ w _ hadj_u1w p_tail =>
    have hc' : (SimpleGraph.Walk.cons hadj_u1w p_tail).IsCycle := hc_eq ▸ hc
    have hp_tail_nd : p_tail.support.Nodup := by
      have := hc'.support_nodup
      simpa [SimpleGraph.Walk.support_cons] using this
    have hp_tail_path : p_tail.IsPath := (SimpleGraph.Walk.isPath_def _).mpr hp_tail_nd
    by_cases hw_eq : w = u₂
    · subst hw_eq
      have hnot_e : s(u₁, w) ∉ p_tail.edges := by
        have hed := hc'.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hed
        exact hed.1
      have hT_edges : ∀ e ∈ p_tail.edges, e ∈ T.edgeSet := fun e he => by
        induction e using Sym2.ind with
        | _ a b =>
          exact ((hadj_iff a b).mp (p_tail.adj_of_mem_edges he)).resolve_right
            (fun heq => hnot_e (heq ▸ he))
      let pT : T.Walk w u₁ := p_tail.transfer T hT_edges
      have hpT_path : pT.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_transfer]
        exact hp_tail_nd
      have hpT_eq : pT.reverse = treePath T hT u₁ w :=
        treePath_eq_of_isPath T hT pT.reverse hpT_path.reverse
      intro z hz
      rw [List.mem_toFinset, ← hpT_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_transfer] at hz
      rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr hz
    · have hce' : s(u₁, u₂) ∈ p_tail.edges := by
        rw [hc_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hce
        refine hce.resolve_left ?_
        intro heq
        have hmem2 : u₂ ∈ s(u₁, w) := heq ▸ Sym2.mem_mk_right u₁ u₂
        rw [Sym2.mem_iff] at hmem2
        rcases hmem2 with rfl | rfl
        · exact H.ne_of_adj hadj_H rfl
        · exact hw_eq rfl
      have hce_rev : s(u₁, u₂) ∈ p_tail.reverse.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hce'
      have hrev_cons : ∃ (w' : V) (hadj' : H.Adj u₁ w') (q_rest : H.Walk w' w),
          p_tail.reverse = SimpleGraph.Walk.cons hadj' q_rest := by
        cases hp_rev : p_tail.reverse with
        | nil => simp [hp_rev] at hce_rev
        | @cons _ w' _ hadj' q_rest => exact ⟨w', hadj', q_rest, rfl⟩
      rcases hrev_cons with ⟨w', hadj', q_rest, hp_rev_eq⟩
      have hw'_eq : w' = u₂ := by
        have hnd_rev : p_tail.reverse.support.Nodup := hp_tail_path.reverse.support_nodup
        rw [hp_rev_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_rev
        have hu1_notin : u₁ ∉ q_rest.support := hnd_rev.1
        rw [hp_rev_eq, SimpleGraph.Walk.edges_cons, List.mem_cons] at hce_rev
        rcases hce_rev with heq | hmem_q
        · have hmem2 : u₂ ∈ s(u₁, w') := heq ▸ Sym2.mem_mk_right u₁ u₂
          rw [Sym2.mem_iff] at hmem2
          rcases hmem2 with rfl | rfl
          · exact False.elim (H.ne_of_adj hadj_H rfl)
          · rfl
        · exact False.elim (hu1_notin (SimpleGraph.Walk.mem_support_of_mem_edges hmem_q (Sym2.mem_mk_left u₁ u₂)))
      subst hw'_eq
      have hrev_c : (SimpleGraph.Walk.cons hadj_u1w p_tail).reverse =
          SimpleGraph.Walk.cons hadj' (q_rest.concat hadj_u1w.symm) := by
        rw [SimpleGraph.Walk.reverse_cons, hp_rev_eq, SimpleGraph.Walk.concat_eq_append,
          SimpleGraph.Walk.cons_append, ← SimpleGraph.Walk.concat_eq_append]
      let p_back : H.Walk w' u₁ := q_rest.concat hadj_u1w.symm
      have hp_back_nd : p_back.support.Nodup := by
        have hnd := hc'.reverse.support_nodup
        rw [hrev_c, SimpleGraph.Walk.support_cons] at hnd
        simpa [p_back] using hnd
      have hp_back_not_e : s(u₁, w') ∉ p_back.edges := by
        have hed := hc'.reverse.edges_nodup
        rw [hrev_c, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hed
        exact hed.1
      have hT_edges : ∀ e ∈ p_back.edges, e ∈ T.edgeSet := fun e he => by
        induction e using Sym2.ind with
        | _ a b =>
          exact ((hadj_iff a b).mp (p_back.adj_of_mem_edges he)).resolve_right
            (fun heq => hp_back_not_e (heq ▸ he))
      let pT : T.Walk w' u₁ := p_back.transfer T hT_edges
      have hpT_path : pT.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_transfer]
        exact hp_back_nd
      have hpT_eq : pT.reverse = treePath T hT u₁ w' :=
        treePath_eq_of_isPath T hT pT.reverse hpT_path.reverse
      intro z hz
      rw [List.mem_toFinset, ← hpT_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_transfer] at hz
      have hsub_c : p_back.support ⊆ (SimpleGraph.Walk.cons hadj_u1w p_tail).support := by
        intro x hx
        have hx1 : x ∈ (SimpleGraph.Walk.cons hadj_u1w p_tail).reverse.support := by
          rw [hrev_c, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hx
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx1
      rw [List.mem_toFinset]
      exact hsub_c hz

private lemma induce_erase_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (H T : SimpleGraph V) (hT : T.IsTree) (_hTH : T ≤ H) {u₁ u₂ : V}
    (hadj_H : H.Adj u₁ u₂)
    (hadj_iff : ∀ x y, H.Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    {u₀ : V} (hu₀ : u₀ ∈ (treePath T hT u₁ u₂).support) :
    (H.induce {v : V | v ≠ u₀}).IsAcyclic := by
  intro v c hc
  let fHom : H.induce {v : V | v ≠ u₀} →g H := ⟨Subtype.val, fun h => h⟩
  let cH : H.Walk v.1 v.1 := c.map fHom
  have hcH_cyc : cH.IsCycle := hc.map Subtype.val_injective
  have hsub := cycle_vertices_in_every_cycle H T hT _hTH hadj_H hadj_iff cH hcH_cyc
  have hu0_in : u₀ ∈ cH.support.toFinset := hsub (List.mem_toFinset.mpr hu₀)
  rw [List.mem_toFinset, SimpleGraph.Walk.support_map, List.mem_map] at hu0_in
  rcases hu0_in with ⟨x, _, hxu⟩
  exact x.2 hxu

private lemma components_of_erase_tree_and_deg {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (hUni : IsUnicyclicBlock G B)
    (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree) (hTH : T ≤ G.induce (B : Set (Fin n)))
    {u₁ u₂ u₀ : ↥(B : Set (Fin n))} (hadj_H : (G.induce (B : Set (Fin n))).Adj u₁ u₂)
    (hadj_iff : ∀ x y, (G.induce (B : Set (Fin n))).Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    (hu₀ : u₀ ∈ (treePath T hT u₁ u₂).support) :
    let H := G.induce (B : Set (Fin n))
    let V' := ↥{v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let H' := H.induce {v : ↥(B : Set (Fin n)) | v ≠ u₀}
    (∀ C : H'.ConnectedComponent,
      (H'.induce {v : V' | H'.connectedComponentMk v = C}).IsTree) ∧
    (∃! C₀ : H'.ConnectedComponent,
      (univ.filter (fun v : V' => H'.connectedComponentMk v = C₀ ∧ H.Adj u₀ v.1)).card = 2) ∧
    (∀ C : H'.ConnectedComponent,
      1 ≤ (univ.filter (fun v : V' => H'.connectedComponentMk v = C ∧ H.Adj u₀ v.1)).card) := by
  intro H V' H'
  have hAcyc : H'.IsAcyclic := induce_erase_isAcyclic H T hT hTH hadj_H hadj_iff hu₀
  have hTreeC : ∀ C : H'.ConnectedComponent,
      (H'.induce {v : V' | H'.connectedComponentMk v = C}).IsTree := by
    intro C
    have : Nonempty ↥{v : V' | H'.connectedComponentMk v = C} :=
      ⟨⟨C.exists_rep.choose, C.exists_rep.choose_spec⟩⟩
    refine ⟨⟨fun a b => ?_⟩, ?_⟩
    · have hreach : H'.Reachable a.1 b.1 :=
        SimpleGraph.ConnectedComponent.eq.mp (a.2.trans b.2.symm)
      rcases hreach with ⟨p⟩
      have hp_in : ∀ w ∈ p.support, w ∈ ({v : V' | H'.connectedComponentMk v = C} : Set V') := by
        intro w hw
        have hwa : H'.Reachable a.1 w := ⟨p.takeUntil w hw⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hwa.symm).trans a.2
      exact ⟨p.induce _ hp_in⟩
    · intro v c hc
      let fHom : H'.induce {v : V' | H'.connectedComponentMk v = C} →g H' :=
        ⟨Subtype.val, fun h => h⟩
      exact hAcyc (c.map fHom) (hc.map Subtype.val_injective)
  let N_C : H'.ConnectedComponent → Finset V' := fun C =>
    univ.filter (fun v : V' => H'.connectedComponentMk v = C ∧ H.Adj u₀ v.1)
  have hN_ge1 : ∀ C : H'.ConnectedComponent, 1 ≤ (N_C C).card := by
    intro C
    obtain ⟨v0, hv0⟩ := C.exists_rep
    have hreach : H.Reachable u₀ v0.1 := hUni.1 u₀ v0.1
    rcases hreach with ⟨w⟩
    have haux : ∀ {z : ↥(B : Set (Fin n))} (hz : z ≠ u₀) (q : H.Walk u₀ z),
        q.IsPath → H'.connectedComponentMk ⟨z, hz⟩ = C →
        ∃ v : V', v ∈ N_C C := by
      intro z hz q hq hqz
      cases q with
      | nil => exact False.elim (hz rfl)
      | @cons _ w1 _ hadj_u0w1 p' =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        have hw1_ne : w1 ≠ u₀ := fun h => hq.2 (h ▸ p'.start_mem_support)
        have hp'_in : ∀ y ∈ p'.support, y ∈ ({v : ↥(B : Set (Fin n)) | v ≠ u₀} : Set _) :=
          fun y hy hyu => hq.2 (hyu ▸ hy)
        let p'' : H'.Walk ⟨w1, hw1_ne⟩ ⟨z, hz⟩ := p'.induce _ hp'_in
        have hcomp_eq : H'.connectedComponentMk ⟨w1, hw1_ne⟩ = C := by
          rw [← hqz, SimpleGraph.ConnectedComponent.eq]
          exact ⟨p''⟩
        exact ⟨⟨w1, hw1_ne⟩, mem_filter.mpr ⟨mem_univ _, hcomp_eq, hadj_u0w1⟩⟩
    obtain ⟨v, hv⟩ := haux v0.2 w.toPath.1 w.toPath.2 hv0
    exact card_pos.mpr ⟨v, hv⟩
  let E_star := H.edgeFinset.filter (fun e => u₀ ∈ e)
  let E_int := H.edgeFinset.filter (fun e => u₀ ∉ e)
  have hH_split : H.edgeFinset.card = E_star.card + E_int.card := by
    have h1 := sum_filter_add_sum_filter_not H.edgeFinset (fun e => u₀ ∈ e) (fun _ => (1 : ℕ))
    simpa [E_star, E_int] using h1.symm
  have hE_star_eq : E_star.card = ∑ C : H'.ConnectedComponent, (N_C C).card := by
    have hdisj : Set.PairwiseDisjoint ((univ : Finset H'.ConnectedComponent) : Set H'.ConnectedComponent) N_C := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      rw [mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
    have hsum_N : ∑ C : H'.ConnectedComponent, (N_C C).card =
        ((univ : Finset V').filter (fun v => H.Adj u₀ v.1)).card := by
      rw [← card_biUnion hdisj]
      congr 1; ext v; simp [N_C]
    have hE_eq_img : E_star = ((univ : Finset V').filter (fun v => H.Adj u₀ v.1)).image (fun v => s(u₀, v.1)) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [E_star, mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, mem_image, mem_univ,
        true_and]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        · exact ⟨⟨b, (H.ne_of_adj hab).symm⟩, hab, rfl⟩
        · exact ⟨⟨a, H.ne_of_adj hab⟩, hab.symm, Sym2.eq_swap⟩
      · rintro ⟨v, hadj, heq⟩
        rw [SimpleGraph.mem_edgeSet]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl rfl⟩
        · exact ⟨hadj.symm, Or.inr rfl⟩
    have hinj_star : Function.Injective (fun v : V' => s(u₀, v.1)) := by
      intro v₁ v₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
      · exact Subtype.ext h
      · exact False.elim (v₂.2 h1.symm)
    rw [hsum_N, hE_eq_img, card_image_of_injective _ hinj_star]
  let imgC : H'.ConnectedComponent → Finset (Sym2 ↥(B : Set (Fin n))) := fun C =>
    (H'.induce {v : V' | H'.connectedComponentMk v = C}).edgeFinset.image
      (Sym2.map fun v => v.1.1)
  have hE_int_eq : E_int.card =
      ∑ C : H'.ConnectedComponent, (H'.induce {v : V' | H'.connectedComponentMk v = C}).edgeFinset.card := by
    have hinj : ∀ C, Function.Injective (Sym2.map (fun v : {v : V' | H'.connectedComponentMk v = C} => v.1.1)) := by
      intro C e₁ e₂ he
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at he ⊢
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
      · right; exact ⟨Subtype.ext (Subtype.ext h1), Subtype.ext (Subtype.ext h2)⟩
    have hdisj : Set.PairwiseDisjoint ((univ : Finset H'.ConnectedComponent) : Set H'.ConnectedComponent) imgC := by
      intro C₁ _ C₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e h1 h2
      rw [mem_image] at h1 h2
      rcases h1 with ⟨e₁, he₁, rfl⟩
      rcases h2 with ⟨e₂, he₂, hmap⟩
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
      have ha12 : a₁.1 = a₂.1 ∨ a₁.1 = b₂.1 := by
        rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
        · left; exact Subtype.ext h1.symm
        · right; exact Subtype.ext h2.symm
      rcases ha12 with h | h
      · exact hne (a₁.2.symm.trans (h ▸ a₂.2))
      · exact hne (a₁.2.symm.trans (h ▸ b₂.2))
    have hbi : E_int = univ.biUnion imgC := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [E_int, mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, not_or, mem_biUnion,
        mem_univ, true_and, imgC, mem_image]
      constructor
      · rintro ⟨hab, ha0, hb0⟩
        rw [SimpleGraph.mem_edgeSet] at hab
        let va : V' := ⟨a, Ne.symm ha0⟩
        let vb : V' := ⟨b, Ne.symm hb0⟩
        let C := H'.connectedComponentMk va
        have hreach : H'.Reachable va vb := SimpleGraph.Adj.reachable hab
        have hCb : H'.connectedComponentMk vb = C := (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
        refine ⟨C, s(⟨va, rfl⟩, ⟨vb, hCb⟩), ?_, rfl⟩
        rw [SimpleGraph.mem_edgeSet]
        exact hab
      · rintro ⟨C, e', he', hmap⟩
        induction e' using Sym2.ind with | _ a' b' =>
        rw [SimpleGraph.mem_edgeSet] at he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rw [SimpleGraph.mem_edgeSet]
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he', Ne.symm a'.1.2, Ne.symm b'.1.2⟩
        · exact ⟨he'.symm, Ne.symm b'.1.2, Ne.symm a'.1.2⟩
    rw [hbi, card_biUnion hdisj]
    refine sum_congr rfl fun C _ => card_image_of_injective _ (hinj C)
  have hV'_card : ∑ C : H'.ConnectedComponent,
      (Fintype.card {v : V' | H'.connectedComponentMk v = C}) = B.card - 1 := by
    let eV : V' ≃ Σ C : H'.ConnectedComponent, {v : V' | H'.connectedComponentMk v = C} :=
      { toFun := fun v => ⟨H'.connectedComponentMk v, ⟨v, rfl⟩⟩
        invFun := fun ⟨_, v⟩ => v.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨C, ⟨v, hv⟩⟩ => by subst hv; rfl }
    have h1 : Fintype.card V' = ∑ C : H'.ConnectedComponent,
        Fintype.card {v : V' | H'.connectedComponentMk v = C} := by
      rw [Fintype.card_congr eV, Fintype.card_sigma]
    rw [← h1]
    have h2 : Fintype.card V' + 1 = Fintype.card ↥(B : Set (Fin n)) := by
      let eB : ↥(B : Set (Fin n)) ≃ Option V' :=
        { toFun := fun v => if hv : v = u₀ then none else some ⟨v, hv⟩
          invFun := fun o => match o with | none => u₀ | some v => v.1
          left_inv := fun v => by by_cases hv : v = u₀ <;> simp [hv]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some v => have hne : v.1 ≠ u₀ := v.2; simp [hne] }
      rw [Fintype.card_congr eB, Fintype.card_option]
    have h3 : Fintype.card ↥(B : Set (Fin n)) = B.card := Fintype.card_coe B
    omega
  have hH_card : H.edgeFinset.card = B.card := by
    change (G.induce (B : Set (Fin n))).edgeFinset.card = B.card
    rw [← inducedEdgeCount_eq_card_edgeFinset G B]
    exact hUni.2
  have hT_edge_sum : ∑ C : H'.ConnectedComponent,
      ((H'.induce {v : V' | H'.connectedComponentMk v = C}).edgeFinset.card + 1) = B.card - 1 := by
    rw [← hV'_card]
    refine sum_congr rfl fun C _ => (hTreeC C).card_edgeFinset
  have hB_pos : 1 ≤ B.card := by
    have : Nonempty ↥(B : Set (Fin n)) := ⟨u₀⟩
    rw [← Fintype.card_coe]
    exact Fintype.card_pos
  have hsum_diff : ∑ C : H'.ConnectedComponent, ((N_C C).card - 1) = 1 := by
    have h_add : ∑ C : H'.ConnectedComponent, ((N_C C).card - 1) +
        Fintype.card H'.ConnectedComponent = ∑ C : H'.ConnectedComponent, (N_C C).card := by
      have h1 : Fintype.card H'.ConnectedComponent = ∑ _C : H'.ConnectedComponent, (1 : ℕ) := by
        simp
      rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun C _ => ?_
      have := hN_ge1 C
      omega
    have h_int_add : E_int.card + Fintype.card H'.ConnectedComponent = B.card - 1 := by
      rw [hE_int_eq, ← hT_edge_sum, sum_add_distrib]
      simp
    omega
  have hC0 : ∃ C₀ : H'.ConnectedComponent, (N_C C₀).card - 1 = 1 ∧
      ∀ C : H'.ConnectedComponent, C ≠ C₀ → (N_C C).card - 1 = 0 := by
    have hC0_ex : ∃ C₀ : H'.ConnectedComponent, 0 < (N_C C₀).card - 1 := by
      by_contra hnot
      push Not at hnot
      have hz : ∑ C : H'.ConnectedComponent, ((N_C C).card - 1) = 0 :=
        sum_eq_zero fun C _ => Nat.eq_zero_of_le_zero (hnot C)
      omega
    rcases hC0_ex with ⟨C₀, hC0_pos⟩
    have hsplit := add_sum_erase univ (fun C : H'.ConnectedComponent => (N_C C).card - 1) (mem_univ C₀)
    rw [hsum_diff] at hsplit
    have hC0_eq : (N_C C₀).card - 1 = 1 := by omega
    have hrest_zero : ∑ C ∈ univ.erase C₀, ((N_C C).card - 1) = 0 := by omega
    refine ⟨C₀, hC0_eq, fun C hne => ?_⟩
    exact (Nat.eq_zero_of_le_zero ((Finset.sum_eq_zero_iff.mp hrest_zero) C (mem_erase.mpr ⟨hne, mem_univ _⟩) ▸ le_rfl))
  rcases hC0 with ⟨C₀, hC₀_eq, hrest⟩
  refine ⟨hTreeC, ⟨C₀, ?_, fun C hC => ?_⟩, hN_ge1⟩
  · have := hN_ge1 C₀; dsimp only [N_C] at hC₀_eq ⊢; omega
  · by_contra hne
    have := hrest C hne
    dsimp only [N_C] at this
    omega


-- Step 11b: Law of total variance for nuExp and forest variance tensorization
private lemma nuExp_shift_sq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn H L univ τ) (G : (V → Fin q) → ℝ) (m : ℝ) :
    nuExp H L (fun τ => (G τ - m) ^ 2) =
      nuExp H L (fun τ => (G τ - nuExp H L G) ^ 2) + (nuExp H L G - m) ^ 2 := by
  have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas univ
  have hcard : (Fintype.card {τ : V → Fin q // IsProperOn H L univ τ} : ℝ) = (zTot H L univ : ℝ) := by
    rw [zTot, Nat.card_eq_fintype_card]
  let c₀ : ℝ := nuExp H L G
  have hsq : ∀ τ : V → Fin q, (G τ - m) ^ 2 =
      (G τ - c₀) ^ 2 + 2 * ((G τ - c₀) * (c₀ - m)) + (c₀ - m) ^ 2 := fun _ => by ring
  have hcross : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (G τ.1 - c₀) * (c₀ - m) = 0 := by
    have h1 : (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (G τ.1 - c₀) * (c₀ - m)) =
        (c₀ - m) * ((∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, G τ.1) -
          (zTot H L univ : ℝ) * c₀) := by
      simp_rw [sub_mul, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, hcard]
      ring
    have h2 : (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, G τ.1) = (zTot H L univ : ℝ) * c₀ := by
      dsimp only [c₀, nuExp]; field_simp [hz_pos.ne']
    rw [h1, h2, sub_self, mul_zero]
  change (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (G τ.1 - m) ^ 2) / (zTot H L univ : ℝ) =
    (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (G τ.1 - c₀) ^ 2) / (zTot H L univ : ℝ) + (c₀ - m) ^ 2
  simp_rw [hsq, sum_add_distrib, ← mul_sum, hcross, mul_zero, add_zero, sum_const, card_univ,
    nsmul_eq_mul, hcard]
  field_simp [hz_pos.ne']

private lemma nuExp_total_variance {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn H L univ τ) (u₀ : V) (F : (V → Fin q) → ℝ) :
    let V' := ↥{v : V | v ≠ u₀}
    let H' := H.induce {v : V | v ≠ u₀}
    let L_c : Fin q → V' → Finset (Fin q) := fun c v =>
      if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
    let extend : Fin q → (V' → Fin q) → V → Fin q := fun c τ' v =>
      if hv : v = u₀ then c else τ' ⟨v, hv⟩
    let p₀ : Fin q → ℝ := piSub H L univ u₀
    let condExp0 : Fin q → ℝ := fun c =>
      if 0 < zCard H L univ u₀ c then nuExp H' (L_c c) (fun τ' => F (extend c τ')) else 0
    (∀ c : Fin q, 0 < zCard H L univ u₀ c →
      c ∈ L u₀ ∧ (∃ τ', IsProperOn H' (L_c c) univ τ') ∧
        zTot H' (L_c c) univ = zCard H L univ u₀ c) ∧
    nuExp H L F = ∑ c : Fin q, p₀ c * condExp0 c ∧
    nuExp H L (fun τ => (F τ - nuExp H L F) ^ 2) =
      (∑ c : Fin q, p₀ c *
        nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condExp0 c) ^ 2)) +
      (∑ c : Fin q, p₀ c * (condExp0 c - nuExp H L F) ^ 2) := by
  intro V' H' L_c extend p₀ condExp0
  let heqv : ∀ c ∈ L u₀,
      {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} ≃
      {τ' : V' → Fin q // IsProperOn H' (L_c c) univ τ'} := fun c hcL =>
    { toFun := fun x =>
        ⟨fun v => x.1 v.1,
         ⟨fun v _ => by
            dsimp only [L_c]
            split_ifs with hadj
            · exact mem_erase.mpr ⟨fun h => x.2.1.2.1 v.1 (mem_univ _) u₀ (mem_univ _) hadj.symm (h.trans x.2.2.symm), x.2.1.1 v.1 (mem_univ _)⟩
            · exact x.2.1.1 v.1 (mem_univ _),
          fun v₁ _ v₂ _ hadj => x.2.1.2.1 v₁.1 (mem_univ _) v₂.1 (mem_univ _) hadj,
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      invFun := fun ⟨τ', hτ'⟩ =>
        ⟨extend c τ',
         ⟨fun x _ => by
            by_cases hxu : x = u₀
            · subst hxu; simp [extend, hcL]
            · simp only [extend, dif_neg hxu]
              have hmem := hτ'.1 ⟨x, hxu⟩ (mem_univ _)
              dsimp only [L_c] at hmem
              split_ifs at hmem
              · exact (mem_erase.mp hmem).2
              · exact hmem,
          fun x _ y _ hadj => by
            by_cases hxu : x = u₀ <;> by_cases hyu : y = u₀
            · subst hxu; subst hyu; exact False.elim (H.loopless.irrefl _ hadj)
            · subst hxu; simp only [extend, dif_pos rfl, dif_neg hyu]
              have hmem := hτ'.1 ⟨y, hyu⟩ (mem_univ _)
              dsimp only [L_c] at hmem
              rw [if_pos hadj] at hmem
              exact (mem_erase.mp hmem).1.symm
            · subst hyu; simp only [extend, dif_neg hxu, dif_pos rfl]
              have hmem := hτ'.1 ⟨x, hxu⟩ (mem_univ _)
              dsimp only [L_c] at hmem
              rw [if_pos hadj.symm] at hmem
              exact (mem_erase.mp hmem).1
            · simp only [extend, dif_neg hxu, dif_neg hyu]
              exact hτ'.2.1 ⟨x, hxu⟩ (mem_univ _) ⟨y, hyu⟩ (mem_univ _) hadj,
          fun x hx => False.elim (hx (mem_univ _))⟩,
         by simp [extend]⟩
      left_inv := fun ⟨τ, _, huc⟩ => by
        refine Subtype.ext (funext fun x => ?_)
        by_cases hxu : x = u₀
        · subst hxu; simp [extend, huc]
        · simp [extend, hxu]
      right_inv := fun ⟨τ', _⟩ => by
        refine Subtype.ext (funext fun v => ?_)
        have hne : v.1 ≠ u₀ := v.2
        simp [extend, hne] }
  have hinfo : ∀ c : Fin q, 0 < zCard H L univ u₀ c →
      c ∈ L u₀ ∧ (∃ τ', IsProperOn H' (L_c c) univ τ') ∧
        zTot H' (L_c c) univ = zCard H L univ u₀ c := by
    intro c hc_pos
    have hne : Nonempty {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} :=
      (Nat.card_pos_iff.mp (by rw [← zCard]; exact hc_pos)).1
    rcases hne with ⟨⟨τ, hτ, huc⟩⟩
    have hcL : c ∈ L u₀ := huc ▸ hτ.1 u₀ (mem_univ _)
    let e := heqv c hcL
    refine ⟨hcL, ⟨(e ⟨τ, hτ, huc⟩).1, (e ⟨τ, hτ, huc⟩).2⟩, ?_⟩
    rw [zTot, zCard, ← Nat.card_congr e]
  have hzTot_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas univ
  have hsum_gen : ∀ (Gfun : (V → Fin q) → ℝ),
      nuExp H L Gfun = ∑ c : Fin q, p₀ c *
        (if 0 < zCard H L univ u₀ c then nuExp H' (L_c c) (fun τ' => Gfun (extend c τ')) else 0) := by
    intro Gfun
    let eSig : {τ : V → Fin q // IsProperOn H L univ τ} ≃
        Σ c : Fin q, {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} :=
      { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
        invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
    have h1 : (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, Gfun τ.1) =
        ∑ c : Fin q, ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c}, Gfun τ.1 := by
      rw [Fintype.sum_equiv eSig (fun τ => Gfun τ.1) (fun x => Gfun x.2.1) (fun _ => rfl), Fintype.sum_sigma]
    have h2 : ∀ c : Fin q,
        (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c}, Gfun τ.1) =
        (zCard H L univ u₀ c : ℝ) *
          (if 0 < zCard H L univ u₀ c then nuExp H' (L_c c) (fun τ' => Gfun (extend c τ')) else 0) := by
      intro c
      by_cases hzc : 0 < zCard H L univ u₀ c
      · rw [if_pos hzc]
        have hi := hinfo c hzc
        let e := heqv c hi.1
        have hsum_e : (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c}, Gfun τ.1) =
            ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c c) univ τ'}, Gfun (extend c τ'.1) := by
          refine Fintype.sum_equiv e (fun τ => Gfun τ.1) (fun τ' => Gfun (extend c τ'.1)) (fun x => ?_)
          have hx_eq : (e x).1 = fun v => x.1 v.1 := by dsimp only [e, heqv]; rfl
          change Gfun x.1 = Gfun (extend c (e x).1)
          rw [hx_eq]
          exact congrArg Gfun (funext fun w => by
            by_cases hw : w = u₀
            · subst hw; simp [extend, x.2.2]
            · simp [extend, hw])
        rw [hsum_e, nuExp, hi.2.2]
        have hzc_r : (zCard H L univ u₀ c : ℝ) ≠ 0 := by exact_mod_cast hzc.ne'
        convert (show (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c c) univ τ'}, Gfun (extend c τ'.1)) =
            (zCard H L univ u₀ c : ℝ) *
              ((∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c c) univ τ'}, Gfun (extend c τ'.1)) /
                (zCard H L univ u₀ c : ℝ)) by field_simp [hzc_r])
      · rw [if_neg hzc]
        have hzc0 : zCard H L univ u₀ c = 0 := Nat.eq_zero_of_not_pos hzc
        have hcard0 : Fintype.card {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} = 0 := by
          rw [← Nat.card_eq_fintype_card, ← zCard, hzc0]
        have : IsEmpty {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} :=
          Fintype.card_eq_zero_iff.mp hcard0
        simp [hzc0]
    dsimp only [nuExp, p₀, piSub]
    rw [h1]
    simp_rw [h2]
    rw [sum_div]
    refine sum_congr rfl fun c _ => ?_
    by_cases hzc : 0 < zCard H L univ u₀ c
    · rw [if_pos hzc, if_pos hzc]; dsimp only [nuExp]; ring
    · rw [if_neg hzc, if_neg hzc]; ring
  refine ⟨hinfo, hsum_gen F, ?_⟩
  have hL_tot := hsum_gen (fun τ => (F τ - nuExp H L F) ^ 2)
  rw [hL_tot]
  have hsplit_c : ∀ c : Fin q,
      p₀ c * (if 0 < zCard H L univ u₀ c then
          nuExp H' (L_c c) (fun τ' => (F (extend c τ') - nuExp H L F) ^ 2) else 0) =
      p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condExp0 c) ^ 2) +
      p₀ c * (condExp0 c - nuExp H L F) ^ 2 := by
    intro c
    by_cases hzc : 0 < zCard H L univ u₀ c
    · rw [if_pos hzc]
      have hfeas_c := (hinfo c hzc).2.1
      have hce_eq : condExp0 c = nuExp H' (L_c c) (fun τ' => F (extend c τ')) := if_pos hzc
      rw [hce_eq]
      rw [nuExp_shift_sq H' (L_c c) hfeas_c (fun τ' => F (extend c τ')) (nuExp H L F), mul_add]
    · have hp0 : p₀ c = 0 := by
        dsimp only [p₀, piSub]
        rw [Nat.eq_zero_of_not_pos hzc, Nat.cast_zero, zero_div]
      rw [if_neg hzc, hp0, zero_mul, zero_mul, zero_mul, add_zero]
  simp_rw [hsplit_c, sum_add_distrib]

private lemma nuExp_forest_cov {V' : Type*} [Fintype V'] [DecidableEq V'] {q : ℕ} [NeZero q]
    (H' : SimpleGraph V') (L' : V' → Finset (Fin q))
    (hfeas' : ∃ τ', IsProperOn H' L' univ τ')
    (F : (C : H'.ConnectedComponent) → (↥{v : V' | H'.connectedComponentMk v = C} → Fin q) → ℝ)
    (hF0 : ∀ C : H'.ConnectedComponent,
      nuExp (H'.induce {v : V' | H'.connectedComponentMk v = C})
        (fun v => L' v.1) (F C) = 0) :
    nuExp H' L' (fun τ' => (∑ C : H'.ConnectedComponent, F C (fun v => τ' v.1)) ^ 2) =
      ∑ C : H'.ConnectedComponent,
        nuExp (H'.induce {v : V' | H'.connectedComponentMk v = C})
          (fun v => L' v.1) (fun τ_C => F C τ_C ^ 2) := by
  let V_C : H'.ConnectedComponent → Type _ := fun C => ↥{v : V' | H'.connectedComponentMk v = C}
  let T_C : (C : H'.ConnectedComponent) → SimpleGraph (V_C C) := fun C =>
    H'.induce {v : V' | H'.connectedComponentMk v = C}
  let L_C : (C : H'.ConnectedComponent) → V_C C → Finset (Fin q) := fun C v => L' v.1
  let Ω' := {τ' : V' → Fin q // IsProperOn H' L' univ τ'}
  let Ω_C : (C : H'.ConnectedComponent) → Type _ := fun C =>
    {τ_C : V_C C → Fin q // IsProperOn (T_C C) (L_C C) univ τ_C}
  let eProd : Ω' ≃ ((C : H'.ConnectedComponent) → Ω_C C) :=
    { toFun := fun ⟨τ', hτ'⟩ C =>
        ⟨fun v => τ' v.1,
         ⟨fun v _ => hτ'.1 v.1 (mem_univ _),
          fun v₁ _ v₂ _ hadj => hτ'.2.1 v₁.1 (mem_univ _) v₂.1 (mem_univ _) hadj,
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      invFun := fun f =>
        ⟨fun v => (f (H'.connectedComponentMk v)).1 ⟨v, rfl⟩,
         ⟨fun v _ => (f (H'.connectedComponentMk v)).2.1 ⟨v, rfl⟩ (mem_univ _),
          fun v₁ _ v₂ _ hadj => by
            have hC : H'.connectedComponentMk v₂ = H'.connectedComponentMk v₁ :=
              (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)).symm
            have h := (f (H'.connectedComponentMk v₁)).2.2.1 ⟨v₁, rfl⟩ (mem_univ _) ⟨v₂, hC⟩ (mem_univ _) hadj
            have hval_aux : ∀ {C₁ C₂ : H'.ConnectedComponent} (heq : C₁ = C₂)
                (x : V') (hx₁ : H'.connectedComponentMk x = C₁) (hx₂ : H'.connectedComponentMk x = C₂),
                (f C₁).1 ⟨x, hx₁⟩ = (f C₂).1 ⟨x, hx₂⟩ := by
              rintro C₁ _ rfl x hx₁ hx₂; rfl
            change (f (H'.connectedComponentMk v₁)).1 ⟨v₁, rfl⟩ ≠ (f (H'.connectedComponentMk v₂)).1 ⟨v₂, rfl⟩
            rw [hval_aux hC v₂ rfl hC]
            exact h,
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      left_inv := fun ⟨τ', _⟩ => Subtype.ext (funext fun _ => rfl)
      right_inv := fun f => funext fun C => Subtype.ext (funext fun ⟨v, hv⟩ => by subst hv; rfl) }
  have hfeas_C : ∀ C, ∃ τ_C, IsProperOn (T_C C) (L_C C) univ τ_C := fun C => by
    rcases hfeas' with ⟨τ', hτ'⟩
    exact ⟨(eProd ⟨τ', hτ'⟩ C).1, (eProd ⟨τ', hτ'⟩ C).2⟩
  have hz_C_pos : ∀ C, (0 : ℝ) < zTot (T_C C) (L_C C) univ := fun C => by
    exact_mod_cast zTot_pos_of_univ (T_C C) (L_C C) (hfeas_C C) univ
  have hz_tot_eq : (zTot H' L' univ : ℝ) = ∏ C : H'.ConnectedComponent, (zTot (T_C C) (L_C C) univ : ℝ) := by
    rw [zTot, Nat.card_congr eProd, Nat.card_pi]
    push_cast
    refine prod_congr rfl fun C _ => ?_
    rw [zTot]
  have hsingle : ∀ (C₁ : H'.ConnectedComponent) (G₁ : (V_C C₁ → Fin q) → ℝ),
      nuExp H' L' (fun τ' => G₁ (fun v => τ' v.1)) = nuExp (T_C C₁) (L_C C₁) G₁ := by
    intro C₁ G₁
    let Rest := (C : {C : H'.ConnectedComponent // C ≠ C₁}) → Ω_C C.1
    let e1 : ((C : H'.ConnectedComponent) → Ω_C C) ≃ Ω_C C₁ × Rest :=
      { toFun := fun f => ⟨f C₁, fun C => f C.1⟩
        invFun := fun ⟨x₁, r⟩ C => if h : C = C₁ then h ▸ x₁ else r ⟨C, h⟩
        left_inv := fun f => funext fun C => by
          by_cases h : C = C₁
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x₁, r⟩ => Prod.ext (by simp) (funext fun ⟨C, hC⟩ => by simp [hC]) }
    have hz_rest : (Fintype.card Rest : ℝ) * (zTot (T_C C₁) (L_C C₁) univ : ℝ) =
        (zTot H' L' univ : ℝ) := by
      have hcard : Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) =
          Fintype.card Rest * Fintype.card (Ω_C C₁) := by
        rw [Fintype.card_congr e1, Fintype.card_prod, mul_comm]
      have h1 : (Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) : ℝ) = (zTot H' L' univ : ℝ) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eProd, ← zTot]
      have h2 : (Fintype.card (Ω_C C₁) : ℝ) = (zTot (T_C C₁) (L_C C₁) univ : ℝ) := by
        rw [← Nat.card_eq_fintype_card, ← zTot]
      rw [← h1, ← h2]
      exact_mod_cast hcard.symm
    have hsum1 : (∑ τ' : Ω', G₁ (fun v => τ'.1 v.1)) =
        (Fintype.card Rest : ℝ) * ∑ τ₁ : Ω_C C₁, G₁ τ₁.1 := by
      rw [Fintype.sum_equiv (eProd.trans e1) (fun τ' => G₁ (fun v => τ'.1 v.1))
        (fun p => G₁ p.1.1) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp_rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    dsimp only [nuExp]
    rw [hsum1, ← hz_rest]
    have hrest_pos : (0 : ℝ) < Fintype.card Rest := by
      have hprod_pos : (0 : ℝ) < zTot H' L' univ := by exact_mod_cast zTot_pos_of_univ H' L' hfeas' univ
      nlinarith [hz_rest, hz_C_pos C₁]
    convert (show ((Fintype.card Rest : ℝ) * ∑ τ₁ : Ω_C C₁, G₁ τ₁.1) /
          ((Fintype.card Rest : ℝ) * (zTot (T_C C₁) (L_C C₁) univ : ℝ)) =
        (∑ τ₁ : Ω_C C₁, G₁ τ₁.1) / (zTot (T_C C₁) (L_C C₁) univ : ℝ) by
      field_simp [hrest_pos.ne', (hz_C_pos C₁).ne'])
  have hpair : ∀ (C₁ C₂ : H'.ConnectedComponent), C₁ ≠ C₂ →
      ∀ (G₁ : (V_C C₁ → Fin q) → ℝ) (G₂ : (V_C C₂ → Fin q) → ℝ),
      nuExp H' L' (fun τ' => G₁ (fun v => τ' v.1) * G₂ (fun v => τ' v.1)) =
        nuExp (T_C C₁) (L_C C₁) G₁ * nuExp (T_C C₂) (L_C C₂) G₂ := by
    intro C₁ C₂ hne G₁ G₂
    let Rest2 := (C : {C : H'.ConnectedComponent // C ≠ C₁ ∧ C ≠ C₂}) → Ω_C C.1
    let e2 : ((C : H'.ConnectedComponent) → Ω_C C) ≃ Ω_C C₁ × Ω_C C₂ × Rest2 :=
      { toFun := fun f => ⟨f C₁, f C₂, fun C => f C.1⟩
        invFun := fun ⟨x₁, x₂, r⟩ C =>
          if h1 : C = C₁ then h1 ▸ x₁
          else if h2 : C = C₂ then h2 ▸ x₂
          else r ⟨C, h1, h2⟩
        left_inv := fun f => funext fun C => by
          by_cases h1 : C = C₁
          · subst h1; simp
          · by_cases h2 : C = C₂
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨x₁, x₂, r⟩ => Prod.ext (by simp) (Prod.ext (by simp [hne.symm])
          (funext fun ⟨C, h1, h2⟩ => by simp [h1, h2])) }
    have hz_rest : (Fintype.card Rest2 : ℝ) * (zTot (T_C C₁) (L_C C₁) univ : ℝ) *
        (zTot (T_C C₂) (L_C C₂) univ : ℝ) = (zTot H' L' univ : ℝ) := by
      have hcard : Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) =
          Fintype.card (Ω_C C₁) * (Fintype.card (Ω_C C₂) * Fintype.card Rest2) := by
        rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_prod]
      have h1 : (Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) : ℝ) = (zTot H' L' univ : ℝ) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eProd, ← zTot]
      have h2 : (Fintype.card (Ω_C C₁) : ℝ) = (zTot (T_C C₁) (L_C C₁) univ : ℝ) := by
        rw [← Nat.card_eq_fintype_card, ← zTot]
      have h3 : (Fintype.card (Ω_C C₂) : ℝ) = (zTot (T_C C₂) (L_C C₂) univ : ℝ) := by
        rw [← Nat.card_eq_fintype_card, ← zTot]
      rw [← h1, ← h2, ← h3]
      have hcard_r : (Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) : ℝ) =
          (Fintype.card (Ω_C C₁) : ℝ) * ((Fintype.card (Ω_C C₂) : ℝ) * (Fintype.card Rest2 : ℝ)) := by
        exact_mod_cast hcard
      linarith [hcard_r]
    have hsum2 : (∑ τ' : Ω', G₁ (fun v => τ'.1 v.1) * G₂ (fun v => τ'.1 v.1)) =
        (Fintype.card Rest2 : ℝ) *
          (∑ τ₁ : Ω_C C₁, G₁ τ₁.1) * (∑ τ₂ : Ω_C C₂, G₂ τ₂.1) := by
      rw [Fintype.sum_equiv (eProd.trans e2) (fun τ' => G₁ (fun v => τ'.1 v.1) * G₂ (fun v => τ'.1 v.1))
        (fun p => G₁ p.1.1 * G₂ p.2.1.1) (fun _ => rfl),
        Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    dsimp only [nuExp]
    rw [hsum2, ← hz_rest]
    have hrest_pos : (0 : ℝ) < Fintype.card Rest2 := by
      have hprod_pos : (0 : ℝ) < zTot H' L' univ := by exact_mod_cast zTot_pos_of_univ H' L' hfeas' univ
      have h12_pos : 0 < (zTot (T_C C₁) (L_C C₁) univ : ℝ) * (zTot (T_C C₂) (L_C C₂) univ : ℝ) :=
        mul_pos (hz_C_pos C₁) (hz_C_pos C₂)
      nlinarith [hz_rest]
    convert (show ((Fintype.card Rest2 : ℝ) * (∑ τ₁ : Ω_C C₁, G₁ τ₁.1) * (∑ τ₂ : Ω_C C₂, G₂ τ₂.1)) /
          ((Fintype.card Rest2 : ℝ) * (zTot (T_C C₁) (L_C C₁) univ : ℝ) * (zTot (T_C C₂) (L_C C₂) univ : ℝ)) =
        ((∑ τ₁ : Ω_C C₁, G₁ τ₁.1) / (zTot (T_C C₁) (L_C C₁) univ : ℝ)) *
          ((∑ τ₂ : Ω_C C₂, G₂ τ₂.1) / (zTot (T_C C₂) (L_C C₂) univ : ℝ)) by
      field_simp [hrest_pos.ne', (hz_C_pos C₁).ne', (hz_C_pos C₂).ne'])
  have hsq : ∀ τ' : V' → Fin q,
      (∑ C : H'.ConnectedComponent, F C (fun v => τ' v.1)) ^ 2 =
      ∑ C₁ : H'.ConnectedComponent, ∑ C₂ : H'.ConnectedComponent,
        F C₁ (fun v => τ' v.1) * F C₂ (fun v => τ' v.1) := fun τ' => by
    rw [sq, sum_mul]; refine sum_congr rfl fun C₁ _ => mul_sum ..
  have hnu_expand : nuExp H' L' (fun τ' => (∑ C : H'.ConnectedComponent, F C (fun v => τ' v.1)) ^ 2) =
      ∑ C₁ : H'.ConnectedComponent, ∑ C₂ : H'.ConnectedComponent,
        nuExp H' L' (fun τ' => F C₁ (fun v => τ' v.1) * F C₂ (fun v => τ' v.1)) := by
    dsimp only [nuExp]
    simp_rw [hsq]
    rw [sum_comm]
    have hswap : (∑ C₁ : H'.ConnectedComponent, ∑ τ' : Ω',
          ∑ C₂ : H'.ConnectedComponent, F C₁ (fun v => τ'.1 v.1) * F C₂ (fun v => τ'.1 v.1)) =
        ∑ C₁ : H'.ConnectedComponent, ∑ C₂ : H'.ConnectedComponent, ∑ τ' : Ω',
          F C₁ (fun v => τ'.1 v.1) * F C₂ (fun v => τ'.1 v.1) :=
      sum_congr rfl fun _ _ => sum_comm
    rw [hswap, sum_div]
    refine sum_congr rfl fun _ _ => sum_div ..
  rw [hnu_expand]
  refine sum_congr rfl fun C₁ _ => ?_
  rw [← Finset.add_sum_erase univ (fun C₂ => nuExp H' L' (fun τ' => F C₁ (fun v => τ' v.1) * F C₂ (fun v => τ' v.1))) (mem_univ C₁)]
  have hoff0 : ∑ C₂ ∈ univ.erase C₁,
      nuExp H' L' (fun τ' => F C₁ (fun v => τ' v.1) * F C₂ (fun v => τ' v.1)) = 0 := by
    refine sum_eq_zero fun C₂ hC₂ => ?_
    rw [hpair C₁ C₂ (mem_erase.mp hC₂).1.symm (F C₁) (F C₂), hF0 C₁, zero_mul]
  rw [hoff0, add_zero]
  have hdiag : nuExp H' L' (fun τ' => F C₁ (fun v => τ' v.1) * F C₁ (fun v => τ' v.1)) =
      nuExp (T_C C₁) (L_C C₁) (fun τ_C => F C₁ τ_C ^ 2) := by
    have h1 := hsingle C₁ (fun τ_C => F C₁ τ_C ^ 2)
    simpa [sq] using h1
  exact hdiag


-- Step 11c: Term 1 conditional variance bound and cut pushforward
private lemma nuExp_forest_single {V' : Type*} [Fintype V'] [DecidableEq V'] {q : ℕ} [NeZero q]
    (H' : SimpleGraph V') (L' : V' → Finset (Fin q))
    (hfeas' : ∃ τ', IsProperOn H' L' univ τ')
    (C₁ : H'.ConnectedComponent)
    (G₁ : (↥{v : V' | H'.connectedComponentMk v = C₁} → Fin q) → ℝ) :
    nuExp H' L' (fun τ' => G₁ (fun v => τ' v.1)) =
      nuExp (H'.induce {v : V' | H'.connectedComponentMk v = C₁}) (fun v => L' v.1) G₁ := by
  let V_C : H'.ConnectedComponent → Type _ := fun C => ↥{v : V' | H'.connectedComponentMk v = C}
  let T_C : (C : H'.ConnectedComponent) → SimpleGraph (V_C C) := fun C =>
    H'.induce {v : V' | H'.connectedComponentMk v = C}
  let L_C : (C : H'.ConnectedComponent) → V_C C → Finset (Fin q) := fun C v => L' v.1
  let Ω' := {τ' : V' → Fin q // IsProperOn H' L' univ τ'}
  let Ω_C : (C : H'.ConnectedComponent) → Type _ := fun C =>
    {τ_C : V_C C → Fin q // IsProperOn (T_C C) (L_C C) univ τ_C}
  let eProd : Ω' ≃ ((C : H'.ConnectedComponent) → Ω_C C) :=
    { toFun := fun ⟨τ', hτ'⟩ C =>
        ⟨fun v => τ' v.1,
         ⟨fun v _ => hτ'.1 v.1 (mem_univ _),
          fun v₁ _ v₂ _ hadj => hτ'.2.1 v₁.1 (mem_univ _) v₂.1 (mem_univ _) hadj,
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      invFun := fun f =>
        ⟨fun v => (f (H'.connectedComponentMk v)).1 ⟨v, rfl⟩,
         ⟨fun v _ => (f (H'.connectedComponentMk v)).2.1 ⟨v, rfl⟩ (mem_univ _),
          fun v₁ _ v₂ _ hadj => by
            have hC : H'.connectedComponentMk v₂ = H'.connectedComponentMk v₁ :=
              (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)).symm
            have h := (f (H'.connectedComponentMk v₁)).2.2.1 ⟨v₁, rfl⟩ (mem_univ _) ⟨v₂, hC⟩ (mem_univ _) hadj
            have hval_aux : ∀ {C₁ C₂ : H'.ConnectedComponent} (heq : C₁ = C₂)
                (x : V') (hx₁ : H'.connectedComponentMk x = C₁) (hx₂ : H'.connectedComponentMk x = C₂),
                (f C₁).1 ⟨x, hx₁⟩ = (f C₂).1 ⟨x, hx₂⟩ := by
              rintro C₁ _ rfl x hx₁ hx₂; rfl
            change (f (H'.connectedComponentMk v₁)).1 ⟨v₁, rfl⟩ ≠ (f (H'.connectedComponentMk v₂)).1 ⟨v₂, rfl⟩
            rw [hval_aux hC v₂ rfl hC]
            exact h,
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
      right_inv := fun f => funext fun C => Subtype.ext (funext fun ⟨v, hv⟩ => by subst hv; rfl) }
  have hfeas_C : ∀ C, ∃ τ_C, IsProperOn (T_C C) (L_C C) univ τ_C := fun C => by
    rcases hfeas' with ⟨τ', hτ'⟩
    exact ⟨(eProd ⟨τ', hτ'⟩ C).1, (eProd ⟨τ', hτ'⟩ C).2⟩
  have hz_C_pos : (0 : ℝ) < zTot (T_C C₁) (L_C C₁) univ := by
    exact_mod_cast zTot_pos_of_univ (T_C C₁) (L_C C₁) (hfeas_C C₁) univ
  let Rest := (C : {C : H'.ConnectedComponent // C ≠ C₁}) → Ω_C C.1
  let e1 : ((C : H'.ConnectedComponent) → Ω_C C) ≃ Ω_C C₁ × Rest :=
    { toFun := fun f => ⟨f C₁, fun C => f C.1⟩
      invFun := fun ⟨x₁, r⟩ C => if h : C = C₁ then h ▸ x₁ else r ⟨C, h⟩
      left_inv := fun f => funext fun C => by
        by_cases h : C = C₁
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x₁, r⟩ => Prod.ext (by simp) (funext fun ⟨C, hC⟩ => by simp [hC]) }
  have hz_rest : (Fintype.card Rest : ℝ) * (zTot (T_C C₁) (L_C C₁) univ : ℝ) =
      (zTot H' L' univ : ℝ) := by
    have hcard : Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) =
        Fintype.card Rest * Fintype.card (Ω_C C₁) := by
      rw [Fintype.card_congr e1, Fintype.card_prod, mul_comm]
    have h1 : (Fintype.card ((C : H'.ConnectedComponent) → Ω_C C) : ℝ) = (zTot H' L' univ : ℝ) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eProd, ← zTot]
    have h2 : (Fintype.card (Ω_C C₁) : ℝ) = (zTot (T_C C₁) (L_C C₁) univ : ℝ) := by
      rw [← Nat.card_eq_fintype_card, ← zTot]
    rw [← h1, ← h2]
    exact_mod_cast hcard.symm
  have hsum1 : (∑ τ' : Ω', G₁ (fun v => τ'.1 v.1)) =
      (Fintype.card Rest : ℝ) * ∑ τ₁ : Ω_C C₁, G₁ τ₁.1 := by
    rw [Fintype.sum_equiv (eProd.trans e1) (fun τ' => G₁ (fun v => τ'.1 v.1))
      (fun p => G₁ p.1.1) (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  dsimp only [nuExp]
  rw [hsum1, ← hz_rest]
  have hrest_pos : (0 : ℝ) < Fintype.card Rest := by
    have hprod_pos : (0 : ℝ) < zTot H' L' univ := by exact_mod_cast zTot_pos_of_univ H' L' hfeas' univ
    nlinarith [hz_rest, hz_C_pos]
  convert (show ((Fintype.card Rest : ℝ) * ∑ τ₁ : Ω_C C₁, G₁ τ₁.1) /
        ((Fintype.card Rest : ℝ) * (zTot (T_C C₁) (L_C C₁) univ : ℝ)) =
      (∑ τ₁ : Ω_C C₁, G₁ τ₁.1) / (zTot (T_C C₁) (L_C C₁) univ : ℝ) by
    field_simp [hrest_pos.ne', hz_C_pos.ne'])

private lemma lemma_3_23_comp_deg_bound {n q : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (u₀ : ↥(B : Set (Fin n)))
    (L : ↥(B : Set (Fin n)) → Finset (Fin q)) (d η a : ℝ) (_ha_pos : 0 < a)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset v).card : ℝ))
    (c : Fin q)
    (C : (SimpleGraph.induce {v | v ≠ u₀} (G.induce (B : Set (Fin n)))).ConnectedComponent)
    (x y : ↥{v : ↥{v | v ≠ u₀} | (SimpleGraph.induce {v | v ≠ u₀} (G.induce (B : Set (Fin n)))).connectedComponentMk v = C})
    (hdeg : (G.degree x.1.1.1 : ℝ) ≤ deltaBar d η) :
    let H := G.induce (B : Set (Fin n))
    let H' := H.induce {v | v ≠ u₀}
    let T_C := H'.induce {v | H'.connectedComponentMk v = C}
    let L_c := fun (v : ↥{v | v ≠ u₀}) => if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
    a ≤ ((L_c x.1).card : ℝ) - (((T_C.neighborFinset x).erase y).card : ℝ) := by
  intro H H' T_C L_c
  have hx_deg := hL_deg x.1.1 hdeg
  dsimp only [L_c]
  by_cases hadj_u0 : H.Adj u₀ x.1.1
  · rw [if_pos hadj_u0]
    have hcard_L : ((L x.1.1).card : ℝ) - 1 ≤ (((L x.1.1).erase c).card : ℝ) := by
      have hle : (L x.1.1).card ≤ ((L x.1.1).erase c).card + 1 := by
        by_cases hmem : c ∈ L x.1.1
        · rw [Finset.card_erase_of_mem hmem]
          have hpos : 1 ≤ (L x.1.1).card := Finset.card_pos.mpr ⟨c, hmem⟩
          omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
      have hle_r : ((L x.1.1).card : ℝ) ≤ (((L x.1.1).erase c).card : ℝ) + 1 := by exact_mod_cast hle
      linarith
    have hcard_N : ((T_C.neighborFinset x).card : ℝ) + 1 ≤ ((H.neighborFinset x.1.1).card : ℝ) := by
      have hsub : (T_C.neighborFinset x).image (fun w => w.1.1) ⊆
          (H.neighborFinset x.1.1).erase u₀ := by
        intro z hz
        rw [mem_image] at hz
        rcases hz with ⟨w, hw, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact mem_erase.mpr ⟨w.1.2, (SimpleGraph.mem_neighborFinset ..).mpr hw⟩
      have hinj_w : Function.Injective (fun w : ↥{v | H'.connectedComponentMk v = C} => w.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      have hle1 : (T_C.neighborFinset x).card ≤ ((H.neighborFinset x.1.1).erase u₀).card :=
        by rw [← Finset.card_image_of_injective _ hinj_w]; exact card_le_card hsub
      have hu0_mem : u₀ ∈ H.neighborFinset x.1.1 := (SimpleGraph.mem_neighborFinset ..).mpr hadj_u0.symm
      rw [Finset.card_erase_of_mem hu0_mem] at hle1
      have hpos_N : 1 ≤ (H.neighborFinset x.1.1).card := Finset.card_pos.mpr ⟨u₀, hu0_mem⟩
      exact_mod_cast (by omega : (T_C.neighborFinset x).card + 1 ≤ (H.neighborFinset x.1.1).card)
    have her_le_r : (((T_C.neighborFinset x).erase y).card : ℝ) ≤ (T_C.neighborFinset x).card := by
      exact_mod_cast (Finset.card_erase_le : ((T_C.neighborFinset x).erase y).card ≤ _)
    linarith
  · rw [if_neg hadj_u0]
    have hcard_N : ((T_C.neighborFinset x).card : ℝ) ≤ ((H.neighborFinset x.1.1).card : ℝ) := by
      have hsub : (T_C.neighborFinset x).image (fun w => w.1.1) ⊆ H.neighborFinset x.1.1 := by
        intro z hz
        rw [mem_image] at hz
        rcases hz with ⟨w, hw, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact (SimpleGraph.mem_neighborFinset ..).mpr hw
      have hinj_w : Function.Injective (fun w : ↥{v | H'.connectedComponentMk v = C} => w.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      exact_mod_cast (by rw [← Finset.card_image_of_injective _ hinj_w]; exact card_le_card hsub)
    have her_le_r : (((T_C.neighborFinset x).erase y).card : ℝ) ≤ (T_C.neighborFinset x).card := by
      exact_mod_cast (Finset.card_erase_le : ((T_C.neighborFinset x).erase y).card ≤ _)
    linarith

private lemma lemma_3_23_term1_c {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    {d η A C_w D ε γ δ₁ : ℝ} {S : Finset (Fin n)}
    (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (hα : 1 < alphaW C_w d) (hα_le : alphaW C_w d ≤ d ^ (γ / 4))
    (hA_ge : 4 / γ + 10 ≤ A + 1) (hS : IsValidPartition G d η A C_w D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S)
    (u₀ : ↥(B : Set (Fin n)))
    (hTreeC : ∀ C : (SimpleGraph.induce {v | v ≠ u₀} (G.induce (B : Set (Fin n)))).ConnectedComponent,
      (SimpleGraph.induce {v | (SimpleGraph.induce {v | v ≠ u₀} (G.induce (B : Set (Fin n)))).connectedComponentMk v = C}
        (SimpleGraph.induce {v | v ≠ u₀} (G.induce (B : Set (Fin n))))).IsTree)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    {a : ℝ} (ha_pos : 0 < a) (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset v).card : ℝ))
    (hδ_th : 4 * Real.sqrt (92 * d ^ (-γ)) + 4 * (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ δ₁)
    (hΘ_le : (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ 1 / 4)
    (P : Finset ↥(B : Set (Fin n))) (hP_sub : ∀ ρ ∈ P, ρ.1 ∈ ports G B)
    (g : ↥(B : Set (Fin n)) → Fin q → ℝ)
    (c : Fin q)
    (hfeas_c : ∃ τ', IsProperOn (SimpleGraph.induce {v | v ≠ u₀} (G.induce (B : Set (Fin n))))
      (fun v => if (G.induce (B : Set (Fin n))).Adj u₀ v.1 then (L v.1).erase c else L v.1) univ τ') :
    let H := G.induce (B : Set (Fin n))
    let V' := ↥{v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let H' := H.induce {v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let L_c : V' → Finset (Fin q) := fun v => if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
    let extend : (V' → Fin q) → ↥(B : Set (Fin n)) → Fin q := fun τ' v => if hv : v = u₀ then c else τ' ⟨v, hv⟩
    let F : (↥(B : Set (Fin n)) → Fin q) → ℝ := fun τ => ∑ ρ ∈ P, g ρ (τ ρ)
    let condF := nuExp H' L_c (fun τ' => F (extend τ'))
    let condG : ↥(B : Set (Fin n)) → ℝ := fun ρ => nuExp H' L_c (fun τ' => g ρ (extend τ' ρ))
    nuExp H' L_c (fun τ' => (F (extend τ') - condF) ^ 2) ≤
      (1 + δ₁) * ∑ ρ ∈ P, nuExp H' L_c (fun τ' => (g ρ (extend τ' ρ) - condG ρ) ^ 2) := by
  intro H V' H' L_c extend F condF condG
  let V_C : H'.ConnectedComponent → Type _ := fun C => ↥{v : V' | H'.connectedComponentMk v = C}
  let T_C : (C : H'.ConnectedComponent) → SimpleGraph (V_C C) := fun C =>
    H'.induce {v : V' | H'.connectedComponentMk v = C}
  let L_C : (C : H'.ConnectedComponent) → V_C C → Finset (Fin q) := fun C v => L_c v.1
  let P_C : (C : H'.ConnectedComponent) → Finset (V_C C) := fun C => univ.filter (fun v => v.1.1 ∈ P)
  let g_C : (C : H'.ConnectedComponent) → V_C C → Fin q → ℝ := fun C v col => g v.1.1 col
  let F_C : (C : H'.ConnectedComponent) → (V_C C → Fin q) → ℝ := fun C τ_C =>
    ∑ v ∈ P_C C, (g_C C v (τ_C v) - nuExp (T_C C) (L_C C) (fun τ_C' => g_C C v (τ_C' v)))
  have hfeas_comp : ∀ C, ∃ τ_C, IsProperOn (T_C C) (L_C C) univ τ_C := fun C => by
    rcases hfeas_c with ⟨τ', hτ'⟩
    exact ⟨fun v => τ' v.1, ⟨fun v _ => hτ'.1 v.1 (mem_univ _),
      fun v₁ _ v₂ _ hadj => hτ'.2.1 v₁.1 (mem_univ _) v₂.1 (mem_univ _) hadj,
      fun v hv => False.elim (hv (mem_univ _))⟩⟩
  have hFC0 : ∀ C : H'.ConnectedComponent, nuExp (T_C C) (L_C C) (F_C C) = 0 := fun C => by
    have hzt_pos : (0 : ℝ) < zTot (T_C C) (L_C C) univ := by
      exact_mod_cast zTot_pos_of_univ (T_C C) (L_C C) (hfeas_comp C) univ
    have hcard : (Fintype.card {τ_C : V_C C → Fin q // IsProperOn (T_C C) (L_C C) univ τ_C} : ℝ) =
        (zTot (T_C C) (L_C C) univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
    dsimp only [F_C, nuExp]
    rw [sum_comm]
    have h0 : ∑ x ∈ P_C C, ∑ τ_C : {τ_C : V_C C → Fin q // IsProperOn (T_C C) (L_C C) univ τ_C},
        (g_C C x (τ_C.1 x) - (∑ τ_C' : {τ_C' : V_C C → Fin q // IsProperOn (T_C C) (L_C C) univ τ_C'},
          g_C C x (τ_C'.1 x)) / (zTot (T_C C) (L_C C) univ : ℝ)) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
      field_simp [hzt_pos.ne']; ring
    rw [h0, zero_div]
  have hP_bi : P.erase u₀ = (univ : Finset H'.ConnectedComponent).biUnion (fun C => (P_C C).image (fun v => v.1.1)) := by
    ext ρ
    simp only [mem_erase, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hne, hρ⟩
      let vρ : V' := ⟨ρ, hne⟩
      refine ⟨H'.connectedComponentMk vρ, ⟨vρ, rfl⟩, ?_, rfl⟩
      simp only [P_C, mem_filter, mem_univ, true_and]; exact hρ
    · rintro ⟨C, v, hv, rfl⟩
      simp only [P_C, mem_filter, mem_univ, true_and] at hv
      exact ⟨v.1.2, hv⟩
  have hP_disj : Set.PairwiseDisjoint ((univ : Finset H'.ConnectedComponent) : Set H'.ConnectedComponent)
      (fun C => (P_C C).image (fun v => v.1.1)) := by
    intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ h1 h2
    rw [mem_image] at h1 h2
    rcases h1 with ⟨v₁, _, rfl⟩
    rcases h2 with ⟨v₂, _, heq⟩
    have hv_eq : v₁.1 = v₂.1 := Subtype.ext heq.symm
    exact hne (v₁.2.symm.trans (hv_eq ▸ v₂.2))
  have h_sum_bi : ∀ (K : ↥(B : Set (Fin n)) → ℝ),
      (∑ ρ ∈ P.erase u₀, K ρ) = ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C, K v.1.1 := by
    intro K
    rw [hP_bi, Finset.sum_biUnion hP_disj]
    refine sum_congr rfl fun C _ => ?_
    exact Finset.sum_image (fun v₁ _ v₂ _ h => Subtype.ext (Subtype.ext h))
  have hsum_F_eq : ∀ τ' : V' → Fin q,
      F (extend τ') = (if u₀ ∈ P then g u₀ c else 0) +
        ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C, g_C C v (τ' v.1) := by
    intro τ'
    have hF_split : F (extend τ') = (if u₀ ∈ P then g u₀ c else 0) +
        ∑ ρ ∈ P.erase u₀, g ρ (extend τ' ρ) := by
      dsimp only [F]
      by_cases hu : u₀ ∈ P
      · rw [if_pos hu, ← Finset.add_sum_erase P (fun ρ => g ρ (extend τ' ρ)) hu]
        simp [extend]
      · rw [if_neg hu, zero_add, Finset.erase_eq_of_notMem hu]
    rw [hF_split, h_sum_bi (fun ρ => g ρ (extend τ' ρ))]
    congr 1
    refine sum_congr rfl fun C _ => sum_congr rfl fun v _ => ?_
    have hne : v.1.1 ≠ u₀ := v.1.2
    simp [extend, hne, g_C]
  have hcond_single : ∀ (C : H'.ConnectedComponent) (v : V_C C),
      nuExp H' L_c (fun τ' => g_C C v (τ' v.1)) =
        nuExp (T_C C) (L_C C) (fun τ_C => g_C C v (τ_C v)) := fun C v =>
    nuExp_forest_single H' L_c hfeas_c C (fun τ_C => g_C C v (τ_C v))
  have hcondF_eq : condF = (if u₀ ∈ P then g u₀ c else 0) +
      ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C,
        nuExp (T_C C) (L_C C) (fun τ_C => g_C C v (τ_C v)) := by
    have hz_pos : (0 : ℝ) < zTot H' L_c univ := by exact_mod_cast zTot_pos_of_univ H' L_c hfeas_c univ
    have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' L_c univ τ'} : ℝ) =
        (zTot H' L_c univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
    dsimp only [condF, nuExp]
    have hsum_rw : (∑ τ' : {τ' : V' → Fin q // IsProperOn H' L_c univ τ'}, F (extend τ'.1)) =
        ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L_c univ τ'},
          ((if u₀ ∈ P then g u₀ c else 0) +
            ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C, g_C C v (τ'.1 v.1)) :=
      sum_congr rfl fun τ' _ => hsum_F_eq τ'.1
    rw [hsum_rw]
    simp_rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, add_div]
    congr 1
    · field_simp [hz_pos.ne']
    · rw [sum_comm, sum_div]
      refine sum_congr rfl fun C _ => ?_
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun v _ => hcond_single C v
  have hdiff_eq : ∀ τ' : V' → Fin q,
      F (extend τ') - condF = ∑ C : H'.ConnectedComponent, F_C C (fun v => τ' v.1) := fun τ' => by
    rw [hcondF_eq, hsum_F_eq τ']
    have h2 : ∑ C : H'.ConnectedComponent, F_C C (fun v => τ' v.1) =
        (∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C, g_C C v (τ' v.1)) -
        ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C,
          nuExp (T_C C) (L_C C) (fun τ_C => g_C C v (τ_C v)) := by
      simp_rw [F_C, sum_sub_distrib]
    linarith [h2]
  have hfor := nuExp_forest_cov H' L_c hfeas_c F_C hFC0
  have htree_bound : ∀ C : H'.ConnectedComponent,
      nuExp (T_C C) (L_C C) (fun τ_C => F_C C τ_C ^ 2) ≤
      (1 + δ₁) * ∑ v ∈ P_C C, nuExp (T_C C) (L_C C) (fun τ_C =>
        (g_C C v (τ_C v) - nuExp (T_C C) (L_C C) (fun τ_C' => g_C C v (τ_C' v))) ^ 2) := by
    intro C
    let val_C : V_C C → Fin n := fun v => v.1.1.1
    have hval_inj : Function.Injective val_C := fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h))
    have hvalB : ∀ v, val_C v ∈ B := fun v => v.1.1.2
    have hT_sub : ∀ x y, (T_C C).Adj x y → G.Adj (val_C x) (val_C y) := fun _ _ h => h
    have hL_deg_C : ∀ x y : V_C C, (T_C C).Adj x y → (G.degree (val_C x) : ℝ) ≤ deltaBar d η →
        a ≤ ((L_C C x).card : ℝ) - ((((T_C C).neighborFinset x).erase y).card : ℝ) :=
      fun x y _ hdeg => lemma_3_23_comp_deg_bound G B u₀ L d η a ha_pos hL_deg c C x y hdeg
    have hP_C_sub : ∀ v ∈ P_C C, val_C v ∈ ports G B := fun v hv =>
      hP_sub v.1.1 (mem_filter.mp hv).2
    exact nuExp_tree_cov_of_sub G hd1 hη_le hε hγ_pos hα hα_le hA_ge hS hB val_C hval_inj hvalB
      (T_C C) (hTreeC C) hT_sub (L_C C) (hfeas_comp C) ha_pos ha_half ha_ge_8 hL_deg_C
      hδ_th hΘ_le (P_C C) hP_C_sub (g_C C)
  have hLHS_eq : nuExp H' L_c (fun τ' => (F (extend τ') - condF) ^ 2) =
      ∑ C : H'.ConnectedComponent, nuExp (T_C C) (L_C C) (fun τ_C => F_C C τ_C ^ 2) := by
    calc nuExp H' L_c (fun τ' => (F (extend τ') - condF) ^ 2)
        = nuExp H' L_c (fun τ' => (∑ C : H'.ConnectedComponent, F_C C (fun v => τ' v.1)) ^ 2) := by
            congr 1; ext τ'; rw [hdiff_eq]
      _ = ∑ C : H'.ConnectedComponent, nuExp (T_C C) (L_C C) (fun τ_C => F_C C τ_C ^ 2) := hfor
  have hRHS_eq : ∀ C : H'.ConnectedComponent, ∀ v ∈ P_C C,
      nuExp (T_C C) (L_C C) (fun τ_C => (g_C C v (τ_C v) - nuExp (T_C C) (L_C C) (fun τ_C' => g_C C v (τ_C' v))) ^ 2) =
      nuExp H' L_c (fun τ' => (g v.1.1 (extend τ' v.1.1) - condG v.1.1) ^ 2) := by
    intro C v _
    have hcond_v : condG v.1.1 = nuExp (T_C C) (L_C C) (fun τ_C' => g_C C v (τ_C' v)) := by
      dsimp only [condG]
      have h_ext : ∀ τ' : V' → Fin q, g v.1.1 (extend τ' v.1.1) = g_C C v (τ' v.1) := fun τ' => by
        have hne : v.1.1 ≠ u₀ := v.1.2
        simp [extend, hne, g_C]
      simp_rw [h_ext]
      exact hcond_single C v
    rw [← hcond_v]
    symm
    calc nuExp H' L_c (fun τ' => (g v.1.1 (extend τ' v.1.1) - condG v.1.1) ^ 2)
        = nuExp H' L_c (fun τ' => (g_C C v (τ' v.1) - condG v.1.1) ^ 2) := by
            congr 1; ext τ'; have hne : v.1.1 ≠ u₀ := v.1.2; simp [extend, hne, g_C]
      _ = nuExp (T_C C) (L_C C) (fun τ_C => (g_C C v (τ_C v) - condG v.1.1) ^ 2) :=
            nuExp_forest_single H' L_c hfeas_c C (fun τ_C => (g_C C v (τ_C v) - condG v.1.1) ^ 2)
  have hsum_P_C : ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C,
        nuExp H' L_c (fun τ' => (g v.1.1 (extend τ' v.1.1) - condG v.1.1) ^ 2) ≤
      ∑ ρ ∈ P, nuExp H' L_c (fun τ' => (g ρ (extend τ' ρ) - condG ρ) ^ 2) := by
    rw [← h_sum_bi (fun ρ => nuExp H' L_c (fun τ' => (g ρ (extend τ' ρ) - condG ρ) ^ 2))]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
      nuExp_nonneg _ _ fun _ => sq_nonneg _
  have h1δ_nn : 0 ≤ 1 + δ₁ := by
    have hΘ_nn : 0 ≤ Real.sqrt (92 * d ^ (-γ)) := Real.sqrt_nonneg _
    nlinarith [hδ_th, hΘ_nn]
  have h_mid1 : ∑ C : H'.ConnectedComponent, nuExp (T_C C) (L_C C) (fun τ_C => F_C C τ_C ^ 2) ≤
      (1 + δ₁) * ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C,
        nuExp (T_C C) (L_C C) (fun τ_C =>
          (g_C C v (τ_C v) - nuExp (T_C C) (L_C C) (fun τ_C' => g_C C v (τ_C' v))) ^ 2) := by
    rw [mul_sum]
    exact sum_le_sum fun C _ => htree_bound C
  have h_mid2 : (∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C,
        nuExp (T_C C) (L_C C) (fun τ_C =>
          (g_C C v (τ_C v) - nuExp (T_C C) (L_C C) (fun τ_C' => g_C C v (τ_C' v))) ^ 2)) =
      ∑ C : H'.ConnectedComponent, ∑ v ∈ P_C C,
        nuExp H' L_c (fun τ' => (g v.1.1 (extend τ' v.1.1) - condG v.1.1) ^ 2) :=
    sum_congr rfl fun C _ => sum_congr rfl (hRHS_eq C)
  rw [hLHS_eq]
  exact le_trans h_mid1 (by rw [h_mid2]; exact mul_le_mul_of_nonneg_left hsum_P_C h1δ_nn)

private lemma lemma_3_23_term1 {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    {d η A C_w D ε γ δ₁ : ℝ} {S : Finset (Fin n)}
    (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (hα : 1 < alphaW C_w d) (hα_le : alphaW C_w d ≤ d ^ (γ / 4))
    (hA_ge : 4 / γ + 10 ≤ A + 1) (hS : IsValidPartition G d η A C_w D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) (hUni : IsUnicyclicBlock G B)
    (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree)
    (hTH : T ≤ G.induce (B : Set (Fin n)))
    {u₁ u₂ u₀ : ↥(B : Set (Fin n))}
    (hadj_H : (G.induce (B : Set (Fin n))).Adj u₁ u₂)
    (hadj_iff : ∀ x y, (G.induce (B : Set (Fin n))).Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    (hu₀ : u₀ ∈ (treePath T hT u₁ u₂).support)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hfeas_H : ∃ τ, IsProperOn (G.induce (B : Set (Fin n))) L univ τ)
    {a : ℝ} (ha_pos : 0 < a) (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset v).card : ℝ))
    (hδ_th : 4 * Real.sqrt (92 * d ^ (-γ)) + 4 * (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ δ₁)
    (hΘ_le : (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ 1 / 4)
    (P : Finset ↥(B : Set (Fin n))) (hP_sub : ∀ ρ ∈ P, ρ.1 ∈ ports G B)
    (g : ↥(B : Set (Fin n)) → Fin q → ℝ) :
    let H := G.induce (B : Set (Fin n))
    let V' := ↥{v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let H' := H.induce {v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let L_c : Fin q → V' → Finset (Fin q) := fun c v =>
      if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
    let extend : Fin q → (V' → Fin q) → ↥(B : Set (Fin n)) → Fin q := fun c τ' v =>
      if hv : v = u₀ then c else τ' ⟨v, hv⟩
    let p₀ : Fin q → ℝ := piSub H L univ u₀
    let F : (↥(B : Set (Fin n)) → Fin q) → ℝ := fun τ => ∑ ρ ∈ P, g ρ (τ ρ)
    let condF : Fin q → ℝ := fun c =>
      if 0 < zCard H L univ u₀ c then nuExp H' (L_c c) (fun τ' => F (extend c τ')) else 0
    let condG : ↥(B : Set (Fin n)) → Fin q → ℝ := fun ρ c =>
      if 0 < zCard H L univ u₀ c then nuExp H' (L_c c) (fun τ' => g ρ (extend c τ' ρ)) else 0
    ∑ c : Fin q, p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condF c) ^ 2) ≤
      (1 + δ₁) * ∑ ρ ∈ P, ∑ c : Fin q, p₀ c *
        nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - condG ρ c) ^ 2) := by
  intro H V' H' L_c extend p₀ F condF condG
  have hcomp := components_of_erase_tree_and_deg G B hUni T hT hTH hadj_H hadj_iff hu₀
  have htv := nuExp_total_variance H L hfeas_H u₀ F
  have h1δ_nn : 0 ≤ 1 + δ₁ := by
    have hΘ_nn : 0 ≤ Real.sqrt (92 * d ^ (-γ)) := Real.sqrt_nonneg _
    nlinarith [hδ_th, hΘ_nn]
  have hterm_c : ∀ c : Fin q,
      p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condF c) ^ 2) ≤
      (1 + δ₁) * ∑ ρ ∈ P, p₀ c *
        nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - condG ρ c) ^ 2) := by
    intro c
    by_cases hzc : 0 < zCard H L univ u₀ c
    · have hfeas_c : ∃ τ', IsProperOn H' (L_c c) univ τ' := (htv.1 c hzc).2.1
      have hp0_nn : 0 ≤ p₀ c := piSub_nonneg H L univ u₀ c
      have h_in := lemma_3_23_term1_c G hd1 hη_le hε hγ_pos hα hα_le hA_ge hS hB u₀ hcomp.1
        L ha_pos ha_half ha_ge_8 hL_deg hδ_th hΘ_le P hP_sub g c hfeas_c
      dsimp only [condF, condG]
      rw [if_pos hzc]
      simp_rw [if_pos hzc]
      calc p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - nuExp H' (L_c c) (fun τ' => F (extend c τ'))) ^ 2)
          ≤ p₀ c * ((1 + δ₁) * ∑ ρ ∈ P, nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - nuExp H' (L_c c) (fun τ' => g ρ (extend c τ' ρ))) ^ 2)) :=
            mul_le_mul_of_nonneg_left h_in hp0_nn
        _ = (1 + δ₁) * ∑ ρ ∈ P, p₀ c * nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - nuExp H' (L_c c) (fun τ' => g ρ (extend c τ' ρ))) ^ 2) := by
            rw [mul_left_comm (p₀ c) (1 + δ₁), mul_sum]
    · have hp0 : p₀ c = 0 := by
        dsimp only [p₀, piSub]
        rw [Nat.eq_zero_of_not_pos hzc, Nat.cast_zero, zero_div]
      simp_rw [hp0, zero_mul, sum_const_zero, mul_zero, le_rfl]
  calc ∑ c : Fin q, p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condF c) ^ 2)
      ≤ ∑ c : Fin q, (1 + δ₁) * ∑ ρ ∈ P, p₀ c *
          nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - condG ρ c) ^ 2) := sum_le_sum fun c _ => hterm_c c
    _ = (1 + δ₁) * ∑ c : Fin q, ∑ ρ ∈ P, p₀ c *
          nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - condG ρ c) ^ 2) := (mul_sum ..).symm
    _ = (1 + δ₁) * ∑ ρ ∈ P, ∑ c : Fin q, p₀ c *
          nuExp H' (L_c c) (fun τ' => (g ρ (extend c τ' ρ) - condG ρ c) ^ 2) := by rw [sum_comm]

private lemma nuExp_cut_pushforward {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H : SimpleGraph V) (L : V → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn H L univ τ)
    (U₁ U₂ : Finset V) (hdisj : Disjoint U₁ U₂) (huniv : U₁ ∪ U₂ = univ)
    {u v : V} (hu1 : u ∈ U₁) (hv2 : v ∈ U₂) (hadj : H.Adj u v)
    (hcut : ∀ x ∈ U₁, ∀ y ∈ U₂, H.Adj x y → x = u ∧ y = v)
    (F_U1 : (V → Fin q) → ℝ) (hF1_dep : ∀ τ, F_U1 (fun w => if w ∈ U₁ then τ w else 0) = F_U1 τ)
    (H_U2 : (V → Fin q) → ℝ) (hH2_dep : ∀ τ, H_U2 (fun w => if w ∈ U₂ then τ w else 0) = H_U2 τ) :
    let f_u : Fin q → ℝ := fun c =>
      if 0 < zCard H L U₁ u c then
        (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, F_U1 τ₁.1) /
          (zCard H L U₁ u c : ℝ)
      else 0
    nuExp H L (fun τ => f_u (τ u)) = nuExp H L F_U1 ∧
    nuExp H L (fun τ => f_u (τ u) ^ 2) ≤ nuExp H L (fun τ => F_U1 τ ^ 2) ∧
    nuExp H L (fun τ => F_U1 τ * H_U2 τ) = nuExp H L (fun τ => f_u (τ u) * H_U2 τ) := by
  intro f_u
  let e : {τ : V → Fin q // IsProperOn H L univ τ} ≃
      {p : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁} ×
           {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂} // p.1.1 u ≠ p.2.1 v} :=
    { toFun := fun x =>
        let τ := x.1
        let hτ := x.2
        let τ₁ : V → Fin q := fun w => if w ∈ U₁ then τ w else 0
        let τ₂ : V → Fin q := fun w => if w ∈ U₂ then τ w else 0
        ⟨⟨⟨τ₁, fun z hz => by simp only [τ₁, hz, ↓reduceIte]; exact hτ.1 z (mem_univ _),
             fun z₁ hz₁ z₂ hz₂ hadj' => by simp only [τ₁, hz₁, hz₂, ↓reduceIte]; exact hτ.2.1 z₁ (mem_univ _) z₂ (mem_univ _) hadj',
             fun z hz => by simp [τ₁, hz]⟩,
          ⟨τ₂, fun z hz => by simp only [τ₂, hz, ↓reduceIte]; exact hτ.1 z (mem_univ _),
             fun z₁ hz₁ z₂ hz₂ hadj' => by simp only [τ₂, hz₁, hz₂, ↓reduceIte]; exact hτ.2.1 z₁ (mem_univ _) z₂ (mem_univ _) hadj',
             fun z hz => by simp [τ₂, hz]⟩⟩,
         by
           simp only [τ₁, τ₂, hu1, hv2, ↓reduceIte]
           exact hτ.2.1 u (mem_univ _) v (mem_univ _) hadj⟩
      invFun := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ =>
        let τ : V → Fin q := fun w => if w ∈ U₁ then τ₁ w else τ₂ w
        ⟨τ,
          ⟨fun x _ => by
            by_cases hx1 : x ∈ U₁
            · simp only [τ, hx1, ↓reduceIte]; exact hτ₁.1 x hx1
            · have hx2 : x ∈ U₂ := by
                have hxU : x ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                exact (mem_union.mp hxU).resolve_left hx1
              simp only [τ, hx1, ↓reduceIte]; exact hτ₂.1 x hx2,
           fun x _ y _ hadj' => by
             by_cases hx1 : x ∈ U₁ <;> by_cases hy1 : y ∈ U₁
             · simp only [τ, hx1, hy1, ↓reduceIte]; exact hτ₁.2.1 x hx1 y hy1 hadj'
             · have hy2 : y ∈ U₂ := by
                 have hyU : y ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hyU).resolve_left hy1
               have hc := hcut x hx1 y hy2 hadj'
               simp only [τ, hx1, hy1, ↓reduceIte]
               rw [hc.1, hc.2]; exact hne
             · have hx2 : x ∈ U₂ := by
                 have hxU : x ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hxU).resolve_left hx1
               have hc := hcut y hy1 x hx2 hadj'.symm
               simp only [τ, hx1, hy1, ↓reduceIte]
               rw [hc.1, hc.2]; exact hne.symm
             · have hx2 : x ∈ U₂ := by
                 have hxU : x ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hxU).resolve_left hx1
               have hy2 : y ∈ U₂ := by
                 have hyU : y ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
                 exact (mem_union.mp hyU).resolve_left hy1
               simp only [τ, hx1, hy1, ↓reduceIte]; exact hτ₂.2.1 x hx2 y hy2 hadj',
           fun x hx => False.elim (hx (mem_univ _))⟩⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        refine Subtype.ext (funext fun w => ?_)
        by_cases hw1 : w ∈ U₁
        · simp [hw1]
        · have hw2 : w ∈ U₂ := by
            have hwU : w ∈ U₁ ∪ U₂ := by rw [huniv]; exact mem_univ _
            exact (mem_union.mp hwU).resolve_left hw1
          simp [hw1, hw2]
      right_inv := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ => by
        refine Subtype.ext (Prod.ext (Subtype.ext (funext fun w => ?_)) (Subtype.ext (funext fun w => ?_)))
        · by_cases hw1 : w ∈ U₁
          · simp [hw1]
          · simp [hw1, hτ₁.2.2 w hw1]
        · by_cases hw2 : w ∈ U₂
          · have hw1 : w ∉ U₁ := Finset.disjoint_right.mp hdisj hw2
            simp [hw1, hw2]
          · simp [hw2, hτ₂.2.2 w hw2] }
  let e2 : {p : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁} ×
                {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂} // p.1.1 u ≠ p.2.1 v} ≃
      Σ c : Fin q, Σ c' : {c' : Fin q // c' ≠ c},
        {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c} ×
        {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'.1} :=
    { toFun := fun ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, hne⟩ =>
        ⟨τ₁ u, ⟨τ₂ v, hne.symm⟩, ⟨⟨τ₁, hτ₁, rfl⟩, ⟨τ₂, hτ₂, rfl⟩⟩⟩
      invFun := fun ⟨c, ⟨c', hne⟩, ⟨⟨τ₁, hτ₁, h1⟩, ⟨τ₂, hτ₂, h2⟩⟩⟩ =>
        ⟨⟨⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩, by change τ₁ u ≠ τ₂ v; rw [h1, h2]; exact hne.symm⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨c, ⟨c', hne⟩, ⟨⟨τ₁, hτ₁, h1⟩, ⟨τ₂, hτ₂, h2⟩⟩⟩ => by
        dsimp at h1 h2 ⊢; cases h1; cases h2; rfl }
  have hsum_gen : ∀ (G₁ G₂ : (V → Fin q) → ℝ),
      (∀ τ, G₁ (fun w => if w ∈ U₁ then τ w else 0) = G₁ τ) →
      (∀ τ, G₂ (fun w => if w ∈ U₂ then τ w else 0) = G₂ τ) →
      (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, G₁ τ.1 * G₂ τ.1) =
        ∑ c : Fin q,
          (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, G₁ τ₁.1) *
          (∑ c' : {c' : Fin q // c' ≠ c},
            ∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'.1}, G₂ τ₂.1) := by
    intro G₁ G₂ h1 h2
    rw [Fintype.sum_equiv (e.trans e2) (fun τ => G₁ τ.1 * G₂ τ.1)
      (fun x => G₁ x.2.2.1.1 * G₂ x.2.2.2.1) (fun τ => by
        change G₁ τ.1 * G₂ τ.1 = G₁ (fun w => if w ∈ U₁ then τ.1 w else 0) * G₂ (fun w => if w ∈ U₂ then τ.1 w else 0)
        rw [h1 τ.1, h2 τ.1]), Fintype.sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_sigma]
    have h_inner : ∀ c' : {c' : Fin q // c' ≠ c},
        (∑ x : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c} ×
               {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'.1},
          G₁ x.1.1 * G₂ x.2.1) =
        (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, G₁ τ₁.1) *
        (∑ τ₂ : {τ₂ : V → Fin q // IsProperOn H L U₂ τ₂ ∧ τ₂ v = c'.1}, G₂ τ₂.1) := fun c' => by
      rw [Fintype.sum_prod_type, sum_mul]
      refine sum_congr rfl fun τ₁ _ => ?_
      rw [mul_sum]
    simp_rw [h_inner, ← mul_sum]
  have h_fu_eq : ∀ (c : Fin q),
      (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u)) =
      (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, F_U1 τ₁.1) := by
    intro c
    by_cases hzc : 0 < zCard H L U₁ u c
    · have h1 : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u)) =
          (zCard H L U₁ u c : ℝ) * f_u c := by
        have ht : ∀ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u) = f_u c :=
          fun τ₁ => by rw [τ₁.2.2]
        simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
      rw [h1]
      dsimp only [f_u]; rw [if_pos hzc]
      have hzc_r : (zCard H L U₁ u c : ℝ) ≠ 0 := by exact_mod_cast hzc.ne'
      field_simp [hzc_r]
    · have hzc0 : zCard H L U₁ u c = 0 := Nat.eq_zero_of_not_pos hzc
      have hcard0 : Fintype.card {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c} = 0 := by
        rw [← Nat.card_eq_fintype_card, ← zCard, hzc0]
      have : IsEmpty {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c} :=
        Fintype.card_eq_zero_iff.mp hcard0
      have h0L : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u)) = 0 :=
        Fintype.sum_empty _
      have h0R : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, F_U1 τ₁.1) = 0 :=
        Fintype.sum_empty _
      rw [h0L, h0R]
  have h_fu_dep : ∀ τ : V → Fin q, f_u ((fun w => if w ∈ U₁ then τ w else 0) u) = f_u (τ u) := fun τ => by
    simp [hu1]
  have h_fu_sq_dep : ∀ τ : V → Fin q, f_u ((fun w => if w ∈ U₁ then τ w else 0) u) ^ 2 = f_u (τ u) ^ 2 := fun τ => by
    simp [hu1]
  have h_F1_sq_dep : ∀ τ : V → Fin q, F_U1 (fun w => if w ∈ U₁ then τ w else 0) ^ 2 = F_U1 τ ^ 2 := fun τ => by
    rw [hF1_dep]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [nuExp]
    have hL := hsum_gen (fun τ => f_u (τ u)) (fun _ => 1) h_fu_dep (fun _ => rfl)
    have hR := hsum_gen F_U1 (fun _ => 1) hF1_dep (fun _ => rfl)
    simp only [mul_one] at hL hR
    rw [hL, hR]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [h_fu_eq c]
  · dsimp only [nuExp]
    have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas univ
    refine div_le_div_of_nonneg_right ?_ hz_pos.le
    have hL := hsum_gen (fun τ => f_u (τ u) ^ 2) (fun _ => 1) h_fu_sq_dep (fun _ => rfl)
    have hR := hsum_gen (fun τ => F_U1 τ ^ 2) (fun _ => 1) h_F1_sq_dep (fun _ => rfl)
    simp only [mul_one] at hL hR
    rw [hL, hR]
    refine sum_le_sum fun c _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_one)
    by_cases hzc : 0 < zCard H L U₁ u c
    · have h1 : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u) ^ 2) =
          (zCard H L U₁ u c : ℝ) * f_u c ^ 2 := by
        have ht : ∀ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u) ^ 2 = f_u c ^ 2 :=
          fun τ₁ => by rw [τ₁.2.2]
        simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
      rw [h1]
      dsimp only [f_u]; rw [if_pos hzc]
      have hzc_r : (zCard H L U₁ u c : ℝ) ≠ 0 := by exact_mod_cast hzc.ne'
      have hzc_pos : (0 : ℝ) < zCard H L U₁ u c := by exact_mod_cast hzc
      let S1 : ℝ := ∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, F_U1 τ₁.1
      let S2 : ℝ := ∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, F_U1 τ₁.1 ^ 2
      have hcs : S1 ^ 2 ≤ (zCard H L U₁ u c : ℝ) * S2 := by
        have hcs0 := sq_sum_le_card_mul_sum_sq
          (s := (univ : Finset {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}))
          (f := fun τ₁ => F_U1 τ₁.1)
        rw [card_univ, ← Nat.card_eq_fintype_card, ← zCard] at hcs0
        exact hcs0
      change (zCard H L U₁ u c : ℝ) * (S1 / (zCard H L U₁ u c : ℝ)) ^ 2 ≤ S2
      rw [div_pow]
      have h_eq : (zCard H L U₁ u c : ℝ) * (S1 ^ 2 / (zCard H L U₁ u c : ℝ) ^ 2) =
          S1 ^ 2 / (zCard H L U₁ u c : ℝ) := by field_simp [hzc_r]
      rw [h_eq, div_le_iff₀ hzc_pos]
      linarith [hcs]
    · have hzc0 : zCard H L U₁ u c = 0 := Nat.eq_zero_of_not_pos hzc
      have hcard0 : Fintype.card {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c} = 0 := by
        rw [← Nat.card_eq_fintype_card, ← zCard, hzc0]
      have : IsEmpty {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c} :=
        Fintype.card_eq_zero_iff.mp hcard0
      have h0L : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, f_u (τ₁.1 u) ^ 2) = 0 :=
        Fintype.sum_empty _
      have h0R : (∑ τ₁ : {τ₁ : V → Fin q // IsProperOn H L U₁ τ₁ ∧ τ₁ u = c}, F_U1 τ₁.1 ^ 2) = 0 :=
        Fintype.sum_empty _
      rw [h0L, h0R]
  · dsimp only [nuExp]
    have hL := hsum_gen F_U1 H_U2 hF1_dep hH2_dep
    have hR := hsum_gen (fun τ => f_u (τ u)) H_U2 h_fu_dep hH2_dep
    rw [hL, hR]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [h_fu_eq c]















-- Step 11d-1: Subtree bridge cut and Case 1 (all cycle vertices are hubs)
private lemma subtree_cut_of_not_mem_pcyc {V : Type*} [Fintype V] [DecidableEq V]
    (H T : SimpleGraph V) (hT : T.IsTree) {u₁ u₂ : V}
    (hadj_iff : ∀ x y, H.Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    {x y : V} (hadj : T.Adj x y)
    (hu1 : u₁ ∈ subTree T hT x y)
    (hy_not : y ∉ (treePath T hT u₁ u₂).support) :
    u₂ ∈ subTree T hT x y ∧
    (∀ a ∈ subTree T hT x y, ∀ b ∈ subTree T hT y x, H.Adj a b → a = x ∧ b = y) := by
  have hpart := subTree_partition T hT hadj
  have hu2 : u₂ ∈ subTree T hT x y := by
    by_contra hnot
    have hu2_in_yx : u₂ ∈ subTree T hT y x := by
      have hu := hpart.2
      exact (mem_union.mp (hu ▸ mem_univ u₂)).resolve_left hnot
    have hx_not_yu2 : x ∉ (treePath T hT y u₂).support := (mem_filter.mp hu2_in_yx).2
    let p1 : T.Walk u₁ y := (treePath T hT x u₁).reverse.concat hadj
    let p2 : T.Walk y u₂ := treePath T hT y u₂
    let p : T.Walk u₁ u₂ := p1.append p2
    have hdisj_xy : List.Disjoint (treePath T hT x u₁).reverse.support (treePath T hT y u₂).support := by
      intro w hw1 hw2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
      have hw1_sub : w ∈ subTree T hT x y := subTree_mem_of_mem_path T hT hu1 hw1
      have hw2_sub : w ∈ subTree T hT y x :=
        subTree_mem_of_mem_path T hT hu2_in_yx hw2
      exact Finset.disjoint_left.mp hpart.1 hw1_sub hw2_sub
    have hp_nd : p.support.Nodup := by
      have h1_supp : p1.support = (treePath T hT x u₁).reverse.support ++ [y] :=
        SimpleGraph.Walk.support_concat _ _
      have h2_nd : p2.support.Nodup := (treePath_isPath T hT y u₂).support_nodup
      have h1_nd : (treePath T hT x u₁).reverse.support.Nodup :=
        (treePath_isPath T hT x u₁).reverse.support_nodup
      have h_app_supp : p.support = (treePath T hT x u₁).reverse.support ++ p2.support := by
        have hs := SimpleGraph.Walk.support_append p1 p2
        rw [h1_supp] at hs
        simpa [p, p1, p2] using hs
      rw [h_app_supp]
      exact h1_nd.append h2_nd hdisj_xy
    have hp_path : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr hp_nd
    have hp_eq : p = treePath T hT u₁ u₂ := treePath_eq_of_isPath T hT p hp_path
    apply hy_not
    rw [← hp_eq]
    have hs := SimpleGraph.Walk.support_append p1 p2
    have h1_supp : p1.support = (treePath T hT x u₁).reverse.support ++ [y] :=
      SimpleGraph.Walk.support_concat _ _
    rw [hs]
    exact List.mem_append_left _ p1.end_mem_support
  refine ⟨hu2, fun a ha b hb hab => ?_⟩
  rcases (hadj_iff a b).mp hab with hTab | hseq
  · exact subTree_adj_only_root T hT hadj ha hb hTab
  · exfalso
    rw [Sym2.eq_iff] at hseq
    rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hpart.1 hu2 hb
    · exact Finset.disjoint_left.mp hpart.1 hu1 hb

private lemma tree_hcut_piSub_le {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (d η a : ℝ) (ha_pos : 0 < a)
    (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn (G.induce (B : Set (Fin n))) L univ τ)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset v).card : ℝ)) :
    let H := G.induce (B : Set (Fin n))
    let M : ↥(B : Set (Fin n)) → ℝ := fun v => if (G.degree v.1 : ℝ) ≤ deltaBar d η then a⁻¹ else 1
    ∀ x y : ↥(B : Set (Fin n)), T.Adj x y →
      (∀ a' ∈ subTree T hT x y, ∀ b' ∈ subTree T hT y x, H.Adj a' b' → a' = x ∧ b' = y) →
      (∀ c, piSub H L (subTree T hT x y) x c ≤ M x) ∧
      (∀ c, piSub H L (subTree T hT y x) y c ≤ M y) := by
  intro H M x y hadj _
  have h1 : ∀ u v : ↥(B : Set (Fin n)), T.Adj u v →
      ∀ c, piSub H L (subTree T hT u v) u c ≤ M u := fun u v huv c => by
    dsimp only [M]
    split_ifs with hdeg
    · refine piSub_le_inv_a H L hfeas (subTree T hT u v) (mem_subTree_self T hT huv.ne) ha_pos ?_ c
      have hu_deg : a ≤ ((L u).card : ℝ) - ((H.neighborFinset u).card : ℝ) := hL_deg u hdeg
      calc a ≤ ((L u).card : ℝ) - ((H.neighborFinset u).card : ℝ) := hu_deg
        _ ≤ ((L u).card : ℝ) - (((H.neighborFinset u).filter (· ∈ subTree T hT u v)).card : ℝ) := by
            refine sub_le_sub_left ?_ _
            exact_mod_cast Finset.card_filter_le (H.neighborFinset u) _
    · rw [← piSub_sum_one H L hfeas (subTree T hT u v) u]
      exact single_le_sum (fun col _ => piSub_nonneg H L (subTree T hT u v) u col) (mem_univ c)
  exact ⟨h1 x y hadj, h1 y x hadj.symm⟩

private lemma lemma_3_23_case1 {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    {d η A C_w D ε γ : ℝ} {S : Finset (Fin n)}
    (hd2 : 2 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (hα : 1 < alphaW C_w d) (hα_le : alphaW C_w d ≤ d ^ (γ / 4))
    (hA_ge : 4 / γ + 10 ≤ A + 1) (hS : IsValidPartition G d η A C_w D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S)
    (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree)
    (hTH : T ≤ G.induce (B : Set (Fin n)))
    {u₁ u₂ : ↥(B : Set (Fin n))}
    (hadj_iff : ∀ x y, (G.induce (B : Set (Fin n))).Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    (hV_cyc_hub : ∀ z ∈ (treePath T hT u₁ u₂).support.toFinset, deltaBar d η < (G.degree z.1 : ℝ))
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hfeas_H : ∃ τ, IsProperOn (G.induce (B : Set (Fin n))) L univ τ)
    {a : ℝ} (ha_pos : 0 < a) (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset v).card : ℝ))
    (hΘ_le2 : (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ 1 / 2)
    (P : Finset ↥(B : Set (Fin n))) (hP_sub : ∀ ρ ∈ P, ρ.1 ∈ ports G B)
    (g : ↥(B : Set (Fin n)) → Fin q → ℝ) :
    let H := G.induce (B : Set (Fin n))
    let V' := ↥{v : ↥(B : Set (Fin n)) | v ≠ u₁}
    let H' := H.induce {v : ↥(B : Set (Fin n)) | v ≠ u₁}
    let L_c : Fin q → V' → Finset (Fin q) := fun c v =>
      if H.Adj u₁ v.1 then (L v.1).erase c else L v.1
    let extend : Fin q → (V' → Fin q) → ↥(B : Set (Fin n)) → Fin q := fun c τ' v =>
      if hv : v = u₁ then c else τ' ⟨v, hv⟩
    let g_cent : ↥(B : Set (Fin n)) → Fin q → ℝ := fun v col =>
      g v col - nuExp H L (fun τ => g v (τ v))
    let condG : ↥(B : Set (Fin n)) → Fin q → ℝ := fun ρ c =>
      if 0 < zCard H L univ u₁ c then nuExp H' (L_c c) (fun τ' => g_cent ρ (extend c τ' ρ)) else 0
    let Θ : ℝ := Real.sqrt (92 * d ^ (-γ))
    nuExp H L (fun τ => (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2) ≤
      (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) *
        ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
  intro H V' H' L_c extend g_cent condG Θ
  have hd1 : 1 ≤ d := by linarith
  have hd_pos : 0 < d := by linarith
  let V_cyc : Finset ↥(B : Set (Fin n)) := (treePath T hT u₁ u₂).support.toFinset
  let M : ↥(B : Set (Fin n)) → ℝ := fun v => if (G.degree v.1 : ℝ) ≤ deltaBar d η then a⁻¹ else 1
  have hM_nn : ∀ v, 0 ≤ M v := fun v => by
    dsimp only [M]; split_ifs; exact inv_nonneg.mpr ha_pos.le; exact zero_le_one
  have hA_gt1 : 1 < A := by
    have h4g : 0 < 4 / γ := by positivity
    linarith [hA_ge, h4g]
  have hρ_notin_cyc : ∀ ρ ∈ P, ρ ∉ V_cyc := fun ρ hρ hmem => by
    have h1 := port_not_hub G hd_pos hα hA_gt1 hS hB (hP_sub ρ hρ)
    have h2 := hV_cyc_hub ρ hmem
    linarith
  have hz_exists : ∀ ρ ∈ P, ∃ z ∈ V_cyc,
      z ∈ (treePath T hT u₁ ρ).support ∧
      (∀ w ∈ (treePath T hT z ρ).support, w ≠ z → w ∉ V_cyc) := by
    intro ρ hρ
    let Anc := (treePath T hT u₁ ρ).support.toFinset ∩ V_cyc
    have hu1_Anc : u₁ ∈ Anc := mem_inter.mpr
      ⟨List.mem_toFinset.mpr (treePath T hT u₁ ρ).start_mem_support,
       List.mem_toFinset.mpr (treePath T hT u₁ u₂).start_mem_support⟩
    obtain ⟨z, hz_Anc, hz_max⟩ := Finset.exists_max_image Anc (fun w => (treePath T hT u₁ w).length) ⟨u₁, hu1_Anc⟩
    rw [mem_inter, List.mem_toFinset] at hz_Anc
    refine ⟨z, hz_Anc.2, hz_Anc.1, fun w hw hw_ne hw_cyc => ?_⟩
    have hp_app : treePath T hT u₁ ρ = (treePath T hT u₁ z).append (treePath T hT z ρ) := by
      have hp_is := treePath_isPath T hT u₁ ρ
      have h1 := treePath_eq_of_isPath T hT _ (hp_is.takeUntil hz_Anc.1)
      have h2 := treePath_eq_of_isPath T hT _ (hp_is.dropUntil hz_Anc.1)
      rw [← h1, ← h2]
      exact (SimpleGraph.Walk.take_spec (treePath T hT u₁ ρ) hz_Anc.1).symm
    have hw_in_u1ρ : w ∈ (treePath T hT u₁ ρ).support := by
      rw [hp_app, SimpleGraph.Walk.support_append, List.mem_append]
      by_cases hwz : w = z
      · subst hwz; left; exact (treePath T hT u₁ w).end_mem_support
      · right
        have h_cons : ∃ (v1 : ↥(B : Set (Fin n))) (hadj : T.Adj z v1) (p' : T.Walk v1 ρ),
            treePath T hT z ρ = SimpleGraph.Walk.cons hadj p' := by
          cases hpzr : (treePath T hT z ρ : T.Walk z ρ) with
          | nil => exact False.elim (hwz (by simpa [hpzr] using hw))
          | @cons _ v1 _ hadj p' => exact ⟨v1, hadj, p', rfl⟩
        rcases h_cons with ⟨v1, hadj, p', hpzr⟩
        rw [hpzr, SimpleGraph.Walk.support_cons, List.tail_cons]
        rw [hpzr, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        exact hw.resolve_left hwz
    have hw_Anc : w ∈ Anc := mem_inter.mpr ⟨List.mem_toFinset.mpr hw_in_u1ρ, hw_cyc⟩
    have hp_u1w : treePath T hT u₁ w = (treePath T hT u₁ z).append (treePath T hT z w) := by
      have hp_is := treePath_isPath T hT u₁ ρ
      have hw_in_take : w ∈ (treePath T hT u₁ ρ).support := hw_in_u1ρ
      -- Better: (treePath T hT u₁ z).append (treePath T hT z w) is a subpath of (treePath T hT u₁ ρ).takeUntil w, hence IsPath!
      have hp_zw_sub : (treePath T hT z w).support ⊆ (treePath T hT z ρ).support := by
        have hdrop := (treePath_isPath T hT z ρ).takeUntil hw
        have h1 := treePath_eq_of_isPath T hT _ hdrop
        rw [← h1]
        intro x hx
        have hs := congrArg SimpleGraph.Walk.support ((treePath T hT z ρ).take_spec hw)
        rw [SimpleGraph.Walk.support_append] at hs
        rw [← hs]
        exact List.mem_append_left _ hx
      have h_disj : List.Disjoint (treePath T hT u₁ z).support (treePath T hT z w).support.tail := by
        intro x hx1 hx2
        have hx2' : x ∈ (treePath T hT z ρ).support.tail := by
          have hx_in := hp_zw_sub (List.mem_of_mem_tail hx2)
          have hne_z : x ≠ z := by
            have hnd := (treePath_isPath T hT z w).support_nodup
            intro hxz
            have hx2' : z ∈ (treePath T hT z w).support.tail := hxz ▸ hx2
            have h_cons_zw : ∃ (v1 : ↥(B : Set (Fin n))) (hadj : T.Adj z v1) (p' : T.Walk v1 w),
                treePath T hT z w = SimpleGraph.Walk.cons hadj p' := by
              cases hpzw : (treePath T hT z w : T.Walk z w) with
              | nil => rw [hpzw] at hx2'; simp at hx2'
              | @cons _ v1 _ hadj p' => exact ⟨v1, hadj, p', rfl⟩
            rcases h_cons_zw with ⟨v1, hadj, p', hpzw⟩
            rw [hpzw, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            rw [hpzw, SimpleGraph.Walk.support_cons, List.tail_cons] at hx2'
            exact hnd.1 hx2'
          have h_cons : ∃ (v1 : ↥(B : Set (Fin n))) (hadj : T.Adj z v1) (p' : T.Walk v1 ρ),
              treePath T hT z ρ = SimpleGraph.Walk.cons hadj p' := by
            cases hpzr : (treePath T hT z ρ : T.Walk z ρ) with
            | nil => exact False.elim (hne_z (by simpa [hpzr] using hx_in))
            | @cons _ v1 _ hadj p' => exact ⟨v1, hadj, p', rfl⟩
          rcases h_cons with ⟨v1, hadj, p', hpzr⟩
          rw [hpzr, SimpleGraph.Walk.support_cons, List.mem_cons] at hx_in
          rw [hpzr, SimpleGraph.Walk.support_cons, List.tail_cons]
          exact hx_in.resolve_left hne_z
        have hnd := (treePath_isPath T hT u₁ ρ).support_nodup
        rw [hp_app] at hnd
        have hnd2 := hnd
        have h_app_s : ((treePath T hT u₁ z).append (treePath T hT z ρ)).support =
            (treePath T hT u₁ z).support ++ (treePath T hT z ρ).support.tail :=
          SimpleGraph.Walk.support_append _ _
        rw [h_app_s, List.nodup_append] at hnd2
        exact hnd2.2.2 _ hx1 _ hx2' rfl
      have hp_nd : ((treePath T hT u₁ z).append (treePath T hT z w)).support.Nodup := by
        rw [SimpleGraph.Walk.support_append]
        have h1_nd := (treePath_isPath T hT u₁ z).support_nodup
        have h2_nd := (treePath_isPath T hT z w).support_nodup.tail
        exact h1_nd.append h2_nd h_disj
      exact (treePath_eq_of_isPath T hT _ ((SimpleGraph.Walk.isPath_def _).mpr hp_nd)).symm
    have hlen_gt : (treePath T hT u₁ z).length < (treePath T hT u₁ w).length := by
      rw [hp_u1w, SimpleGraph.Walk.length_append]
      have hpos : 0 < (treePath T hT z w).length := by
        by_contra h0
        have heq0 : (treePath T hT z w).length = 0 := Nat.eq_zero_of_not_pos h0
        have := SimpleGraph.Walk.eq_of_length_eq_zero heq0
        exact hw_ne this.symm
      omega
    have := hz_max w hw_Anc
    omega
  let zOf : ↥(B : Set (Fin n)) → ↥(B : Set (Fin n)) := fun ρ =>
    if h : ρ ∈ P then (hz_exists ρ h).choose else u₁
  have hzOf_spec : ∀ ρ ∈ P, zOf ρ ∈ V_cyc ∧ zOf ρ ∈ (treePath T hT u₁ ρ).support ∧
      (∀ w ∈ (treePath T hT (zOf ρ) ρ).support, w ≠ zOf ρ → w ∉ V_cyc) := fun ρ hρ => by
    dsimp only [zOf]; rw [dif_pos hρ]; exact (hz_exists ρ hρ).choose_spec
  have hrho_bd : ∀ ρ ∈ P,
      Real.sqrt (nuExp H L (fun τ => condG ρ (τ u₁) ^ 2)) ≤
        walkTheta M (treePath T hT (zOf ρ) ρ) *
          Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)) := by
    intro ρ hρ
    let z := zOf ρ
    obtain ⟨hz_cyc, hz_supp, hz_no_cyc⟩ := hzOf_spec ρ hρ
    have hzne : z ≠ ρ := fun h => hρ_notin_cyc ρ hρ (h ▸ hz_cyc)
    have h_walk_cons : ∀ {a b : ↥(B : Set (Fin n))}, a ≠ b →
        ∃ (v1 : ↥(B : Set (Fin n))) (hadj : T.Adj a v1) (p' : T.Walk v1 b),
          treePath T hT a b = SimpleGraph.Walk.cons hadj p' := by
      intro a b hab
      cases hq : treePath T hT a b with
      | nil => exact False.elim (hab rfl)
      | @cons _ v1 _ hadj p' => exact ⟨v1, hadj, p', rfl⟩
    let q_ρ := treePath T hT z ρ
    rcases h_walk_cons hzne with ⟨y, hadj_zy, q', hq_eq⟩
    change q_ρ = SimpleGraph.Walk.cons hadj_zy q' at hq_eq
    have hy_in_q : y ∈ q_ρ.support := by
      rw [hq_eq, SimpleGraph.Walk.support_cons]; right; exact q'.start_mem_support
    have hy_ne_z : y ≠ z := fun h => by
      have hnd := (treePath_isPath T hT z ρ).support_nodup
      change q_ρ.support.Nodup at hnd
      rw [hq_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (h ▸ q'.start_mem_support)
    have hy_not_cyc : y ∉ V_cyc := hz_no_cyc y hy_in_q hy_ne_z
    have hp_app : treePath T hT u₁ ρ = (treePath T hT u₁ z).append q_ρ := by
      have hp_is := treePath_isPath T hT u₁ ρ
      have h1 := treePath_eq_of_isPath T hT _ (hp_is.takeUntil hz_supp)
      have h2 := treePath_eq_of_isPath T hT _ (hp_is.dropUntil hz_supp)
      dsimp only [q_ρ, z]
      rw [← h1, ← h2]
      exact (SimpleGraph.Walk.take_spec (treePath T hT u₁ ρ) hz_supp).symm
    have hu1_sub : u₁ ∈ subTree T hT z y := by
      simp only [subTree, mem_filter, mem_univ, true_and]
      intro hy_in
      have hnd := (treePath_isPath T hT u₁ ρ).support_nodup
      rw [hp_app, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
      have hy_tail : y ∈ q_ρ.support.tail := by
        rw [hq_eq, SimpleGraph.Walk.support_cons, List.tail_cons]
        exact q'.start_mem_support
      have hy_u1z : y ∈ (treePath T hT u₁ z).support := by
        have hrev : (treePath T hT z u₁).reverse = treePath T hT u₁ z :=
          treePath_eq_of_isPath T hT _ (treePath_isPath T hT z u₁).reverse
        rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hy_in
      exact hnd.2.2 _ hy_u1z _ hy_tail rfl
    have hcut_zy := subtree_cut_of_not_mem_pcyc H T hT hadj_iff hadj_zy hu1_sub
      (fun h => hy_not_cyc (List.mem_toFinset.mpr h))
    have hpart_zy := subTree_partition T hT hadj_zy
    have hρ_sub : ρ ∈ subTree T hT y z := by
      simp only [subTree, mem_filter, mem_univ, true_and]
      have hq'_path : q'.IsPath := by
        have hpq := treePath_isPath T hT z ρ
        change q_ρ.IsPath at hpq
        rw [hq_eq, SimpleGraph.Walk.cons_isPath_iff] at hpq
        exact hpq.1
      rw [← treePath_eq_of_isPath T hT q' hq'_path]
      have hpq := treePath_isPath T hT z ρ
      change q_ρ.IsPath at hpq
      rw [hq_eq, SimpleGraph.Walk.cons_isPath_iff] at hpq
      exact hpq.2
    have hpush := nuExp_cut_pushforward H L hfeas_H (subTree T hT z y) (subTree T hT y z)
      hpart_zy.1 hpart_zy.2 (mem_subTree_self T hT hadj_zy.ne) (mem_subTree_self T hT hadj_zy.ne')
      (hTH hadj_zy) hcut_zy.2
      (fun τ => condG ρ (τ u₁)) (fun τ => by simp [hu1_sub])
      (fun τ => g_cent ρ (τ ρ)) (fun τ => by simp [hρ_sub])
    let f_z : Fin q → ℝ := fun c =>
      if 0 < zCard H L (subTree T hT z y) z c then
        (∑ τ₁ : {τ₁ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L (subTree T hT z y) τ₁ ∧ τ₁ z = c},
          condG ρ (τ₁.1 u₁)) / (zCard H L (subTree T hT z y) z c : ℝ)
      else 0
    have hcond_mean0 : nuExp H L (fun τ => condG ρ (τ u₁)) = 0 := by
      have htv := nuExp_total_variance H L hfeas_H u₁ (fun τ => g_cent ρ (τ ρ))
      have hg0 : nuExp H L (fun τ => g_cent ρ (τ ρ)) = 0 := by
        dsimp only [g_cent, nuExp]
        have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
        have hcard : (Fintype.card {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} : ℝ) =
            (zTot H L univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
        field_simp [hz_pos.ne']; ring
      have hce_sum : nuExp H L (fun τ => condG ρ (τ u₁)) =
          ∑ c : Fin q, piSub H L univ u₁ c * condG ρ c := by
        let eSig : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} ≃
            Σ c : Fin q, {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c} :=
          { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₁, ⟨τ, hτ, rfl⟩⟩
            invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
        dsimp only [nuExp, piSub]
        rw [Fintype.sum_equiv eSig (fun τ => condG ρ (τ.1 u₁)) (fun x => condG ρ (x.2.1 u₁)) (fun _ => rfl),
          Fintype.sum_sigma, sum_div]
        refine sum_congr rfl fun c _ => ?_
        have ht : ∀ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c},
            condG ρ (τ.1 u₁) = condG ρ c := fun τ => by rw [τ.2.2]
        simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
        ring
      have h1' : (nuExp H L fun τ => g_cent ρ (τ ρ)) = ∑ c, piSub H L univ u₁ c * condG ρ c := htv.2.1
      rw [hg0] at h1'
      rw [hce_sum, ← h1']
    have hf_z0 : nuExp H L (fun τ => f_z (τ z)) = 0 := by
      rw [hpush.1, hcond_mean0]
    have hg0 : nuExp H L (fun τ => g_cent ρ (τ ρ)) = 0 := by
      dsimp only [g_cent, nuExp]
      have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
      have hcard : (Fintype.card {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} : ℝ) =
          (zTot H L univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
      field_simp [hz_pos.ne']; ring
    have hq_cut : ∀ (x y' : ↥(B : Set (Fin n))) (_hadj' : T.Adj x y'),
        s(x, y') ∈ q_ρ.edges → ρ ∈ subTree T hT y' x →
        ∀ a' ∈ subTree T hT x y', ∀ b' ∈ subTree T hT y' x, H.Adj a' b' → a' = x ∧ b' = y' := by
      intro x y' hadj' he' hρ_yx
      have hy'_in : y' ∈ q_ρ.support :=
        SimpleGraph.Walk.mem_support_of_mem_edges he' (Sym2.mem_mk_right x y')
      have hx_in : x ∈ q_ρ.support :=
        SimpleGraph.Walk.mem_support_of_mem_edges he' (Sym2.mem_mk_left x y')
      have hy'_ne_z : y' ≠ z := by
        intro hyz
        have hx_in_y'ρ : x ∈ (treePath T hT y' ρ).support := by
          rw [hyz]; exact hx_in
        simp only [subTree, mem_filter, mem_univ, true_and] at hρ_yx
        exact hρ_yx hx_in_y'ρ
      have hy'_not_cyc : y' ∉ V_cyc := hz_no_cyc y' hy'_in hy'_ne_z
      have hu1_xy' : u₁ ∈ subTree T hT x y' := by
        simp only [subTree, mem_filter, mem_univ, true_and]
        intro hy'_in_u1x
        -- Since x ∈ q_ρ.support, treePath u₁ x = (treePath u₁ z).append (treePath z x)
        have hzx_sub : (treePath T hT z x).support ⊆ q_ρ.support := by
          have h1 := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z ρ).takeUntil hx_in)
          rw [← h1]
          intro w hw
          have hs := congrArg SimpleGraph.Walk.support (q_ρ.take_spec hx_in)
          rw [SimpleGraph.Walk.support_append] at hs
          rw [← hs]; exact List.mem_append_left _ hw
        have h_disj_zx : List.Disjoint (treePath T hT u₁ z).support (treePath T hT z x).support.tail := by
          intro w hw1 hw2
          have hw_q : w ∈ q_ρ.support.tail := by
            have hw' := hzx_sub (List.mem_of_mem_tail hw2)
            have hne_z : w ≠ z := by
              have hnd := (treePath_isPath T hT z x).support_nodup
              intro hwz
              have hw2' : z ∈ (treePath T hT z x).support.tail := hwz ▸ hw2
              have hzx_ne : z ≠ x := by
                intro hzx_eq
                have h_tail0 : (treePath T hT z x).support.tail = [] := by
                  subst hzx_eq
                  rw [← treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil]
                  rfl
                rw [h_tail0] at hw2'; simp at hw2'
              rcases h_walk_cons hzx_ne with ⟨v1, hadj, p', hpzx⟩
              rw [hpzx, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              rw [hpzx, SimpleGraph.Walk.support_cons, List.tail_cons] at hw2'
              exact hnd.1 hw2'
            rw [hq_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hw'
            rw [hq_eq, SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hw'.resolve_left hne_z
          have hnd := (treePath_isPath T hT u₁ ρ).support_nodup
          rw [hp_app, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          exact hnd.2.2 _ hw1 _ hw_q rfl
        have hp_u1x : treePath T hT u₁ x = (treePath T hT u₁ z).append (treePath T hT z x) := by
          have hnd := ((treePath_isPath T hT u₁ z).support_nodup).append
            ((treePath_isPath T hT z x).support_nodup.tail) h_disj_zx
          rw [← SimpleGraph.Walk.support_append] at hnd
          exact (treePath_eq_of_isPath T hT _ ((SimpleGraph.Walk.isPath_def _).mpr hnd)).symm
        have hy'_in_u1x' : y' ∈ (treePath T hT u₁ x).support := by
          have hrev : (treePath T hT x u₁).reverse = treePath T hT u₁ x :=
            treePath_eq_of_isPath T hT _ (treePath_isPath T hT x u₁).reverse
          rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact hy'_in_u1x
        rw [hp_u1x, SimpleGraph.Walk.support_append, List.mem_append] at hy'_in_u1x'
        rcases hy'_in_u1x' with hy'_u1z | hy'_zx
        · have hnd := (treePath_isPath T hT u₁ ρ).support_nodup
          rw [hp_app, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
          have hy'_tail : y' ∈ q_ρ.support.tail := by
            rw [hq_eq, SimpleGraph.Walk.support_cons, List.mem_cons] at hy'_in
            rw [hq_eq, SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hy'_in.resolve_left hy'_ne_z
          exact hnd.2.2 _ hy'_u1z _ hy'_tail rfl
        · -- y' ∈ (treePath z x).support.tail, so y' precedes x on q_ρ, hence x ∈ (treePath y' ρ)!
          have hy'_in_zx : y' ∈ (treePath T hT z x).support := List.mem_of_mem_tail hy'_zx
          have hx_in_y'ρ : x ∈ (treePath T hT y' ρ).support := by
            -- (treePath z y').append (treePath y' x) = treePath z x, and (treePath y' x).append (treePath x ρ) = treePath y' ρ?
            -- Easier: treePath z ρ = (treePath z x).append (treePath x ρ), and y' ∈ treePath z x, so dropUntil y' of treePath z ρ contains x!
            have h1 := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z ρ).takeUntil hx_in)
            have hy'_zx_take : y' ∈ (q_ρ.takeUntil x hx_in).support := by rwa [h1]
            have h_spec := q_ρ.take_spec hx_in
            -- Actually x ∈ q_ρ.dropUntil y' hy'_in! Because q_ρ = (q_ρ.takeUntil y').append (q_ρ.dropUntil y'), and if x ∈ (q_ρ.takeUntil y')?
            -- No, y' ∈ (q_ρ.takeUntil x).support and q_ρ.support.Nodup!
            have h_y'ρ := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z ρ).dropUntil hy'_in)
            rw [← h_y'ρ]
            have hs_take := q_ρ.take_spec hy'_in
            have h_not_before : x ∉ (q_ρ.takeUntil y' hy'_in).support := by
              intro hx_before
              have hx_ne_y' : x ≠ y' := hadj'.ne
              have h_pre2 := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z ρ).takeUntil hy'_in)
              have hx_zy' : x ∈ (treePath T hT z y').support := by rwa [← h_pre2]
              have h_disj2 : List.Disjoint (treePath T hT z y').support (treePath T hT y' x).support.tail := by
                intro w hw1 hw2
                have hnd_zy'x := (treePath_isPath T hT z x).support_nodup
                have h_take_y' := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z x).takeUntil hy'_in_zx)
                have h_drop_y' := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z x).dropUntil hy'_in_zx)
                have h_sp_zx := congrArg SimpleGraph.Walk.support ((treePath T hT z x).take_spec hy'_in_zx)
                rw [h_take_y', h_drop_y', SimpleGraph.Walk.support_append] at h_sp_zx
                rw [← h_sp_zx, List.nodup_append] at hnd_zy'x
                exact hnd_zy'x.2.2 _ hw1 _ hw2 rfl
              have h_take_y' := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z x).takeUntil hy'_in_zx)
              have h_drop_y' := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT z x).dropUntil hy'_in_zx)
              have h_sp_zx := congrArg SimpleGraph.Walk.support ((treePath T hT z x).take_spec hy'_in_zx)
              rw [h_take_y', h_drop_y', SimpleGraph.Walk.support_append] at h_sp_zx
              have hnd_zx := (treePath_isPath T hT z x).support_nodup
              rw [← h_sp_zx, List.nodup_append] at hnd_zx
              have hx_tail2 : x ∈ (treePath T hT y' x).support.tail := by
                rcases h_walk_cons hx_ne_y'.symm with ⟨_, _, p', hpy'x⟩
                rw [hpy'x, SimpleGraph.Walk.support_cons, List.tail_cons]
                exact p'.end_mem_support
              exact hnd_zx.2.2 _ hx_zy' _ hx_tail2 rfl
            have hs_y' := congrArg SimpleGraph.Walk.support (q_ρ.take_spec hy'_in)
            rw [SimpleGraph.Walk.support_append] at hs_y'
            have hx_app : x ∈ (q_ρ.takeUntil y' hy'_in).support ++ (q_ρ.dropUntil y' hy'_in).support.tail := by
              rw [hs_y']; exact hx_in
            rw [List.mem_append] at hx_app
            exact List.mem_of_mem_tail (hx_app.resolve_left h_not_before)
          simp only [subTree, mem_filter, mem_univ, true_and] at hρ_yx
          exact hρ_yx hx_in_y'ρ
      exact (subtree_cut_of_not_mem_pcyc H T hT hadj_iff hadj' hu1_xy'
        (fun h => hy'_not_cyc (List.mem_toFinset.mpr h))).2
    have hcov := nuExp_bridge_path_cov H T hT hTH L hfeas_H M hM_nn
      (tree_hcut_piSub_le G B d η a ha_pos T hT L hfeas_H hL_deg)
      q_ρ (treePath_isPath T hT z ρ) hq_cut f_z (g_cent ρ) hf_z0 hg0
    have h_tower : nuExp H L (fun τ => condG ρ (τ u₁) ^ 2) =
        nuExp H L (fun τ => condG ρ (τ u₁) * g_cent ρ (τ ρ)) := by
      have htv := nuExp_total_variance H L hfeas_H u₁ (fun τ => g_cent ρ (τ ρ))
      -- Actually prove tower directly using eSig on u₁!
      let eSig : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} ≃
          Σ c : Fin q, {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c} :=
        { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₁, ⟨τ, hτ, rfl⟩⟩
          invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
      dsimp only [nuExp]
      congr 1
      rw [Fintype.sum_equiv eSig (fun τ => condG ρ (τ.1 u₁) ^ 2) (fun x => condG ρ (x.2.1 u₁) ^ 2) (fun _ => rfl),
        Fintype.sum_equiv eSig (fun τ => condG ρ (τ.1 u₁) * g_cent ρ (τ.1 ρ))
          (fun x => condG ρ (x.2.1 u₁) * g_cent ρ (x.2.1 ρ)) (fun _ => rfl),
        Fintype.sum_sigma, Fintype.sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      by_cases hzc : 0 < zCard H L univ u₁ c
      · have hi := htv.1 c hzc
        have h_sum_g : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c},
              g_cent ρ (τ.1 ρ)) =
            (zCard H L univ u₁ c : ℝ) * condG ρ c := by
          -- Use heqv from nuExp_total_variance? Easier: from htv.2.1 on G' τ := if τ u₁ = c then g_cent ρ (τ ρ) else 0!
          have htv_g := nuExp_total_variance H L hfeas_H u₁ (fun τ => if τ u₁ = c then g_cent ρ (τ ρ) else 0)
          have h1 := htv_g.2.1
          have hL_eq : nuExp H L (fun τ => if τ u₁ = c then g_cent ρ (τ ρ) else 0) =
              (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c},
                g_cent ρ (τ.1 ρ)) / (zTot H L univ : ℝ) := by
            dsimp only [nuExp]
            rw [Fintype.sum_equiv eSig (fun τ => if τ.1 u₁ = c then g_cent ρ (τ.1 ρ) else 0)
              (fun x => if x.2.1 u₁ = c then g_cent ρ (x.2.1 ρ) else 0) (fun _ => rfl), Fintype.sum_sigma]
            congr 1
            rw [← Finset.add_sum_erase univ _ (mem_univ c)]
            have h_er0 : ∑ c' ∈ univ.erase c, ∑ τ : {τ // IsProperOn H L univ τ ∧ τ u₁ = c'},
                (if τ.1 u₁ = c then g_cent ρ (τ.1 ρ) else 0) = 0 :=
              sum_eq_zero fun c' hc' => sum_eq_zero fun τ _ => by
                rw [τ.2.2, if_neg (mem_erase.mp hc').1]
            rw [h_er0, add_zero]
            refine sum_congr rfl fun τ _ => by rw [τ.2.2, if_pos rfl]
          have hR_eq : (∑ c' : Fin q, piSub H L univ u₁ c' *
                (if 0 < zCard H L univ u₁ c' then
                  nuExp H' (L_c c') (fun τ' => if extend c' τ' u₁ = c then g_cent ρ (extend c' τ' ρ) else 0) else 0)) =
              piSub H L univ u₁ c * condG ρ c := by
            rw [← Finset.add_sum_erase univ _ (mem_univ c)]
            have h_er0 : ∑ c' ∈ univ.erase c, piSub H L univ u₁ c' *
                (if 0 < zCard H L univ u₁ c' then
                  nuExp H' (L_c c') (fun τ' => if extend c' τ' u₁ = c then g_cent ρ (extend c' τ' ρ) else 0) else 0) = 0 := by
              refine sum_eq_zero fun c' hc' => ?_
              have hne : c' ≠ c := (mem_erase.mp hc').1
              have h0 : (fun τ' : V' → Fin q => if extend c' τ' u₁ = c then g_cent ρ (extend c' τ' ρ) else 0) =
                  fun _ => 0 := funext fun τ' => by simp [extend, hne]
              rw [h0]
              split_ifs <;> simp [nuExp]
            rw [h_er0, add_zero]
            dsimp only [condG]
            rw [if_pos hzc, if_pos hzc]
            refine congrArg (fun f => piSub H L univ u₁ c * nuExp H' (L_c c) f) (funext fun τ' => ?_)
            simp [extend]
          have h1_eq : nuExp H L (fun τ => if τ u₁ = c then g_cent ρ (τ ρ) else 0) =
              ∑ c' : Fin q, piSub H L univ u₁ c' *
                (if 0 < zCard H L univ u₁ c' then
                  nuExp H' (L_c c') (fun τ' => if extend c' τ' u₁ = c then g_cent ρ (extend c' τ' ρ) else 0) else 0) :=
            htv_g.2.1
          rw [h1_eq, hR_eq] at hL_eq
          have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
          dsimp only [piSub] at hL_eq
          field_simp [hz_pos.ne'] at hL_eq
          exact hL_eq.symm
        have hLHS : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c},
              condG ρ (τ.1 u₁) ^ 2) = (zCard H L univ u₁ c : ℝ) * condG ρ c ^ 2 := by
          have ht : ∀ τ : {τ // IsProperOn H L univ τ ∧ τ u₁ = c}, condG ρ (τ.1 u₁) ^ 2 = condG ρ c ^ 2 :=
            fun τ => by rw [τ.2.2]
          simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
        have hRHS : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c},
              condG ρ (τ.1 u₁) * g_cent ρ (τ.1 ρ)) =
            condG ρ c * ∑ τ : {τ // IsProperOn H L univ τ ∧ τ u₁ = c}, g_cent ρ (τ.1 ρ) := by
          have ht : ∀ τ : {τ // IsProperOn H L univ τ ∧ τ u₁ = c},
              condG ρ (τ.1 u₁) * g_cent ρ (τ.1 ρ) = condG ρ c * g_cent ρ (τ.1 ρ) :=
            fun τ => by rw [τ.2.2]
          simp_rw [ht, ← mul_sum]
        rw [hLHS, hRHS, h_sum_g]; ring
      · have hzc0 : zCard H L univ u₁ c = 0 := Nat.eq_zero_of_not_pos hzc
        have hcard0 : Fintype.card {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c} = 0 := by
          rw [← Nat.card_eq_fintype_card, ← zCard, hzc0]
        have : IsEmpty {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c} :=
          Fintype.card_eq_zero_iff.mp hcard0
        have h0L : (∑ τ : {τ // IsProperOn H L univ τ ∧ τ u₁ = c}, condG ρ (τ.1 u₁) ^ 2) = 0 :=
          Fintype.sum_empty _
        have h0R : (∑ τ : {τ // IsProperOn H L univ τ ∧ τ u₁ = c}, condG ρ (τ.1 u₁) * g_cent ρ (τ.1 ρ)) = 0 :=
          Fintype.sum_empty _
        rw [h0L, h0R]
    have h_sq_le : nuExp H L (fun τ => condG ρ (τ u₁) ^ 2) ≤
        walkTheta M q_ρ * Real.sqrt (nuExp H L (fun τ => condG ρ (τ u₁) ^ 2)) *
          Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)) := by
      have hcov' : nuExp H L (fun τ => f_z (τ z) * g_cent ρ (τ ρ)) ≤
          walkTheta M q_ρ * Real.sqrt (nuExp H L (fun τ => f_z (τ z) ^ 2)) *
            Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)) :=
        le_trans (le_abs_self _) hcov
      have h1 : nuExp H L (fun τ => condG ρ (τ u₁) ^ 2) ≤
          walkTheta M q_ρ * Real.sqrt (nuExp H L (fun τ => f_z (τ z) ^ 2)) *
            Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)) := by
        rw [h_tower, hpush.2.2]; exact hcov'
      refine le_trans h1 ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpush.2.1)
        (walkTheta_nonneg M q_ρ)) (Real.sqrt_nonneg _)
    let A_r := Real.sqrt (nuExp H L (fun τ => condG ρ (τ u₁) ^ 2))
    let B_r := walkTheta M q_ρ * Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2))
    have hA_nn : 0 ≤ A_r := Real.sqrt_nonneg _
    have hAsq : A_r ^ 2 = nuExp H L (fun τ => condG ρ (τ u₁) ^ 2) :=
      Real.sq_sqrt (nuExp_nonneg _ _ fun _ => sq_nonneg _)
    have hAB : A_r ^ 2 ≤ B_r * A_r := by
      rw [hAsq]; linarith [h_sq_le]
    change A_r ≤ B_r
    by_cases hA0 : A_r = 0
    · rw [hA0]
      exact mul_nonneg (walkTheta_nonneg M q_ρ) (Real.sqrt_nonneg _)
    · have hA_pos : 0 < A_r := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      nlinarith
  -- Now sum walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2 over ρ ∈ P grouped by z ∈ V_cyc
  have hsum_theta_le : ∑ ρ ∈ P, walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2 ≤
      (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) := by
    have hP_part : P = V_cyc.biUnion (fun z => P.filter (fun ρ => zOf ρ = z)) := by
      ext ρ
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hρ; exact ⟨zOf ρ, (hzOf_spec ρ hρ).1, hρ, rfl⟩
      · rintro ⟨_, _, hρ, _⟩; exact hρ
    have hP_disj : Set.PairwiseDisjoint (V_cyc : Set ↥(B : Set (Fin n)))
        (fun z => P.filter (fun ρ => zOf ρ = z)) := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ρ h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hP_part, Finset.sum_biUnion hP_disj]
    have h_z_bound : ∀ z ∈ V_cyc,
        ∑ ρ ∈ P.filter (fun ρ => zOf ρ = z), walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2 ≤
          d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) * (Θ ^ 2 / (1 - Θ ^ 2)) := by
      intro z hz_cyc
      let Pz := P.filter (fun ρ => zOf ρ = z)
      have hPz_eq : ∑ ρ ∈ Pz, walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2 =
          ∑ ρ ∈ Pz, walkTheta M (treePath T hT z ρ) ^ 2 :=
        sum_congr rfl fun ρ hρ => by rw [(mem_filter.mp hρ).2]
      rw [hPz_eq]
      have hK_u1z : walkK G d η γ Subtype.val T (treePath T hT u₁ z) ≤
          d ^ (-(γ / 2) * ((treePath T hT u₁ z).length : ℝ)) := by
        -- Every vertex on treePath T hT u₁ z is in V_cyc, hence a hub!
        have hp_sub_cyc : ∀ w ∈ (treePath T hT u₁ z).support, w ∈ V_cyc := by
          have hz_in_p : z ∈ (treePath T hT u₁ u₂).support := List.mem_toFinset.mp hz_cyc
          have h1 := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT u₁ u₂).takeUntil hz_in_p)
          rw [← h1]
          intro w hw
          have hs := congrArg SimpleGraph.Walk.support ((treePath T hT u₁ u₂).take_spec hz_in_p)
          rw [SimpleGraph.Walk.support_append] at hs
          rw [List.mem_toFinset, ← hs]
          exact List.mem_append_left _ hw
        have h_walk_le : ∀ {a b : ↥(B : Set (Fin n))} (q : T.Walk a b),
            (∀ w ∈ q.support, w ∈ V_cyc) →
            walkK G d η γ Subtype.val T q ≤ d ^ (-(γ / 2) * (q.length : ℝ)) := by
          intro a b q hq
          induction q with
          | nil => simp [walkK]
          | @cons x y _ _ q' ih =>
            have hx_cyc : x ∈ V_cyc := hq x (SimpleGraph.Walk.start_mem_support _)
            have hx_hub : ¬ (G.degree x.1 : ℝ) ≤ deltaBar d η := not_le.mpr (hV_cyc_hub x hx_cyc)
            have hdeg_ge1 : (1 : ℝ) ≤ (G.degree x.1 : ℝ) := by
              have hΔ : 1 ≤ deltaBar d η := by
                dsimp only [deltaBar]; have := Real.rpow_pos_of_pos hd_pos ((1 : ℝ) / 2 + η); linarith
              linarith [hV_cyc_hub x hx_cyc]
            have hK_step : edgeK G d η γ Subtype.val x y ≤ d ^ (-(γ / 2)) := by
              dsimp only [edgeK]
              rw [if_neg hx_hub]
              have h1 : d ^ γ ≤ d ^ γ * (G.degree x.1 : ℝ) :=
                le_mul_of_one_le_right (Real.rpow_pos_of_pos hd_pos γ).le hdeg_ge1
              have h2 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd_pos γ) h1 (by norm_num : -(1 : ℝ) / 2 ≤ 0)
              rw [← Real.rpow_mul hd_pos.le] at h2
              calc (d ^ γ * (G.degree x.1 : ℝ)) ^ (-(1 : ℝ) / 2) ≤ d ^ (γ * (-(1 : ℝ) / 2)) := h2
                _ = d ^ (-(γ / 2)) := by congr 1; ring
            have ih' := ih (fun w hw => hq w (by simp [SimpleGraph.Walk.support_cons, hw]))
            dsimp only [walkK]
            have hlen : ((SimpleGraph.Walk.cons ‹_› q').length : ℝ) = (q'.length : ℝ) + 1 := by simp
            rw [hlen, mul_add, mul_one, Real.rpow_add hd_pos]
            calc edgeK G d η γ Subtype.val x y * walkK G d η γ Subtype.val T q'
                ≤ d ^ (-(γ / 2)) * d ^ (-(γ / 2) * (q'.length : ℝ)) :=
                  mul_le_mul hK_step ih' (walkK_pos G hd_pos Subtype.val T q').le
                    (Real.rpow_pos_of_pos hd_pos _).le
              _ = d ^ (-(γ / 2) * (q'.length : ℝ)) * d ^ (-(γ / 2)) := mul_comm _ _
        exact h_walk_le (treePath T hT u₁ z) hp_sub_cyc
      have h_term_le : ∀ ρ ∈ Pz, walkTheta M (treePath T hT z ρ) ^ 2 ≤
          d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
            (walkK G d η γ Subtype.val T (treePath T hT z ρ) * walkTheta M (treePath T hT z ρ)) ^ 2 := by
        intro ρ hρ_z
        have hρP : ρ ∈ P := (mem_filter.mp hρ_z).1
        have hz_eq : zOf ρ = z := (mem_filter.mp hρ_z).2
        have hT_sub : ∀ u v, T.Adj u v → G.Adj u.1 v.1 := fun _ _ h => hTH h
        have hK_ge1 := walkK_ge_one_of_breakpoint G hd1 hα hα_le hγ_pos hA_ge hS hB Subtype.val
          Subtype.val_injective (fun v => v.2) T hT_sub (hP_sub ρ hρP)
          (treePath T hT u₁ ρ) (treePath_isPath T hT u₁ ρ)
        have hp_app : treePath T hT u₁ ρ = (treePath T hT u₁ z).append (treePath T hT z ρ) := by
          have hz_supp := hz_eq ▸ (hzOf_spec ρ hρP).2.1
          have hp_is := treePath_isPath T hT u₁ ρ
          have h1 := treePath_eq_of_isPath T hT _ (hp_is.takeUntil hz_supp)
          have h2 := treePath_eq_of_isPath T hT _ (hp_is.dropUntil hz_supp)
          rw [← h1, ← h2]
          exact (SimpleGraph.Walk.take_spec (treePath T hT u₁ ρ) hz_supp).symm
        have hK_prod : 1 ≤ walkK G d η γ Subtype.val T (treePath T hT u₁ z) *
            walkK G d η γ Subtype.val T (treePath T hT z ρ) := by
          rw [← walkK_append, ← hp_app]; exact hK_ge1
        have hK_lb : d ^ ((γ / 2) * ((treePath T hT u₁ z).length : ℝ)) ≤
            walkK G d η γ Subtype.val T (treePath T hT z ρ) := by
          have h1 : d ^ ((γ / 2) * ((treePath T hT u₁ z).length : ℝ)) *
              walkK G d η γ Subtype.val T (treePath T hT u₁ z) ≤ 1 := by
            have hpow : d ^ ((γ / 2) * ((treePath T hT u₁ z).length : ℝ)) *
                d ^ (-(γ / 2) * ((treePath T hT u₁ z).length : ℝ)) = 1 := by
              rw [← Real.rpow_add hd_pos]; simp
            calc d ^ ((γ / 2) * ((treePath T hT u₁ z).length : ℝ)) *
                  walkK G d η γ Subtype.val T (treePath T hT u₁ z)
                ≤ d ^ ((γ / 2) * ((treePath T hT u₁ z).length : ℝ)) *
                  d ^ (-(γ / 2) * ((treePath T hT u₁ z).length : ℝ)) :=
                    mul_le_mul_of_nonneg_left hK_u1z (Real.rpow_pos_of_pos hd_pos _).le
              _ = 1 := hpow
          have hK_pos1 : 0 < walkK G d η γ Subtype.val T (treePath T hT u₁ z) :=
            walkK_pos G hd_pos Subtype.val T (treePath T hT u₁ z)
          have hK_pos2 : 0 < walkK G d η γ Subtype.val T (treePath T hT z ρ) :=
            walkK_pos G hd_pos Subtype.val T (treePath T hT z ρ)
          nlinarith
        have h_sq_inv : d ^ (γ * ((treePath T hT u₁ z).length : ℝ)) ≤
            walkK G d η γ Subtype.val T (treePath T hT z ρ) ^ 2 := by
          have hpow2 : (d ^ ((γ / 2) * ((treePath T hT u₁ z).length : ℝ))) ^ 2 =
              d ^ (γ * ((treePath T hT u₁ z).length : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num; ring
          rw [← hpow2]
          exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hd_pos _).le hK_lb 2
        have h_prod_d : d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
            d ^ (γ * ((treePath T hT u₁ z).length : ℝ)) = 1 := by
          rw [← Real.rpow_add hd_pos]; simp
        calc walkTheta M (treePath T hT z ρ) ^ 2
            = (d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
                d ^ (γ * ((treePath T hT u₁ z).length : ℝ))) * walkTheta M (treePath T hT z ρ) ^ 2 := by
                rw [h_prod_d, one_mul]
          _ ≤ d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
                (walkK G d η γ Subtype.val T (treePath T hT z ρ) ^ 2 *
                  walkTheta M (treePath T hT z ρ) ^ 2) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h_sq_inv (sq_nonneg _))
                  (Real.rpow_pos_of_pos hd_pos _).le
          _ = d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
                (walkK G d η γ Subtype.val T (treePath T hT z ρ) *
                  walkTheta M (treePath T hT z ρ)) ^ 2 := by ring
      have h_branch : ∑ ρ ∈ Pz, (walkK G d η γ Subtype.val T (treePath T hT z ρ) *
            walkTheta M (treePath T hT z ρ)) ^ 2 ≤ Θ ^ 2 / (1 - Θ ^ 2) := by
        have h_sub_desc : Pz ⊆ Pz.filter (fun ρ => ρ ∈ descTree T hT u₁ z ∧ ρ ≠ z) := by
          intro ρ hρ_z
          have hρP : ρ ∈ P := (mem_filter.mp hρ_z).1
          have hz_eq : zOf ρ = z := (mem_filter.mp hρ_z).2
          refine mem_filter.mpr ⟨hρ_z, ?_, fun h => hρ_notin_cyc ρ hρP (h ▸ hz_cyc)⟩
          simp only [descTree, mem_filter, mem_univ, true_and]
          exact hz_eq ▸ (hzOf_spec ρ hρP).2.1
        have h_eq_filt : Pz.filter (fun ρ => ρ ∈ descTree T hT u₁ z ∧ ρ ≠ z) = Pz :=
          Subset.antisymm (filter_subset _ _) h_sub_desc
        rw [← h_eq_filt]
        have hT_sub : ∀ u v, T.Adj u v → G.Adj u.1 v.1 := fun _ _ h => hTH h
        have hstep_Pz : ∀ u : ↥(B : Set (Fin n)),
            ∑ c ∈ (childSet T hT u₁ u).filter (fun c => ∃ ρ ∈ Pz, ρ ∈ descTree T hT u₁ c),
              (edgeK G d η γ Subtype.val u c * edgeTheta M u c) ^ 2 ≤ Θ ^ 2 := fun u =>
          lemma_tree_edgeK_step G Subtype.val Subtype.val_injective T hT_sub d η γ ε a
            hd1 hη_le hε hγ_pos ha_half ha_ge_8 M (fun _ => rfl) hM_nn u _
            (Subset.trans (filter_subset _ _) (filter_subset _ _))
        exact tree_root_branch_sum_le G d η γ Subtype.val T hT u₁ M (Real.sqrt_nonneg _)
          hΘ_le2 Pz hstep_Pz (descTree T hT u₁ z).card z le_rfl
      calc ∑ ρ ∈ Pz, walkTheta M (treePath T hT z ρ) ^ 2
          ≤ ∑ ρ ∈ Pz, d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
              (walkK G d η γ Subtype.val T (treePath T hT z ρ) *
                walkTheta M (treePath T hT z ρ)) ^ 2 := sum_le_sum h_term_le
        _ = d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) *
              ∑ ρ ∈ Pz, (walkK G d η γ Subtype.val T (treePath T hT z ρ) *
                walkTheta M (treePath T hT z ρ)) ^ 2 := (mul_sum ..).symm
        _ ≤ d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) * (Θ ^ 2 / (1 - Θ ^ 2)) :=
              mul_le_mul_of_nonneg_left h_branch (Real.rpow_pos_of_pos hd_pos _).le
    have h_len_inj : Set.InjOn (fun z => (treePath T hT u₁ z).length) (V_cyc : Set ↥(B : Set (Fin n))) := by
      intro a ha b hb hlen
      have ha' : a ∈ (treePath T hT u₁ u₂).support := List.mem_toFinset.mp (mem_coe.mp ha)
      have hb' : b ∈ (treePath T hT u₁ u₂).support := List.mem_toFinset.mp (mem_coe.mp hb)
      have h_get : ∀ z (hz : z ∈ (treePath T hT u₁ u₂).support),
          (treePath T hT u₁ u₂).getVert (treePath T hT u₁ z).length = z := fun z hz => by
        have h_take := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT u₁ u₂).takeUntil hz)
        have h_drop := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT u₁ u₂).dropUntil hz)
        have h_sp : treePath T hT u₁ u₂ = (treePath T hT u₁ z).append (treePath T hT z u₂) := by
          rw [← h_take, ← h_drop]; exact (SimpleGraph.Walk.take_spec (treePath T hT u₁ u₂) hz).symm
        conv_lhs => rw [h_sp, SimpleGraph.Walk.getVert_append]
        simp
      have hlen' : (treePath T hT u₁ a).length = (treePath T hT u₁ b).length := hlen
      rw [← h_get a ha', ← h_get b hb', hlen']
    have hdγ_lt1 : d ^ (-γ) < 1 := by
      rw [Real.rpow_neg hd_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hγ_pos)
    have h_geom_sum : ∑ z ∈ V_cyc, d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) ≤ 1 / (1 - d ^ (-γ)) := by
      have h_eq_pow : ∑ z ∈ V_cyc, d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) =
          ∑ k ∈ V_cyc.image (fun z => (treePath T hT u₁ z).length), (d ^ (-γ)) ^ k := by
        rw [Finset.sum_image h_len_inj]
        refine sum_congr rfl fun z _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      let N := (V_cyc.image (fun z => (treePath T hT u₁ z).length)).sup id + 1
      have h_sub_N : V_cyc.image (fun z => (treePath T hT u₁ z).length) ⊆ range N := fun k hk => by
        rw [mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      have h_le_N : ∑ k ∈ V_cyc.image (fun z => (treePath T hT u₁ z).length), (d ^ (-γ)) ^ k ≤
          ∑ k ∈ range N, (d ^ (-γ)) ^ k :=
        sum_le_sum_of_subset_of_nonneg h_sub_N fun _ _ _ => pow_nonneg (Real.rpow_pos_of_pos hd_pos _).le _
      have h_geom_id : ∑ k ∈ range N, (d ^ (-γ)) ^ k = (1 - (d ^ (-γ)) ^ N) / (1 - d ^ (-γ)) := by
        rw [geom_sum_eq hdγ_lt1.ne]
        have h1 : 1 - d ^ (-γ) ≠ 0 := by linarith
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      have h_le_1 : (1 - (d ^ (-γ)) ^ N) / (1 - d ^ (-γ)) ≤ 1 / (1 - d ^ (-γ)) := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        linarith [pow_nonneg (Real.rpow_pos_of_pos hd_pos (-γ)).le N]
      linarith [h_eq_pow, h_le_N, h_geom_id, h_le_1]
    calc ∑ z ∈ V_cyc, ∑ ρ ∈ P.filter (fun ρ => zOf ρ = z), walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2
        ≤ ∑ z ∈ V_cyc, d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) * (Θ ^ 2 / (1 - Θ ^ 2)) :=
          sum_le_sum h_z_bound
      _ = (Θ ^ 2 / (1 - Θ ^ 2)) * ∑ z ∈ V_cyc, d ^ (-γ * ((treePath T hT u₁ z).length : ℝ)) := by
          rw [← sum_mul, mul_comm]
      _ ≤ (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) := by
          have h1Θ_pos : 0 < 1 - Θ ^ 2 := by linarith [hΘ_le2]
          exact mul_le_mul_of_nonneg_left h_geom_sum (div_nonneg (sq_nonneg _) h1Θ_pos.le)
  -- Finally, L^2 triangle inequality + Cauchy-Schwarz over ρ ∈ P
  let X_vec : ↥(B : Set (Fin n)) → ℝ := fun ρ => Real.sqrt (nuExp H L (fun τ => condG ρ (τ u₁) ^ 2))
  have hL2_tri : nuExp H L (fun τ => (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2) ≤ (∑ ρ ∈ P, X_vec ρ) ^ 2 := by
    have hsq : ∀ τ : ↥(B : Set (Fin n)) → Fin q, (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2 =
        ∑ ρ₁ ∈ P, ∑ ρ₂ ∈ P, condG ρ₁ (τ u₁) * condG ρ₂ (τ u₁) := fun τ => by
      rw [sq, sum_mul]; refine sum_congr rfl fun ρ₁ _ => mul_sum ..
    have h_cs_pair : ∀ ρ₁ ρ₂, nuExp H L (fun τ => condG ρ₁ (τ u₁) * condG ρ₂ (τ u₁)) ≤
        X_vec ρ₁ * X_vec ρ₂ := fun ρ₁ ρ₂ => by
      dsimp only [X_vec, nuExp]
      have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
      have hcs := sum_mul_sq_le_sq_mul_sq univ
        (fun τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} => condG ρ₁ (τ.1 u₁))
        (fun τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} => condG ρ₂ (τ.1 u₁))
      have hsq1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at hsq1
      have hle1 := le_trans (le_abs_self _) hsq1
      rw [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
        div_mul_div_comm, Real.mul_self_sqrt hz_pos.le]
      exact div_le_div_of_nonneg_right hle1 hz_pos.le
    have hnu_eq : nuExp H L (fun τ => (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2) =
        ∑ ρ₁ ∈ P, ∑ ρ₂ ∈ P, nuExp H L (fun τ => condG ρ₁ (τ u₁) * condG ρ₂ (τ u₁)) := by
      dsimp only [nuExp]
      have hsum_τ : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ},
            (∑ ρ ∈ P, condG ρ (τ.1 u₁)) ^ 2) =
          ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ},
            ∑ ρ₁ ∈ P, ∑ ρ₂ ∈ P, condG ρ₁ (τ.1 u₁) * condG ρ₂ (τ.1 u₁) :=
        sum_congr rfl fun τ _ => hsq τ.1
      rw [hsum_τ, sum_comm]
      have hswap : (∑ ρ₁ ∈ P, ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ},
            ∑ ρ₂ ∈ P, condG ρ₁ (τ.1 u₁) * condG ρ₂ (τ.1 u₁)) =
          ∑ ρ₁ ∈ P, ∑ ρ₂ ∈ P, ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ},
            condG ρ₁ (τ.1 u₁) * condG ρ₂ (τ.1 u₁) := sum_congr rfl fun _ _ => sum_comm
      rw [hswap, sum_div]
      refine sum_congr rfl fun _ _ => sum_div ..
    calc nuExp H L (fun τ => (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2)
        = ∑ ρ₁ ∈ P, ∑ ρ₂ ∈ P, nuExp H L (fun τ => condG ρ₁ (τ u₁) * condG ρ₂ (τ u₁)) := hnu_eq
      _ ≤ ∑ ρ₁ ∈ P, ∑ ρ₂ ∈ P, X_vec ρ₁ * X_vec ρ₂ :=
            sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => h_cs_pair ρ₁ ρ₂
      _ = (∑ ρ ∈ P, X_vec ρ) ^ 2 := by rw [sq, sum_mul]; refine sum_congr rfl fun _ _ => (mul_sum ..).symm
  have hCS_X : (∑ ρ ∈ P, X_vec ρ) ^ 2 ≤
      (∑ ρ ∈ P, walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2) *
        ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
    have h1 : (∑ ρ ∈ P, X_vec ρ) ≤
        ∑ ρ ∈ P, walkTheta M (treePath T hT (zOf ρ) ρ) *
          Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)) := sum_le_sum hrho_bd
    have h2 : (∑ ρ ∈ P, X_vec ρ) ^ 2 ≤
        (∑ ρ ∈ P, walkTheta M (treePath T hT (zOf ρ) ρ) *
          Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) h1 2
    have h3 := sum_mul_sq_le_sq_mul_sq P
      (fun ρ => walkTheta M (treePath T hT (zOf ρ) ρ))
      (fun ρ => Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)))
    have h_sq : ∀ ρ ∈ P, (Real.sqrt (nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2))) ^ 2 =
        nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := fun ρ _ =>
      Real.sq_sqrt (nuExp_nonneg _ _ fun _ => sq_nonneg _)
    rw [sum_congr rfl h_sq] at h3
    exact le_trans h2 h3
  have hsum_g_nn : 0 ≤ ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) :=
    sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _
  calc nuExp H L (fun τ => (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2)
      ≤ (∑ ρ ∈ P, X_vec ρ) ^ 2 := hL2_tri
    _ ≤ (∑ ρ ∈ P, walkTheta M (treePath T hT (zOf ρ) ρ) ^ 2) *
          ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := hCS_X
    _ ≤ (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) *
          ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) :=
        mul_le_mul_of_nonneg_right hsum_theta_le hsum_g_nn

-- Step 11d-2: Case 2 (non-hub on cycle) and main theorem lemma_3_23

private lemma unicyclic_span_at_nonhub {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree)
    (hTH : T ≤ G.induce (B : Set (Fin n)))
    {u₁ u₂ : ↥(B : Set (Fin n))} (hne_12 : u₁ ≠ u₂)
    (hadj_12 : (G.induce (B : Set (Fin n))).Adj u₁ u₂)
    (hnT_12 : ¬ T.Adj u₁ u₂)
    (hadj_iff : ∀ x y, (G.induce (B : Set (Fin n))).Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    {u₀ : ↥(B : Set (Fin n))} (hu₀ : u₀ ∈ (treePath T hT u₁ u₂).support) :
    let H := G.induce (B : Set (Fin n))
    ∃ (v₁ : ↥(B : Set (Fin n))) (T_span : SimpleGraph ↥(B : Set (Fin n))),
      T_span.IsTree ∧ T_span ≤ H ∧ u₀ ≠ v₁ ∧ H.Adj u₀ v₁ ∧ ¬ T_span.Adj u₀ v₁ ∧
      (∀ x y, H.Adj x y ↔ T_span.Adj x y ∨ s(x, y) = s(u₀, v₁)) := by
  intro H
  by_cases hu01 : u₀ = u₁
  · subst hu01
    exact ⟨u₂, T, hT, hTH, hne_12, hadj_12, hnT_12, hadj_iff⟩
  · have h_walk_cons : ∃ (v₁ : ↥(B : Set (Fin n))) (hadj : T.Adj u₀ v₁) (p' : T.Walk v₁ u₁),
        treePath T hT u₀ u₁ = SimpleGraph.Walk.cons hadj p' := by
      cases hp : (treePath T hT u₀ u₁ : T.Walk u₀ u₁) with
      | nil => exact False.elim (hu01 rfl)
      | @cons _ v₁ _ hadj p' => exact ⟨v₁, hadj, p', rfl⟩
    rcases h_walk_cons with ⟨v₁, hadj_v1, p', hp_u0u1⟩
    have hne_u0v1 : u₀ ≠ v₁ := hadj_v1.ne
    let T_span : SimpleGraph ↥(B : Set (Fin n)) :=
      { Adj := fun x y => (T.Adj x y ∧ s(x, y) ≠ s(u₀, v₁)) ∨ s(x, y) = s(u₁, u₂)
        symm := ⟨fun x y hxy => by
          rcases hxy with ⟨h1, h2⟩ | h1
          · exact Or.inl ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
          · exact Or.inr (by rwa [Sym2.eq_swap])⟩
        loopless := ⟨fun x hxx => by
          rcases hxx with ⟨h1, _⟩ | h1
          · exact T.loopless.irrefl x h1
          · rw [Sym2.eq_iff] at h1
            exact hne_12 (h1.elim (fun ⟨a, b⟩ => a.symm.trans b) (fun ⟨a, b⟩ => b.symm.trans a))⟩ }
    have hT_span_le : T_span ≤ H := by
      intro x y hxy
      rw [hadj_iff]
      rcases hxy with ⟨h1, _⟩ | h1
      · exact Or.inl h1
      · exact Or.inr h1
    have hnT_span : ¬ T_span.Adj u₀ v₁ := by
      intro h
      rcases h with ⟨_, hne⟩ | heq
      · exact hne rfl
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu0_1, _⟩ | ⟨hu0_2, hv1_1⟩
        · exact hu01 hu0_1
        · exact hnT_12 (hu0_2 ▸ hv1_1 ▸ hadj_v1.symm)
    have h_iff_span : ∀ x y, H.Adj x y ↔ T_span.Adj x y ∨ s(x, y) = s(u₀, v₁) := by
      intro x y
      rw [hadj_iff]
      constructor
      · rintro (hTxy | h12)
        · by_cases hseq : s(x, y) = s(u₀, v₁)
          · exact Or.inr hseq
          · exact Or.inl (Or.inl ⟨hTxy, hseq⟩)
        · exact Or.inl (Or.inr h12)
      · rintro ((⟨hTxy, _⟩ | h12) | h01)
        · exact Or.inl hTxy
        · exact Or.inr h12
        · left
          rw [Sym2.eq_iff] at h01
          rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj_v1
          · exact hadj_v1.symm
    have hT_span_conn : T_span.Connected := by
      have : Nonempty ↥(B : Set (Fin n)) := ⟨u₀⟩
      refine ⟨fun a b => ?_⟩
      suffices h_reach_u0 : ∀ x : ↥(B : Set (Fin n)), T_span.Reachable u₀ x from
        (h_reach_u0 a).symm.trans (h_reach_u0 b)
      intro x
      have walk_avoid_to_span : ∀ {c d : ↥(B : Set (Fin n))} (w : T.Walk c d),
          s(u₀, v₁) ∉ w.edges → T_span.Reachable c d := fun w hw => by
        have hw_edges : ∀ e ∈ w.edges, e ∈ T_span.edgeSet := fun e he => by
          induction e using Sym2.ind with | _ a' b' =>
          have hadj_ab : T.Adj a' b' := w.adj_of_mem_edges he
          exact Or.inl ⟨hadj_ab, fun heq => hw (heq ▸ he)⟩
        exact ⟨w.transfer T_span hw_edges⟩
      have hpart := subTree_partition T hT hadj_v1
      have h_no_edge : ∀ {c d : ↥(B : Set (Fin n))} (U : Finset ↥(B : Set (Fin n)))
          (hc : c ∈ U) (hd : d ∈ U) (hU : U = subTree T hT u₀ v₁ ∨ U = subTree T hT v₁ u₀),
          s(u₀, v₁) ∉ (treePath T hT c d).edges := by
        intro c d U hc hd hU hed
        have h_u0_mem : u₀ ∈ (treePath T hT c d).support :=
          SimpleGraph.Walk.mem_support_of_mem_edges hed (Sym2.mem_mk_left u₀ v₁)
        have h_v1_mem : v₁ ∈ (treePath T hT c d).support :=
          SimpleGraph.Walk.mem_support_of_mem_edges hed (Sym2.mem_mk_right u₀ v₁)
        rcases hU with rfl | rfl
        · simp only [subTree, mem_filter, mem_univ, true_and] at hc hd
          let w := (treePath T hT u₀ c).reverse.append (treePath T hT u₀ d)
          have hw_not_v1 : v₁ ∉ w.support := by
            intro hmem
            rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
            rcases hmem with h1 | h2
            · exact hc h1
            · exact hd (List.mem_of_mem_tail h2)
          have hsub_sp := SimpleGraph.Walk.support_toPath_subset_support w
          exact hw_not_v1 (hsub_sp (by rwa [treePath_eq_of_isPath T hT w.toPath.1 w.toPath.2]))
        · simp only [subTree, mem_filter, mem_univ, true_and] at hc hd
          let w := (treePath T hT v₁ c).reverse.append (treePath T hT v₁ d)
          have hw_not_u0 : u₀ ∉ w.support := by
            intro hmem
            rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
            rcases hmem with h1 | h2
            · exact hc h1
            · exact hd (List.mem_of_mem_tail h2)
          have hsub_sp := SimpleGraph.Walk.support_toPath_subset_support w
          exact hw_not_u0 (hsub_sp (by rwa [treePath_eq_of_isPath T hT w.toPath.1 w.toPath.2]))
      have hu1_in : u₁ ∈ subTree T hT v₁ u₀ := by
        simp only [subTree, mem_filter, mem_univ, true_and]
        have hnd := (treePath_isPath T hT u₀ u₁).support_nodup
        rw [hp_u0u1, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        rw [← treePath_eq_of_isPath T hT p' (by
          have hp2 := treePath_isPath T hT u₀ u₁
          rw [hp_u0u1, SimpleGraph.Walk.cons_isPath_iff] at hp2
          exact hp2.1)]
        exact hnd.1
      have hu2_in : u₂ ∈ subTree T hT u₀ v₁ := by
        simp only [subTree, mem_filter, mem_univ, true_and]
        intro hv1_in
        have hnd12 := (treePath_isPath T hT u₁ u₂).support_nodup
        have h_take := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT u₁ u₂).takeUntil hu₀)
        have h_drop := treePath_eq_of_isPath T hT _ ((treePath_isPath T hT u₁ u₂).dropUntil hu₀)
        have h_sp := congrArg SimpleGraph.Walk.support ((treePath T hT u₁ u₂).take_spec hu₀)
        rw [h_take, h_drop, SimpleGraph.Walk.support_append] at h_sp
        rw [← h_sp, List.nodup_append] at hnd12
        have hv1_in_u1u0 : v₁ ∈ (treePath T hT u₁ u₀).support := by
          have hrev : (treePath T hT u₀ u₁).reverse = treePath T hT u₁ u₀ :=
            treePath_eq_of_isPath T hT _ (treePath_isPath T hT u₀ u₁).reverse
          rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse, hp_u0u1, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ p'.start_mem_support
        have hv1_tail : v₁ ∈ (treePath T hT u₀ u₂).support.tail := by
          have hu0_ne2 : u₀ ≠ u₂ := by
            intro h
            subst h
            have h0 : (treePath T hT u₀ u₀).support = [u₀] := by
              rw [← treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil]
              rfl
            rw [h0, List.mem_singleton] at hv1_in
            exact hne_u0v1 hv1_in.symm
          cases hp02 : (treePath T hT u₀ u₂ : T.Walk u₀ u₂) with
          | nil => exact False.elim (hu0_ne2 rfl)
          | @cons _ w' _ hadj02 q' =>
            rw [hp02, SimpleGraph.Walk.support_cons, List.mem_cons] at hv1_in
            rw [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact hv1_in.resolve_left hne_u0v1.symm
        exact hnd12.2.2 _ hv1_in_u1u0 _ hv1_tail rfl
      have hx_union : x ∈ subTree T hT u₀ v₁ ∪ subTree T hT v₁ u₀ := by
        rw [hpart.2]; exact mem_univ x
      rcases mem_union.mp hx_union with hx1 | hx2
      · exact walk_avoid_to_span (treePath T hT u₀ x)
          (h_no_edge (subTree T hT u₀ v₁) (mem_subTree_self T hT hne_u0v1) hx1 (Or.inl rfl))
      · have h_u0_u2 : T_span.Reachable u₀ u₂ := walk_avoid_to_span (treePath T hT u₀ u₂)
          (h_no_edge (subTree T hT u₀ v₁) (mem_subTree_self T hT hne_u0v1) hu2_in (Or.inl rfl))
        have h_u2_u1 : T_span.Adj u₂ u₁ := Or.inr Sym2.eq_swap
        have h_u1_x : T_span.Reachable u₁ x := walk_avoid_to_span (treePath T hT u₁ x)
          (h_no_edge (subTree T hT v₁ u₀) hu1_in hx2 (Or.inr rfl))
        exact h_u0_u2.trans (h_u2_u1.reachable.trans h_u1_x)
    have hT_span_tree : T_span.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hT_span_conn, ?_⟩
      have hE_eq : T_span.edgeFinset = insert s(u₁, u₂) (T.edgeFinset.erase s(u₀, v₁)) := by
        ext e
        induction e using Sym2.ind with | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, mem_insert, mem_erase, SimpleGraph.mem_edgeSet]
        tauto
      have h_mem01 : s(u₀, v₁) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset ..).mpr hadj_v1
      have h_nmem12 : s(u₁, u₂) ∉ T.edgeFinset := fun h => hnT_12 ((SimpleGraph.mem_edgeFinset ..).mp h)
      have h_nmem12' : s(u₁, u₂) ∉ T.edgeFinset.erase s(u₀, v₁) := fun h =>
        h_nmem12 (mem_of_mem_erase h)
      have hcard_pos : 1 ≤ T.edgeFinset.card := card_pos.mpr ⟨s(u₀, v₁), h_mem01⟩
      have hE_card : T_span.edgeFinset.card = T.edgeFinset.card := by
        rw [hE_eq, card_insert_of_notMem h_nmem12', card_erase_of_mem h_mem01]
        omega
      have h_nat1 : Nat.card T_span.edgeSet = T_span.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      have h_nat2 : Nat.card ↥(B : Set (Fin n)) = Fintype.card ↥(B : Set (Fin n)) :=
        Nat.card_eq_fintype_card
      rw [h_nat1, hE_card, h_nat2]
      exact hT.card_edgeFinset
    exact ⟨v₁, T_span, hT_span_tree, hT_span_le, hne_u0v1,
      (hadj_iff u₀ v₁).mpr (Or.inl hadj_v1), hnT_span, h_iff_span⟩

private lemma lemma_3_23_case2_span_Z {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H T_span : SimpleGraph V) (hT_span_le : T_span ≤ H)
    {u₀ v₁ : V} (hne : u₀ ≠ v₁) (hadj_H : H.Adj u₀ v₁) (hnT : ¬ T_span.Adj u₀ v₁)
    (hadj_iff : ∀ x y, H.Adj x y ↔ T_span.Adj x y ∨ s(x, y) = s(u₀, v₁))
    (L : V → Finset (Fin q)) (hfeas_H : ∃ τ, IsProperOn H L univ τ)
    {a : ℝ} (ha_pos : 0 < a)
    (hL_u0 : a ≤ ((L u₀).card : ℝ) - ((H.neighborFinset u₀).card : ℝ)) :
    let V' := ↥{v : V | v ≠ u₀}
    let H' := H.induce {v : V | v ≠ u₀}
    let L' : V' → Finset (Fin q) := fun v => L v.1
    let N_H : (V' → Fin q) → ℕ := fun τ' =>
      ((L u₀).filter (fun c => ∀ w : V', H.Adj u₀ w.1 → τ' w ≠ c)).card
    let N_T : (V' → Fin q) → ℕ := fun τ' =>
      ((L u₀).filter (fun c => ∀ w : V', T_span.Adj u₀ w.1 → τ' w ≠ c)).card
    (∃ τ, IsProperOn T_span L univ τ) ∧
    (zTot H L univ ≤ zTot T_span L univ) ∧
    ((zTot T_span L univ : ℝ) ≤ (1 + a⁻¹) * (zTot H L univ : ℝ)) ∧
    (∀ τ' : V' → Fin q, IsProperOn H' L' univ τ' →
      a ≤ (N_H τ' : ℝ) ∧ (N_H τ' : ℝ) ≤ (N_T τ' : ℝ) ∧
        (N_T τ' : ℝ) ≤ (1 + a⁻¹) * (N_H τ' : ℝ)) ∧
    (∀ (g : V → Fin q → ℝ) (ρ : V), ρ ≠ u₀ →
      nuExp T_span L (fun τ => (g ρ (τ ρ) - nuExp T_span L (fun τ' => g ρ (τ' ρ))) ^ 2) ≤
        (1 + a⁻¹) * nuExp H L (fun τ => (g ρ (τ ρ) - nuExp H L (fun τ' => g ρ (τ' ρ))) ^ 2)) := by
  intro V' H' L' N_H N_T
  have hfeas_T : ∃ τ, IsProperOn T_span L univ τ := by
    rcases hfeas_H with ⟨τ, hτ⟩
    exact ⟨τ, hτ.1, fun x hx y hy hadj => hτ.2.1 x hx y hy (hT_span_le hadj), hτ.2.2⟩
  have hNH_ge : ∀ τ' : V' → Fin q, a ≤ (N_H τ' : ℝ) := by
    intro τ'
    let bad := (L u₀) \ (L u₀).filter (fun c => ∀ w : V', H.Adj u₀ w.1 → τ' w ≠ c)
    have hbad_sub : bad ⊆ (H.neighborFinset u₀).image
        (fun w => if hw : w ≠ u₀ then τ' ⟨w, hw⟩ else 0) := by
      intro c hc
      rw [mem_sdiff, mem_filter] at hc
      have hnot : ¬ ∀ w : V', H.Adj u₀ w.1 → τ' w ≠ c := fun h => hc.2 ⟨hc.1, h⟩
      push Not at hnot
      rcases hnot with ⟨w, hadj, hcw⟩
      rw [mem_image]
      refine ⟨w.1, (SimpleGraph.mem_neighborFinset ..).mpr hadj, ?_⟩
      have hw2 : w.1 ≠ u₀ := w.2
      rw [dif_pos hw2, hcw]
    have hbad_le : bad.card ≤ (H.neighborFinset u₀).card :=
      le_trans (card_le_card hbad_sub) card_image_le
    have hsplit : N_H τ' + bad.card = (L u₀).card := by
      dsimp only [N_H, bad]
      rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
    have hbad_r : (bad.card : ℝ) ≤ ((H.neighborFinset u₀).card : ℝ) := by exact_mod_cast hbad_le
    have hsplit_r : (N_H τ' : ℝ) + (bad.card : ℝ) = ((L u₀).card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hNH_le_NT : ∀ τ' : V' → Fin q, N_H τ' ≤ N_T τ' := fun τ' => by
    dsimp only [N_H, N_T]
    refine card_le_card fun c hc => ?_
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, fun w hadj => hc.2 w (hT_span_le hadj)⟩
  have hNT_le_NH1 : ∀ τ' : V' → Fin q, N_T τ' ≤ N_H τ' + 1 := fun τ' => by
    have hv1_ne : v₁ ≠ u₀ := hne.symm
    have hsub : (L u₀).filter (fun c => ∀ w : V', T_span.Adj u₀ w.1 → τ' w ≠ c) ⊆
        insert (τ' ⟨v₁, hv1_ne⟩) ((L u₀).filter (fun c => ∀ w : V', H.Adj u₀ w.1 → τ' w ≠ c)) := by
      intro c hc
      rw [mem_filter] at hc
      rw [mem_insert, mem_filter]
      by_cases hcv : c = τ' ⟨v₁, hv1_ne⟩
      · exact Or.inl hcv
      · refine Or.inr ⟨hc.1, fun w hadj => ?_⟩
        rw [hadj_iff] at hadj
        rcases hadj with hT | h01
        · exact hc.2 w hT
        · have hwv1 : w.1 = v₁ := by
            rw [Sym2.eq_iff] at h01
            rcases h01 with ⟨_, h⟩ | ⟨h, _⟩
            · exact h
            · exact False.elim (hne h)
          intro heq
          apply hcv
          rw [← heq]
          congr 1; exact Subtype.ext hwv1
    exact le_trans (card_le_card hsub) (card_insert_le _ _)
  have hN_bounds : ∀ τ' : V' → Fin q, IsProperOn H' L' univ τ' →
      a ≤ (N_H τ' : ℝ) ∧ (N_H τ' : ℝ) ≤ (N_T τ' : ℝ) ∧
        (N_T τ' : ℝ) ≤ (1 + a⁻¹) * (N_H τ' : ℝ) := by
    intro τ' _
    refine ⟨hNH_ge τ', by exact_mod_cast hNH_le_NT τ', ?_⟩
    have h1 : (N_T τ' : ℝ) ≤ (N_H τ' : ℝ) + 1 := by exact_mod_cast hNT_le_NH1 τ'
    have h2 : (1 : ℝ) ≤ a⁻¹ * (N_H τ' : ℝ) := by
      calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha_pos.ne').symm
        _ ≤ a⁻¹ * (N_H τ' : ℝ) := mul_le_mul_of_nonneg_left (hNH_ge τ') (inv_nonneg.mpr ha_pos.le)
    linarith
  let mkEquiv : ∀ (G₀ : SimpleGraph V) (hG₀_H : ∀ x y : V', G₀.Adj x.1 y.1 ↔ H.Adj x.1 y.1),
      {τ : V → Fin q // IsProperOn G₀ L univ τ} ≃
        Σ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
          {c : Fin q // c ∈ L u₀ ∧ ∀ w : V', G₀.Adj u₀ w.1 → τ'.1 w ≠ c} := fun G₀ hG₀_H =>
    { toFun := fun ⟨τ, hτ⟩ =>
        ⟨⟨fun w => τ w.1,
          ⟨fun w _ => hτ.1 w.1 (mem_univ _),
           fun w₁ _ w₂ _ hadj => hτ.2.1 w₁.1 (mem_univ _) w₂.1 (mem_univ _) ((hG₀_H w₁ w₂).mpr hadj),
           fun w hw => False.elim (hw (mem_univ _))⟩⟩,
         ⟨τ u₀, hτ.1 u₀ (mem_univ _), fun w hadj => (hτ.2.1 u₀ (mem_univ _) w.1 (mem_univ _) hadj).symm⟩⟩
      invFun := fun ⟨⟨τ', hτ'⟩, ⟨c, hcL, hc_adj⟩⟩ =>
        ⟨fun v => if hv : v = u₀ then c else τ' ⟨v, hv⟩,
         ⟨fun v _ => by
            by_cases hv : v = u₀
            · subst hv; simp [hcL]
            · dsimp only; rw [dif_neg hv]; exact hτ'.1 ⟨v, hv⟩ (mem_univ _),
          fun x _ y _ hadj => by
            by_cases hx : x = u₀ <;> by_cases hy : y = u₀
            · subst hx; subst hy; exact False.elim (G₀.loopless.irrefl _ hadj)
            · subst hx; dsimp only; rw [dif_pos rfl, dif_neg hy]; exact (hc_adj ⟨y, hy⟩ hadj).symm
            · subst hy; dsimp only; rw [dif_neg hx, dif_pos rfl]; exact hc_adj ⟨x, hx⟩ hadj.symm
            · dsimp only; rw [dif_neg hx, dif_neg hy]
              exact hτ'.2.1 ⟨x, hx⟩ (mem_univ _) ⟨y, hy⟩ (mem_univ _) ((hG₀_H ⟨x, hx⟩ ⟨y, hy⟩).mp hadj),
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        ext v; by_cases hv : v = u₀ <;> simp [hv]
      right_inv := fun ⟨⟨τ', hτ'⟩, ⟨c, hcL, hc_adj⟩⟩ => by
        have h1 : (⟨fun w : V' => if hv : w.1 = u₀ then c else τ' ⟨w.1, hv⟩,
            ⟨fun w _ => by
               have hw2 : w.1 ≠ u₀ := w.2; dsimp only; rw [dif_neg hw2]; exact hτ'.1 w (mem_univ _),
             fun w₁ _ w₂ _ hadj => by
               have hw1 : w₁.1 ≠ u₀ := w₁.2; have hw2 : w₂.1 ≠ u₀ := w₂.2
               dsimp only; rw [dif_neg hw1, dif_neg hw2]; exact hτ'.2.1 w₁ (mem_univ _) w₂ (mem_univ _) hadj,
             fun w hw => False.elim (hw (mem_univ _))⟩⟩ : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}) = ⟨τ', hτ'⟩ :=
          Subtype.ext (funext fun w => dif_neg w.2)
        refine Sigma.ext h1 ?_
        refine (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr (dif_pos rfl)
        constructor
        · rintro ⟨hx, hw⟩
          refine ⟨hx, fun w hadj => ?_⟩
          have h2 := hw w hadj
          dsimp only at h2
          rwa [dif_neg w.2] at h2
        · rintro ⟨hx, hw⟩
          refine ⟨hx, fun w hadj => ?_⟩
          dsimp only
          rw [dif_neg w.2]
          exact hw w hadj }
  let hH_equiv := mkEquiv H (fun _ _ => Iff.rfl)
  let hT_equiv := mkEquiv T_span (fun x y => by
    rw [hadj_iff]; constructor
    · exact Or.inl
    · rintro (h | h01)
      · exact h
      · rw [Sym2.eq_iff] at h01
        rcases h01 with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact False.elim (x.2 hx)
        · exact False.elim (y.2 hy))
  have hcard_c : ∀ (G₀ : SimpleGraph V) (τ' : V' → Fin q),
      Fintype.card {c : Fin q // c ∈ L u₀ ∧ ∀ w : V', G₀.Adj u₀ w.1 → τ' w ≠ c} =
        ((L u₀).filter (fun c => ∀ w : V', G₀.Adj u₀ w.1 → τ' w ≠ c)).card := fun G₀ τ' => by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => ⟨c, mem_filter.mpr hc⟩
        invFun := fun ⟨c, hc⟩ => ⟨c, mem_filter.mp hc⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hZH_sum : zTot H L univ =
      ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, N_H τ'.1 := by
    rw [zTot, Nat.card_eq_fintype_card, Fintype.card_congr hH_equiv, Fintype.card_sigma]
    refine sum_congr rfl fun τ' _ => hcard_c H τ'.1
  have hZT_sum : zTot T_span L univ =
      ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, N_T τ'.1 := by
    rw [zTot, Nat.card_eq_fintype_card, Fintype.card_congr hT_equiv, Fintype.card_sigma]
    refine sum_congr rfl fun τ' _ => hcard_c T_span τ'.1
  have hZ_le : zTot H L univ ≤ zTot T_span L univ := by
    rw [hZH_sum, hZT_sum]
    exact sum_le_sum fun τ' _ => hNH_le_NT τ'.1
  have hZ_ub : (zTot T_span L univ : ℝ) ≤ (1 + a⁻¹) * (zTot H L univ : ℝ) := by
    have h1 : (zTot T_span L univ : ℝ) =
        ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, (N_T τ'.1 : ℝ) := by
      rw [hZT_sum]; push_cast; rfl
    have h2 : (zTot H L univ : ℝ) =
        ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, (N_H τ'.1 : ℝ) := by
      rw [hZH_sum]; push_cast; rfl
    rw [h1, h2, mul_sum]
    exact sum_le_sum fun τ' _ => (hN_bounds τ'.1 τ'.2).2.2
  refine ⟨hfeas_T, hZ_le, hZ_ub, hN_bounds, fun g ρ hρ => ?_⟩
  let m := nuExp H L (fun τ => g ρ (τ ρ))
  have hmin : nuExp T_span L (fun τ => (g ρ (τ ρ) - nuExp T_span L (fun τ' => g ρ (τ' ρ))) ^ 2) ≤
      nuExp T_span L (fun τ => (g ρ (τ ρ) - m) ^ 2) := by
    have hsh := nuExp_shift_sq T_span L hfeas_T (fun τ => g ρ (τ ρ)) m
    have hsq_nn : 0 ≤ (nuExp T_span L (fun τ => g ρ (τ ρ)) - m) ^ 2 := sq_nonneg _
    linarith
  have hcomp_m : nuExp T_span L (fun τ => (g ρ (τ ρ) - m) ^ 2) ≤
      (1 + a⁻¹) * nuExp H L (fun τ => (g ρ (τ ρ) - m) ^ 2) := by
    have hZT_pos : (0 : ℝ) < zTot T_span L univ := by exact_mod_cast zTot_pos_of_univ T_span L hfeas_T univ
    have hZH_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
    have hZ_inv : ((zTot T_span L univ : ℝ))⁻¹ ≤ (zTot H L univ : ℝ)⁻¹ :=
      inv_anti₀ hZH_pos (by exact_mod_cast hZ_le)
    have hsumT : ∑ τ : {τ : V → Fin q // IsProperOn T_span L univ τ}, (g ρ (τ.1 ρ) - m) ^ 2 =
        ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
          (N_T τ'.1 : ℝ) * (g ρ (τ'.1 ⟨ρ, hρ⟩) - m) ^ 2 := by
      rw [Fintype.sum_equiv hT_equiv (fun τ => (g ρ (τ.1 ρ) - m) ^ 2)
        (fun x => (g ρ (x.1.1 ⟨ρ, hρ⟩) - m) ^ 2) (fun ⟨_, _⟩ => rfl),
        Fintype.sum_sigma]
      refine sum_congr rfl fun τ' _ => ?_
      dsimp only
      rw [sum_const, card_univ, nsmul_eq_mul, hcard_c T_span τ'.1]
    have hsumH : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (g ρ (τ.1 ρ) - m) ^ 2 =
        ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
          (N_H τ'.1 : ℝ) * (g ρ (τ'.1 ⟨ρ, hρ⟩) - m) ^ 2 := by
      rw [Fintype.sum_equiv hH_equiv (fun τ => (g ρ (τ.1 ρ) - m) ^ 2)
        (fun x => (g ρ (x.1.1 ⟨ρ, hρ⟩) - m) ^ 2) (fun ⟨_, _⟩ => rfl),
        Fintype.sum_sigma]
      refine sum_congr rfl fun τ' _ => ?_
      dsimp only
      rw [sum_const, card_univ, nsmul_eq_mul, hcard_c H τ'.1]
    dsimp only [nuExp]
    rw [hsumT, hsumH, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    have hsum_le : ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
          (N_T τ'.1 : ℝ) * (g ρ (τ'.1 ⟨ρ, hρ⟩) - m) ^ 2 ≤
        (1 + a⁻¹) * ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
          (N_H τ'.1 : ℝ) * (g ρ (τ'.1 ⟨ρ, hρ⟩) - m) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun τ' _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN_bounds τ'.1 τ'.2).2.2 (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
        (N_H τ'.1 : ℝ) * (g ρ (τ'.1 ⟨ρ, hρ⟩) - m) ^ 2 :=
      sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    exact mul_le_mul hsum_le hZ_inv (inv_nonneg.mpr hZT_pos.le)
      (mul_nonneg (by positivity) hsum_nn)
  exact le_trans hmin hcomp_m

private lemma lemma_3_23_case2_beta_card {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H T_span : SimpleGraph V) (hT_span : T_span.IsTree) (hT_span_le : T_span ≤ H)
    {u₀ v₁ : V} (hne : u₀ ≠ v₁) (hadj_H : H.Adj u₀ v₁) (hnT : ¬ T_span.Adj u₀ v₁)
    (hadj_iff : ∀ x y, H.Adj x y ↔ T_span.Adj x y ∨ s(x, y) = s(u₀, v₁))
    (L : V → Finset (Fin q)) (hfeas_H : ∃ τ, IsProperOn H L univ τ) :
    let S_bad : Finset (Fin q) := univ.filter (fun c =>
      0 < zCard T_span L univ u₀ c ∧
      zCard T_span L univ u₀ c < 2 * (zCard T_span L univ u₀ c - zCard H L univ u₀ c))
    S_bad.card ≤ 2 := by
  intro S_bad
  let V' := ↥{v : V | v ≠ u₀}
  let H' := H.induce {v : V | v ≠ u₀}
  have hv1_ne : v₁ ≠ u₀ := hne.symm
  let v₁' : V' := ⟨v₁, hv1_ne⟩
  have hwalk_cons : ∃ (v₂ : V) (hadj : T_span.Adj u₀ v₂) (p' : T_span.Walk v₂ v₁),
      treePath T_span hT_span u₀ v₁ = SimpleGraph.Walk.cons hadj p' := by
    cases hp : (treePath T_span hT_span u₀ v₁ : T_span.Walk u₀ v₁) with
    | nil => exact False.elim (hne rfl)
    | @cons _ v₂ _ hadj p' => exact ⟨v₂, hadj, p', rfl⟩
  rcases hwalk_cons with ⟨v₂, hadj_u0v2, p', hp_u0v1⟩
  have hv2_ne : v₂ ≠ u₀ := hadj_u0v2.ne'
  let v₂' : V' := ⟨v₂, hv2_ne⟩
  let C₀ : H'.ConnectedComponent := H'.connectedComponentMk v₁'
  have hT_ind : T_span.induce {v : V | v ≠ u₀} = H' := by
    ext x y; change T_span.Adj x.1 y.1 ↔ H.Adj x.1 y.1
    rw [hadj_iff]; constructor
    · exact Or.inl
    · rintro (h | heq)
      · exact h
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact False.elim (x.2 hx)
        · exact False.elim (y.2 hy)
  have hu0_notin_p' : u₀ ∉ p'.support := by
    have hp_is := treePath_isPath T_span hT_span u₀ v₁
    rw [hp_u0v1, SimpleGraph.Walk.cons_isPath_iff] at hp_is
    exact hp_is.2
  have hv2_C0 : H'.connectedComponentMk v₂' = C₀ := by
    rw [SimpleGraph.ConnectedComponent.eq]
    have hp'_in : ∀ w ∈ p'.support, w ∈ ({v : V | v ≠ u₀} : Set V) := fun w hw h => hu0_notin_p' (h ▸ hw)
    let q' : H'.Walk v₂' v₁' := (p'.induce _ hp'_in).transfer H' (fun e he => by
      induction e using Sym2.ind with | _ a b =>
      exact hT_span_le ((p'.induce _ hp'_in).adj_of_mem_edges he))
    exact ⟨q'⟩
  have hC0_T_nbr : ∀ w : V', H'.connectedComponentMk w = C₀ → T_span.Adj u₀ w.1 → w = v₂' := by
    intro w hwC hadj_w
    by_contra hw_ne
    have hreach : H'.Reachable v₂' w := SimpleGraph.ConnectedComponent.eq.mp (hv2_C0.trans hwC.symm)
    rcases hreach with ⟨q⟩
    let qP := q.toPath
    let qT : T_span.Walk v₂ w.1 := qP.1.map ⟨Subtype.val, fun {a b} h => by rw [← hT_ind] at h; exact h⟩
    have hqT_path : qT.IsPath := qP.2.map Subtype.val_injective
    have hu0_notin_qT : u₀ ∉ qT.support := by
      intro hmem
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨x, _, hxu⟩
      exact x.2 hxu
    let alt : T_span.Walk v₂ w.1 :=
      SimpleGraph.Walk.cons hadj_u0v2.symm (SimpleGraph.Walk.cons hadj_w SimpleGraph.Walk.nil)
    have halt_path : alt.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj_w.ne]), ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hv2_ne, fun h => hw_ne (Subtype.ext h.symm)⟩
    have h_eq : qT = alt :=
      (treePath_eq_of_isPath T_span hT_span qT hqT_path).trans
        (treePath_eq_of_isPath T_span hT_span alt halt_path).symm
    apply hu0_notin_qT
    rw [h_eq]
    simp [alt]
  let V_C0 := ↥{w : V' | H'.connectedComponentMk w = C₀}
  let V_rest := ↥{w : V' | H'.connectedComponentMk w ≠ C₀}
  let T₀ := H'.induce {w : V' | H'.connectedComponentMk w = C₀}
  let H_rest := H'.induce {w : V' | H'.connectedComponentMk w ≠ C₀}
  let L₀ : V_C0 → Finset (Fin q) := fun w => L w.1.1
  let L_c_H : Fin q → V' → Finset (Fin q) := fun c v => if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
  let L_c_T : Fin q → V' → Finset (Fin q) := fun c v => if T_span.Adj u₀ v.1 then (L v.1).erase c else L v.1
  let L_rest_c : Fin q → V_rest → Finset (Fin q) := fun c w =>
    if T_span.Adj u₀ w.1.1 then (L w.1.1).erase c else L w.1.1
  have hv1_C0 : H'.connectedComponentMk v₁' = C₀ := rfl
  let v₁₀ : V_C0 := ⟨v₁', hv1_C0⟩
  let v₂₀ : V_C0 := ⟨v₂', hv2_C0⟩
  have hfeas_T : ∃ τ, IsProperOn T_span L univ τ := by
    rcases hfeas_H with ⟨τ, hτ⟩
    exact ⟨τ, hτ.1, fun x hx y hy hadj => hτ.2.1 x hx y hy (hT_span_le hadj), hτ.2.2⟩
  have htv_T := nuExp_total_variance T_span L hfeas_T u₀ (fun _ => 0)
  have htv_H := nuExp_total_variance H L hfeas_H u₀ (fun _ => 0)
  let Z₀ := Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀}
  have hZ0_pos : 0 < Z₀ := by
    rcases hfeas_H with ⟨τ, hτ⟩
    have hτ₀ : IsProperOn T₀ L₀ univ (fun w => τ w.1.1) :=
      ⟨fun w _ => hτ.1 w.1.1 (mem_univ _),
       fun w₁ _ w₂ _ hadj => hτ.2.1 w₁.1.1 (mem_univ _) w₂.1.1 (mem_univ _) hadj,
       fun w hw => False.elim (hw (mem_univ _))⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨fun w => τ w.1.1, hτ₀⟩⟩
  let C₁ : Fin q → ℕ := fun c => Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ = c}
  let C₂ : Fin q → ℕ := fun c => Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ = c}
  have hsum_C1 : ∑ c : Fin q, C₁ c = Z₀ := by
    let e : {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀} ≃
        Σ c : Fin q, {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ = c} :=
      { toFun := fun ⟨τ₀, h⟩ => ⟨τ₀ v₁₀, ⟨τ₀, h, rfl⟩⟩
        invFun := fun ⟨_, ⟨τ₀, h, _⟩⟩ => ⟨τ₀, h⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨c, ⟨τ₀, h, hc⟩⟩ => by subst hc; rfl }
    dsimp only [Z₀]
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hsum_C2 : ∑ c : Fin q, C₂ c = Z₀ := by
    let e : {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀} ≃
        Σ c : Fin q, {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ = c} :=
      { toFun := fun ⟨τ₀, h⟩ => ⟨τ₀ v₂₀, ⟨τ₀, h, rfl⟩⟩
        invFun := fun ⟨_, ⟨τ₀, h, _⟩⟩ => ⟨τ₀, h⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨c, ⟨τ₀, h, hc⟩⟩ => by subst hc; rfl }
    dsimp only [Z₀]
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hbad_ineq : ∀ c ∈ S_bad, Z₀ < 2 * C₁ c + C₂ c := by
    intro c hc_mem
    rw [mem_filter] at hc_mem
    rcases hc_mem.2 with ⟨hzc_T, h_lt⟩
    have hc_L : c ∈ L u₀ := (htv_T.1 c hzc_T).1
    have hzT_eq : zTot H' (L_c_T c) univ = zCard T_span L univ u₀ c := by
      have h1 := (htv_T.1 c hzc_T).2.2
      have hT_ind' : T_span.induce {v : V | v ≠ u₀} = H' := hT_ind
      rw [hT_ind'] at h1
      exact h1
    have hzH_eq : zTot H' (L_c_H c) univ = zCard H L univ u₀ c := by
      by_cases hzc_H : 0 < zCard H L univ u₀ c
      · exact (htv_H.1 c hzc_H).2.2
      · have h0 : zCard H L univ u₀ c = 0 := Nat.eq_zero_of_not_pos hzc_H
        rw [h0]
        by_contra hne0
        have hpos : 0 < zTot H' (L_c_H c) univ := Nat.pos_of_ne_zero hne0
        rw [zTot, Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos
        rcases hpos with ⟨⟨τ', hτ'⟩⟩
        let τ : V → Fin q := fun v => if hv : v = u₀ then c else τ' ⟨v, hv⟩
        have hτ_prop : IsProperOn H L univ τ ∧ τ u₀ = c := by
          refine ⟨⟨fun x _ => ?_, fun x _ y _ hadj => ?_, fun x hx => False.elim (hx (mem_univ _))⟩, by simp [τ]⟩
          · by_cases hx : x = u₀
            · subst hx; simp [τ, hc_L]
            · simp only [τ, dif_neg hx]
              have hm := hτ'.1 ⟨x, hx⟩ (mem_univ _)
              dsimp only [L_c_H] at hm; split_ifs at hm
              · exact (mem_erase.mp hm).2
              · exact hm
          · by_cases hx : x = u₀ <;> by_cases hy : y = u₀
            · subst hx; subst hy; exact False.elim (H.loopless.irrefl _ hadj)
            · subst hx; simp only [τ, dif_pos rfl, dif_neg hy]
              have hm := hτ'.1 ⟨y, hy⟩ (mem_univ _)
              dsimp only [L_c_H] at hm; rw [if_pos hadj] at hm
              exact (mem_erase.mp hm).1.symm
            · subst hy; simp only [τ, dif_neg hx, dif_pos rfl]
              have hm := hτ'.1 ⟨x, hx⟩ (mem_univ _)
              dsimp only [L_c_H] at hm; rw [if_pos hadj.symm] at hm
              exact (mem_erase.mp hm).1
            · simp only [τ, dif_neg hx, dif_neg hy]
              exact hτ'.2.1 ⟨x, hx⟩ (mem_univ _) ⟨y, hy⟩ (mem_univ _) hadj
        have hpos_z : 0 < zCard H L univ u₀ c := by
          rw [zCard, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
          exact ⟨⟨τ, hτ_prop⟩⟩
        exact hzc_H hpos_z
    let eT : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'} ≃
        {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ ≠ c} ×
        {τ_r : V_rest → Fin q // IsProperOn H_rest (L_rest_c c) univ τ_r} :=
      { toFun := fun ⟨τ', hτ'⟩ =>
          ⟨⟨fun w => τ' w.1,
            ⟨fun w _ => by
              have hm := hτ'.1 w.1 (mem_univ _)
              dsimp only [L_c_T] at hm; split_ifs at hm
              · exact (mem_erase.mp hm).2
              · exact hm,
             fun w₁ _ w₂ _ hadj => hτ'.2.1 w₁.1 (mem_univ _) w₂.1 (mem_univ _) hadj,
             fun w hw => False.elim (hw (mem_univ _))⟩,
            by
              have hm := hτ'.1 v₂' (mem_univ _)
              dsimp only [L_c_T] at hm; rw [if_pos hadj_u0v2] at hm
              exact (mem_erase.mp hm).1⟩,
           ⟨fun w => τ' w.1,
            ⟨fun w _ => hτ'.1 w.1 (mem_univ _),
             fun w₁ _ w₂ _ hadj => hτ'.2.1 w₁.1 (mem_univ _) w₂.1 (mem_univ _) hadj,
             fun w hw => False.elim (hw (mem_univ _))⟩⟩⟩
        invFun := fun ⟨⟨τ₀, hτ₀, hne2⟩, ⟨τ_r, hτ_r⟩⟩ =>
          ⟨fun w => if hw : H'.connectedComponentMk w = C₀ then τ₀ ⟨w, hw⟩ else τ_r ⟨w, hw⟩,
           ⟨fun w _ => by
              by_cases hw : H'.connectedComponentMk w = C₀
              · simp only [dif_pos hw]
                dsimp only [L_c_T]
                split_ifs with hadj
                · have hwv2 : w = v₂' := hC0_T_nbr w hw hadj
                  refine mem_erase.mpr ⟨?_, hτ₀.1 ⟨w, hw⟩ (mem_univ _)⟩
                  convert hne2 using 1; congr 1; exact Subtype.ext hwv2
                · exact hτ₀.1 ⟨w, hw⟩ (mem_univ _)
              · simp only [dif_neg hw]
                exact hτ_r.1 ⟨w, hw⟩ (mem_univ _),
            fun w₁ _ w₂ _ hadj => by
              have hcomp : H'.connectedComponentMk w₁ = H'.connectedComponentMk w₂ :=
                SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
              by_cases hw1 : H'.connectedComponentMk w₁ = C₀
              · have hw2 : H'.connectedComponentMk w₂ = C₀ := hcomp.symm.trans hw1
                simp only [dif_pos hw1, dif_pos hw2]
                exact hτ₀.2.1 ⟨w₁, hw1⟩ (mem_univ _) ⟨w₂, hw2⟩ (mem_univ _) hadj
              · have hw2 : H'.connectedComponentMk w₂ ≠ C₀ := fun h => hw1 (hcomp.trans h)
                simp only [dif_neg hw1, dif_neg hw2]
                exact hτ_r.2.1 ⟨w₁, hw1⟩ (mem_univ _) ⟨w₂, hw2⟩ (mem_univ _) hadj,
            fun w hw => False.elim (hw (mem_univ _))⟩⟩
        left_inv := fun ⟨τ', _⟩ => by
          ext w; by_cases hw : H'.connectedComponentMk w = C₀ <;> simp [hw]
        right_inv := fun ⟨⟨τ₀, _, _⟩, ⟨τ_r, _⟩⟩ => by
          refine Prod.ext (Subtype.ext (funext fun w => ?_)) (Subtype.ext (funext fun w => ?_))
          · have hw2 : H'.connectedComponentMk w.1 = C₀ := w.2
            dsimp only; rw [dif_pos hw2]
          · have hw2 : H'.connectedComponentMk w.1 ≠ C₀ := w.2
            dsimp only; rw [dif_neg hw2] }
    let eH : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} ≃
        {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ ≠ c ∧ τ₀ v₂₀ ≠ c} ×
        {τ_r : V_rest → Fin q // IsProperOn H_rest (L_rest_c c) univ τ_r} :=
      { toFun := fun ⟨τ', hτ'⟩ =>
          ⟨⟨fun w => τ' w.1,
            ⟨fun w _ => by
              have hm := hτ'.1 w.1 (mem_univ _)
              dsimp only [L_c_H] at hm; split_ifs at hm
              · exact (mem_erase.mp hm).2
              · exact hm,
             fun w₁ _ w₂ _ hadj => hτ'.2.1 w₁.1 (mem_univ _) w₂.1 (mem_univ _) hadj,
             fun w hw => False.elim (hw (mem_univ _))⟩,
            by
              have hm := hτ'.1 v₁' (mem_univ _)
              dsimp only [L_c_H] at hm; rw [if_pos hadj_H] at hm
              exact (mem_erase.mp hm).1,
            by
              have hm := hτ'.1 v₂' (mem_univ _)
              dsimp only [L_c_H] at hm; rw [if_pos (hT_span_le hadj_u0v2)] at hm
              exact (mem_erase.mp hm).1⟩,
           ⟨fun w => τ' w.1,
            ⟨fun w _ => by
              have hm := hτ'.1 w.1 (mem_univ _)
              dsimp only [L_c_H, L_rest_c] at hm ⊢
              by_cases hadjT : T_span.Adj u₀ w.1.1
              · rw [if_pos (hT_span_le hadjT)] at hm; rwa [if_pos hadjT]
              · have hnH : ¬ H.Adj u₀ w.1.1 := by
                  intro h; rw [hadj_iff] at h
                  rcases h with h | h01
                  · exact hadjT h
                  · rw [Sym2.eq_iff] at h01
                    rcases h01 with ⟨_, hw1⟩ | ⟨_, hw0⟩
                    · have hwv1 : w.1 = v₁' := Subtype.ext hw1
                      exact w.2 (by rw [hwv1])
                    · exact w.1.2 hw0
                rw [if_neg hnH] at hm; rwa [if_neg hadjT],
             fun w₁ _ w₂ _ hadj => hτ'.2.1 w₁.1 (mem_univ _) w₂.1 (mem_univ _) hadj,
             fun w hw => False.elim (hw (mem_univ _))⟩⟩⟩
        invFun := fun ⟨⟨τ₀, hτ₀, hne1, hne2⟩, ⟨τ_r, hτ_r⟩⟩ =>
          ⟨fun w => if hw : H'.connectedComponentMk w = C₀ then τ₀ ⟨w, hw⟩ else τ_r ⟨w, hw⟩,
           ⟨fun w _ => by
              by_cases hw : H'.connectedComponentMk w = C₀
              · simp only [dif_pos hw]
                dsimp only [L_c_H]
                split_ifs with hadj
                · rw [hadj_iff] at hadj
                  rcases hadj with hT | h01
                  · have hwv2 : w = v₂' := hC0_T_nbr w hw hT
                    refine mem_erase.mpr ⟨?_, hτ₀.1 ⟨w, hw⟩ (mem_univ _)⟩
                    convert hne2 using 1; congr 1; exact Subtype.ext hwv2
                  · have hwv1 : w = v₁' := by
                      rw [Sym2.eq_iff] at h01
                      rcases h01 with ⟨_, h⟩ | ⟨_, h⟩
                      · exact Subtype.ext h
                      · exact False.elim (w.2 h)
                    refine mem_erase.mpr ⟨?_, hτ₀.1 ⟨w, hw⟩ (mem_univ _)⟩
                    convert hne1 using 1; congr 1; exact Subtype.ext hwv1
                · exact hτ₀.1 ⟨w, hw⟩ (mem_univ _)
              · simp only [dif_neg hw]
                have hm := hτ_r.1 ⟨w, hw⟩ (mem_univ _)
                dsimp only [L_c_H, L_rest_c] at hm ⊢
                by_cases hadjT : T_span.Adj u₀ w.1
                · rw [if_pos hadjT] at hm; rwa [if_pos (hT_span_le hadjT)]
                · have hnH : ¬ H.Adj u₀ w.1 := by
                    intro h; rw [hadj_iff] at h
                    rcases h with h | h01
                    · exact hadjT h
                    · rw [Sym2.eq_iff] at h01
                      rcases h01 with ⟨_, hw1⟩ | ⟨_, hw0⟩
                      · have hwv1 : w = v₁' := Subtype.ext hw1
                        exact hw (by rw [hwv1])
                      · exact w.2 hw0
                  rw [if_neg hadjT] at hm; rwa [if_neg hnH],
            fun w₁ _ w₂ _ hadj => by
              have hcomp : H'.connectedComponentMk w₁ = H'.connectedComponentMk w₂ :=
                SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
              by_cases hw1 : H'.connectedComponentMk w₁ = C₀
              · have hw2 : H'.connectedComponentMk w₂ = C₀ := hcomp.symm.trans hw1
                simp only [dif_pos hw1, dif_pos hw2]
                exact hτ₀.2.1 ⟨w₁, hw1⟩ (mem_univ _) ⟨w₂, hw2⟩ (mem_univ _) hadj
              · have hw2 : H'.connectedComponentMk w₂ ≠ C₀ := fun h => hw1 (hcomp.trans h)
                simp only [dif_neg hw1, dif_neg hw2]
                exact hτ_r.2.1 ⟨w₁, hw1⟩ (mem_univ _) ⟨w₂, hw2⟩ (mem_univ _) hadj,
            fun w hw => False.elim (hw (mem_univ _))⟩⟩
        left_inv := fun ⟨τ', _⟩ => by
          ext w; by_cases hw : H'.connectedComponentMk w = C₀ <;> simp [hw]
        right_inv := fun ⟨⟨τ₀, _, _, _⟩, ⟨τ_r, _⟩⟩ => by
          refine Prod.ext (Subtype.ext (funext fun w => ?_)) (Subtype.ext (funext fun w => ?_))
          · have hw2 : H'.connectedComponentMk w.1 = C₀ := w.2
            dsimp only; rw [dif_pos hw2]
          · have hw2 : H'.connectedComponentMk w.1 ≠ C₀ := w.2
            dsimp only; rw [dif_neg hw2] }
    let A_c := Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ ≠ c}
    let B_c := Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ ≠ c ∧ τ₀ v₂₀ ≠ c}
    let R_c := Fintype.card {τ_r : V_rest → Fin q // IsProperOn H_rest (L_rest_c c) univ τ_r}
    have hzT_prod : zCard T_span L univ u₀ c = A_c * R_c := by
      rw [← hzT_eq, zTot, Nat.card_eq_fintype_card, Fintype.card_congr eT, Fintype.card_prod]
    have hzH_prod : zCard H L univ u₀ c = B_c * R_c := by
      rw [← hzH_eq, zTot, Nat.card_eq_fintype_card, Fintype.card_congr eH, Fintype.card_prod]
    rw [hzT_prod, hzH_prod] at h_lt
    have hR_pos : 0 < R_c := by
      rw [hzT_prod] at hzc_T
      exact Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.pos_iff_ne_zero.mp hzc_T))
    have hA_lt : A_c < 2 * (A_c - B_c) := by
      have h1 : A_c * R_c < (2 * (A_c - B_c)) * R_c := by
        calc A_c * R_c < 2 * (A_c * R_c - B_c * R_c) := h_lt
          _ = 2 * ((A_c - B_c) * R_c) := by rw [Nat.sub_mul]
          _ = (2 * (A_c - B_c)) * R_c := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have h_AC2 : A_c + C₂ c = Z₀ := by
      let e : {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀} ≃
          {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ ≠ c} ⊕
          {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ = c} :=
        { toFun := fun ⟨τ₀, h⟩ => if hne2 : τ₀ v₂₀ ≠ c then Sum.inl ⟨τ₀, h, hne2⟩ else Sum.inr ⟨τ₀, h, not_ne_iff.mp hne2⟩
          invFun := fun s => match s with | Sum.inl x => ⟨x.1, x.2.1⟩ | Sum.inr x => ⟨x.1, x.2.1⟩
          left_inv := fun ⟨τ₀, _⟩ => by by_cases h : τ₀ v₂₀ ≠ c <;> simp [h]
          right_inv := fun s => by cases s with | inl x => simp [x.2.2] | inr x => simp [x.2.2] }
      dsimp only [Z₀]
      rw [Fintype.card_congr e, Fintype.card_sum]
    have h_diff_le : A_c - B_c ≤ C₁ c := by
      let e : {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₂₀ ≠ c} ≃
          {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ ≠ c ∧ τ₀ v₂₀ ≠ c} ⊕
          {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ = c ∧ τ₀ v₂₀ ≠ c} :=
        { toFun := fun ⟨τ₀, h, h2⟩ => if hne1 : τ₀ v₁₀ ≠ c then Sum.inl ⟨τ₀, h, hne1, h2⟩
            else Sum.inr ⟨τ₀, h, not_ne_iff.mp hne1, h2⟩
          invFun := fun s => match s with | Sum.inl x => ⟨x.1, x.2.1, x.2.2.2⟩ | Sum.inr x => ⟨x.1, x.2.1, x.2.2.2⟩
          left_inv := fun ⟨τ₀, _, _⟩ => by by_cases h : τ₀ v₁₀ ≠ c <;> simp [h]
          right_inv := fun s => by cases s with | inl x => simp [x.2.2.1] | inr x => simp [x.2.2.1] }
      have hcard_eq : A_c = B_c + Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ = c ∧ τ₀ v₂₀ ≠ c} := by
        dsimp only [A_c]
        rw [Fintype.card_congr e, Fintype.card_sum]
      have hle_C1 : Fintype.card {τ₀ : V_C0 → Fin q // IsProperOn T₀ L₀ univ τ₀ ∧ τ₀ v₁₀ = c ∧ τ₀ v₂₀ ≠ c} ≤ C₁ c := by
        refine Fintype.card_le_of_injective (fun x => ⟨x.1, x.2.1, x.2.2.1⟩) (fun x y h => by
          cases x; cases y; simp only [Subtype.mk.injEq] at h ⊢; exact h)
      omega
    omega
  by_contra hgt
  push Not at hgt
  have hsum_lt : S_bad.card * Z₀ < ∑ c ∈ S_bad, (2 * C₁ c + C₂ c) := by
    calc S_bad.card * Z₀ = ∑ _c ∈ S_bad, Z₀ := by rw [sum_const, smul_eq_mul]
      _ < ∑ c ∈ S_bad, (2 * C₁ c + C₂ c) := by
          refine Finset.sum_lt_sum (fun c hc => (hbad_ineq c hc).le) ?_
          have hne_sb : S_bad.Nonempty := card_pos.mp (by omega)
          rcases hne_sb with ⟨c, hc⟩
          exact ⟨c, hc, hbad_ineq c hc⟩
  have hsum_le : ∑ c ∈ S_bad, (2 * C₁ c + C₂ c) ≤ 3 * Z₀ := by
    calc ∑ c ∈ S_bad, (2 * C₁ c + C₂ c)
        ≤ ∑ c : Fin q, (2 * C₁ c + C₂ c) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * (∑ c : Fin q, C₁ c) + ∑ c : Fin q, C₂ c := by
          rw [sum_add_distrib, mul_sum]
      _ = 3 * Z₀ := by rw [hsum_C1, hsum_C2]; ring
  have h3_le : 3 * Z₀ ≤ S_bad.card * Z₀ := Nat.mul_le_mul_right Z₀ hgt
  omega

private lemma fintype_sum_le_of_inj {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (hg : Function.Injective g) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a : α, f (g a) ≤ ∑ b : β, f b := by
  classical
  calc ∑ a : α, f (g a) = ∑ b ∈ univ.image g, f b :=
        (Finset.sum_image (fun x _ y _ h => hg h)).symm
    _ ≤ ∑ b : β, f b := sum_le_univ_sum_of_nonneg hf

private lemma sq_sub_le_two_sq (x y : ℝ) : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x + y)]

private lemma lemma_3_23_case2_cond {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    (H T_span : SimpleGraph V) (hT_span : T_span.IsTree) (hT_span_le : T_span ≤ H)
    {u₀ v₁ : V} (hne : u₀ ≠ v₁) (hadj_H : H.Adj u₀ v₁) (hnT : ¬ T_span.Adj u₀ v₁)
    (hadj_iff : ∀ x y, H.Adj x y ↔ T_span.Adj x y ∨ s(x, y) = s(u₀, v₁))
    (L : V → Finset (Fin q)) (hfeas_H : ∃ τ, IsProperOn H L univ τ)
    {a : ℝ} (ha_pos : 0 < a) (ha_ge_8 : 8 ≤ a)
    (hL_u0 : a ≤ ((L u₀).card : ℝ) - ((H.neighborFinset u₀).card : ℝ))
    (P' : Finset V) (hP'_sub : ∀ ρ ∈ P', ρ ≠ u₀)
    (g_cent : V → Fin q → ℝ) :
    let V' := ↥{v : V | v ≠ u₀}
    let H' := H.induce {v : V | v ≠ u₀}
    let T' := T_span.induce {v : V | v ≠ u₀}
    let L_c_H : Fin q → V' → Finset (Fin q) := fun c v => if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
    let L_c_T : Fin q → V' → Finset (Fin q) := fun c v => if T_span.Adj u₀ v.1 then (L v.1).erase c else L v.1
    let extend : Fin q → (V' → Fin q) → V → Fin q := fun c τ' v => if hv : v = u₀ then c else τ' ⟨v, hv⟩
    let F' : (V → Fin q) → ℝ := fun τ => ∑ ρ ∈ P', g_cent ρ (τ ρ)
    let condF'_H : Fin q → ℝ := fun c =>
      if 0 < zCard H L univ u₀ c then nuExp H' (L_c_H c) (fun τ' => F' (extend c τ')) else 0
    let condF'_T : Fin q → ℝ := fun c =>
      if 0 < zCard T_span L univ u₀ c then nuExp T' (L_c_T c) (fun τ' => F' (extend c τ')) else 0
    nuExp H L (fun τ => (condF'_H (τ u₀) - nuExp H L F') ^ 2) ≤
      16 * nuExp T_span L (fun τ => (condF'_T (τ u₀) - nuExp T_span L F') ^ 2) +
        (4 * (1 + a⁻¹) / a) * nuExp T_span L (fun τ => (F' τ - nuExp T_span L F') ^ 2) := by
  intro V' H' T' L_c_H L_c_T extend F' condF'_H condF'_T
  have hZ := lemma_3_23_case2_span_Z H T_span hT_span_le hne hadj_H hnT hadj_iff L hfeas_H ha_pos hL_u0
  have hfeas_T := hZ.1
  have hZ_le := hZ.2.1
  have hZ_ub := hZ.2.2.1
  have hN_bounds := hZ.2.2.2.1
  have hS_bad := lemma_3_23_case2_beta_card H T_span hT_span hT_span_le hne hadj_H hnT hadj_iff L hfeas_H
  have hT_ind : T' = H' := by
    ext x y; change T_span.Adj x.1 y.1 ↔ H.Adj x.1 y.1
    rw [hadj_iff]; constructor
    · exact Or.inl
    · rintro (h | h01)
      · exact h
      · rw [Sym2.eq_iff] at h01
        rcases h01 with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact False.elim (x.2 hx)
        · exact False.elim (y.2 hy)
  let L' : V' → Finset (Fin q) := fun v => L v.1
  let N_T : (V' → Fin q) → ℕ := fun τ' =>
    ((L u₀).filter (fun c => ∀ w : V', T_span.Adj u₀ w.1 → τ' w ≠ c)).card
  have htv_H := nuExp_total_variance H L hfeas_H u₀ F'
  have htv_T := nuExp_total_variance T_span L hfeas_T u₀ F'
  let p₀_H := piSub H L univ u₀
  let p₀_T := piSub T_span L univ u₀
  let m_H := nuExp H L F'
  let m_T := nuExp T_span L F'
  have hLHS_sum : nuExp H L (fun τ => (condF'_H (τ u₀) - m_H) ^ 2) =
      ∑ c : Fin q, p₀_H c * (condF'_H c - m_H) ^ 2 := by
    let eSig : {τ : V → Fin q // IsProperOn H L univ τ} ≃
        Σ c : Fin q, {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} :=
      { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
        invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
    dsimp only [nuExp, p₀_H, piSub]
    rw [Fintype.sum_equiv eSig (fun τ => (condF'_H (τ.1 u₀) - m_H) ^ 2)
      (fun x => (condF'_H (x.2.1 u₀) - m_H) ^ 2) (fun _ => rfl),
      Fintype.sum_sigma, sum_div]
    refine sum_congr rfl fun c _ => ?_
    have ht : ∀ τ : {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c},
        (condF'_H (τ.1 u₀) - m_H) ^ 2 = (condF'_H c - m_H) ^ 2 := fun τ => by rw [τ.2.2]
    simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
    ring
  have hRHS_sum : nuExp T_span L (fun τ => (condF'_T (τ u₀) - m_T) ^ 2) =
      ∑ c : Fin q, p₀_T c * (condF'_T c - m_T) ^ 2 := by
    let eSig : {τ : V → Fin q // IsProperOn T_span L univ τ} ≃
        Σ c : Fin q, {τ : V → Fin q // IsProperOn T_span L univ τ ∧ τ u₀ = c} :=
      { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
        invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
    dsimp only [nuExp, p₀_T, piSub]
    rw [Fintype.sum_equiv eSig (fun τ => (condF'_T (τ.1 u₀) - m_T) ^ 2)
      (fun x => (condF'_T (x.2.1 u₀) - m_T) ^ 2) (fun _ => rfl),
      Fintype.sum_sigma, sum_div]
    refine sum_congr rfl fun c _ => ?_
    have ht : ∀ τ : {τ : V → Fin q // IsProperOn T_span L univ τ ∧ τ u₀ = c},
        (condF'_T (τ.1 u₀) - m_T) ^ 2 = (condF'_T c - m_T) ^ 2 := fun τ => by rw [τ.2.2]
    simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
    ring
  have hmin_mT : ∑ c : Fin q, p₀_H c * (condF'_H c - m_H) ^ 2 ≤
      ∑ c : Fin q, p₀_H c * (condF'_H c - m_T) ^ 2 := by
    have hm_eq : ∑ c : Fin q, p₀_H c * condF'_H c = m_H := htv_H.2.1.symm
    have hp1 : ∑ c : Fin q, p₀_H c = 1 := piSub_sum_one H L hfeas_H univ u₀
    have hdiff_id : ∑ c : Fin q, p₀_H c * (condF'_H c - m_T) ^ 2 =
        ∑ c : Fin q, p₀_H c * (condF'_H c - m_H) ^ 2 + (m_H - m_T) ^ 2 := by
      have ht : ∀ c : Fin q, p₀_H c * (condF'_H c - m_T) ^ 2 =
          p₀_H c * (condF'_H c - m_H) ^ 2 + 2 * (m_H - m_T) * (p₀_H c * condF'_H c - m_H * p₀_H c) +
            (m_H - m_T) ^ 2 * p₀_H c := fun c => by ring
      simp_rw [ht, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, hm_eq, hp1]
      ring
    linarith [sq_nonneg (m_H - m_T)]
  let F'_V' : (V' → Fin q) → ℝ := fun τ' => ∑ ρ ∈ P'.attach, g_cent ρ.1 (τ' ⟨ρ.1, hP'_sub ρ.1 ρ.2⟩)
  have hF'_ext : ∀ c τ', F' (extend c τ') = F'_V' τ' := fun c τ' => by
    dsimp only [F', F'_V', extend]
    rw [← Finset.sum_attach P' (fun ρ => g_cent ρ (if hv : ρ = u₀ then c else τ' ⟨ρ, hv⟩))]
    refine sum_congr rfl fun ρ _ => ?_
    rw [dif_neg (hP'_sub ρ.1 ρ.2)]
  let F'_tilde : (V' → Fin q) → ℝ := fun τ' => F'_V' τ' - m_T
  let mkEquiv_T : {τ : V → Fin q // IsProperOn T_span L univ τ} ≃
      Σ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'},
        {c : Fin q // c ∈ L u₀ ∧ ∀ w : V', T_span.Adj u₀ w.1 → τ'.1 w ≠ c} :=
    { toFun := fun ⟨τ, hτ⟩ =>
        ⟨⟨fun w => τ w.1,
          ⟨fun w _ => hτ.1 w.1 (mem_univ _),
           fun w₁ _ w₂ _ hadj => by
             rw [← hT_ind] at hadj
             exact hτ.2.1 w₁.1 (mem_univ _) w₂.1 (mem_univ _) hadj,
           fun w hw => False.elim (hw (mem_univ _))⟩⟩,
         ⟨τ u₀, hτ.1 u₀ (mem_univ _), fun w hadj => (hτ.2.1 u₀ (mem_univ _) w.1 (mem_univ _) hadj).symm⟩⟩
      invFun := fun ⟨⟨τ', hτ'⟩, ⟨c, hcL, hc_adj⟩⟩ =>
        ⟨fun v => if hv : v = u₀ then c else τ' ⟨v, hv⟩,
         ⟨fun v _ => by
            by_cases hv : v = u₀
            · subst hv; simp [hcL]
            · dsimp only; rw [dif_neg hv]; exact hτ'.1 ⟨v, hv⟩ (mem_univ _),
          fun x _ y _ hadj => by
            by_cases hx : x = u₀ <;> by_cases hy : y = u₀
            · subst hx; subst hy; exact False.elim (T_span.loopless.irrefl _ hadj)
            · subst hx; dsimp only; rw [dif_pos rfl, dif_neg hy]; exact (hc_adj ⟨y, hy⟩ hadj).symm
            · subst hy; dsimp only; rw [dif_neg hx, dif_pos rfl]; exact hc_adj ⟨x, hx⟩ hadj.symm
            · dsimp only; rw [dif_neg hx, dif_neg hy]
              have hadj_H' : H'.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hT_span_le hadj
              exact hτ'.2.1 ⟨x, hx⟩ (mem_univ _) ⟨y, hy⟩ (mem_univ _) hadj_H',
          fun v hv => False.elim (hv (mem_univ _))⟩⟩
      left_inv := fun ⟨τ, _⟩ => by ext v; by_cases hv : v = u₀ <;> simp [hv]
      right_inv := fun ⟨⟨τ', hτ'⟩, ⟨c, hcL, hc_adj⟩⟩ => by
        have h1 : (⟨fun w : V' => if hv : w.1 = u₀ then c else τ' ⟨w.1, hv⟩,
            ⟨fun w _ => by have hw2 : w.1 ≠ u₀ := w.2; dsimp only; rw [dif_neg hw2]; exact hτ'.1 w (mem_univ _),
             fun w₁ _ w₂ _ hadj => by
               have hw1 : w₁.1 ≠ u₀ := w₁.2; have hw2 : w₂.1 ≠ u₀ := w₂.2
               dsimp only; rw [dif_neg hw1, dif_neg hw2]; exact hτ'.2.1 w₁ (mem_univ _) w₂ (mem_univ _) hadj,
             fun w hw => False.elim (hw (mem_univ _))⟩⟩ : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}) = ⟨τ', hτ'⟩ :=
          Subtype.ext (funext fun w => dif_neg w.2)
        refine Sigma.ext h1 ?_
        refine (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr (dif_pos rfl)
        constructor
        · rintro ⟨hx, hw⟩; refine ⟨hx, fun w hadj => ?_⟩
          have h2 := hw w hadj; dsimp only at h2; rwa [dif_neg w.2] at h2
        · rintro ⟨hx, hw⟩; refine ⟨hx, fun w hadj => ?_⟩
          dsimp only; rw [dif_neg w.2]; exact hw w hadj }
  have hcard_cT : ∀ τ' : V' → Fin q,
      Fintype.card {c : Fin q // c ∈ L u₀ ∧ ∀ w : V', T_span.Adj u₀ w.1 → τ' w ≠ c} = N_T τ' := fun τ' => by
    dsimp only [N_T]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨c, hc⟩ => ⟨c, mem_filter.mpr hc⟩
        invFun := fun ⟨c, hc⟩ => ⟨c, mem_filter.mp hc⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hV'_bound : ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, F'_tilde τ'.1 ^ 2 ≤
      ((1 + a⁻¹) / a) * (zTot H L univ : ℝ) * nuExp T_span L (fun τ => (F' τ - m_T) ^ 2) := by
    have hZT_pos : (0 : ℝ) < zTot T_span L univ := by exact_mod_cast zTot_pos_of_univ T_span L hfeas_T univ
    have hsum_F_T : ∑ τ : {τ : V → Fin q // IsProperOn T_span L univ τ}, (F' τ.1 - m_T) ^ 2 =
        ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, (N_T τ'.1 : ℝ) * F'_tilde τ'.1 ^ 2 := by
      have hcongr : ∀ x : {τ : V → Fin q // IsProperOn T_span L univ τ},
          (F' x.1 - m_T) ^ 2 = F'_tilde (mkEquiv_T x).1.1 ^ 2 := fun ⟨τ, hτ⟩ => by
        dsimp only [F'_tilde, F'_V', F', mkEquiv_T]
        congr 2
        rw [← Finset.sum_attach P' (fun ρ => g_cent ρ (τ ρ))]
        refine sum_congr rfl fun ρ _ => rfl
      rw [Fintype.sum_equiv mkEquiv_T (fun τ => (F' τ.1 - m_T) ^ 2)
        (fun x => F'_tilde x.1.1 ^ 2) hcongr, Fintype.sum_sigma]
      refine sum_congr rfl fun τ' _ => ?_
      dsimp only
      rw [sum_const, card_univ, nsmul_eq_mul, hcard_cT τ'.1]
    have hsum_NT : ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, F'_tilde τ'.1 ^ 2 ≤
        a⁻¹ * ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, (N_T τ'.1 : ℝ) * F'_tilde τ'.1 ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun τ' _ => ?_
      have ha_le_NT : a ≤ (N_T τ'.1 : ℝ) := le_trans (hN_bounds τ'.1 τ'.2).1 (hN_bounds τ'.1 τ'.2).2.1
      have h1 : 1 ≤ a⁻¹ * (N_T τ'.1 : ℝ) := by
        calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha_pos.ne').symm
          _ ≤ a⁻¹ * (N_T τ'.1 : ℝ) := mul_le_mul_of_nonneg_left ha_le_NT (inv_nonneg.mpr ha_pos.le)
      calc F'_tilde τ'.1 ^ 2 = 1 * F'_tilde τ'.1 ^ 2 := (one_mul _).symm
        _ ≤ (a⁻¹ * (N_T τ'.1 : ℝ)) * F'_tilde τ'.1 ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = a⁻¹ * ((N_T τ'.1 : ℝ) * F'_tilde τ'.1 ^ 2) := by ring
    have hvar_eq : ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, (N_T τ'.1 : ℝ) * F'_tilde τ'.1 ^ 2 =
        (zTot T_span L univ : ℝ) * nuExp T_span L (fun τ => (F' τ - m_T) ^ 2) := by
      dsimp only [nuExp]
      rw [hsum_F_T, mul_div_cancel₀ _ hZT_pos.ne']
    have hvar_nn : 0 ≤ nuExp T_span L (fun τ => (F' τ - m_T) ^ 2) :=
      nuExp_nonneg _ _ fun _ => sq_nonneg _
    calc ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, F'_tilde τ'.1 ^ 2
        ≤ a⁻¹ * ((zTot T_span L univ : ℝ) * nuExp T_span L (fun τ => (F' τ - m_T) ^ 2)) := by
          rw [← hvar_eq]; exact hsum_NT
      _ ≤ a⁻¹ * (((1 + a⁻¹) * (zTot H L univ : ℝ)) * nuExp T_span L (fun τ => (F' τ - m_T) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ_ub hvar_nn) (inv_nonneg.mpr ha_pos.le)
      _ = ((1 + a⁻¹) / a) * (zTot H L univ : ℝ) * nuExp T_span L (fun τ => (F' τ - m_T) ^ 2) := by
          ring
  let S_bad : Finset (Fin q) := univ.filter (fun c =>
    0 < zCard T_span L univ u₀ c ∧
    zCard T_span L univ u₀ c < 2 * (zCard T_span L univ u₀ c - zCard H L univ u₀ c))
  have hZH_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
  let h_to_H' : ∀ c, {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} →
      {τ' : V' → Fin q // IsProperOn H' L' univ τ'} := fun c ⟨τ', hτ'⟩ =>
    ⟨τ', fun w _ => by
      have hm := hτ'.1 w (mem_univ _)
      dsimp only [L_c_H] at hm; split_ifs at hm
      · exact (mem_erase.mp hm).2
      · exact hm,
     hτ'.2.1, hτ'.2.2⟩
  have h_to_H'_inj : ∀ c, Function.Injective (h_to_H' c) := fun c ⟨_, _⟩ ⟨_, _⟩ h => by
    dsimp only [h_to_H'] at h
    cases h; rfl
  set sum_V' := ∑ τ' : {τ' : V' → Fin q // IsProperOn H' L' univ τ'}, F'_tilde τ'.1 ^ 2
  set var_T := nuExp T_span L (fun τ => (F' τ - m_T) ^ 2)
  have hV'_bound' : sum_V' ≤ ((1 + a⁻¹) / a) * (zTot H L univ : ℝ) * var_T := hV'_bound
  have h_bad_bound : ∑ c ∈ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2 ≤
      (2 * (1 + a⁻¹) / a) * var_T := by
    have h_each : ∀ c ∈ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2 ≤
        sum_V' / (zTot H L univ : ℝ) := by
      intro c _
      by_cases hzc : 0 < zCard H L univ u₀ c
      · have hzc_eq : zTot H' (L_c_H c) univ = zCard H L univ u₀ c := (htv_H.1 c hzc).2.2
        have hz_c_pos : (0 : ℝ) < zCard H L univ u₀ c := by exact_mod_cast hzc
        have hcond_eq : condF'_H c - m_T = nuExp H' (L_c_H c) F'_tilde := by
          dsimp only [condF'_H]
          rw [if_pos hzc]
          have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} : ℝ) =
              (zTot H' (L_c_H c) univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
          dsimp only [nuExp, F'_tilde]
          have hsum_rw : (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F' (extend c τ'.1)) =
              ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_V' τ'.1 :=
            sum_congr rfl fun τ' _ => hF'_ext c τ'.1
          rw [hsum_rw, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, hzc_eq]
          rw [sub_div, mul_div_cancel_left₀ _ hz_c_pos.ne']
        rw [hcond_eq]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}))
          (f := fun τ' => F'_tilde τ'.1)
        have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} : ℝ) =
            (zCard H L univ u₀ c : ℝ) := by rw [← hzc_eq, zTot, Nat.card_eq_fintype_card]
        rw [card_univ, hcard] at hcs
        have hnu_sq : nuExp H' (L_c_H c) F'_tilde ^ 2 ≤
            (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1 ^ 2) /
              (zCard H L univ u₀ c : ℝ) := by
          dsimp only [nuExp]
          rw [hzc_eq, div_pow, div_le_div_iff₀ (pow_pos hz_c_pos 2) hz_c_pos]
          calc (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1) ^ 2 *
                (zCard H L univ u₀ c : ℝ)
              ≤ ((zCard H L univ u₀ c : ℝ) *
                  ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1 ^ 2) *
                  (zCard H L univ u₀ c : ℝ) := mul_le_mul_of_nonneg_right hcs hz_c_pos.le
            _ = (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1 ^ 2) *
                  (zCard H L univ u₀ c : ℝ) ^ 2 := by ring
        have hsum_sub : ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1 ^ 2 ≤
            sum_V' :=
          fintype_sum_le_of_inj (h_to_H' c) (h_to_H'_inj c) (fun τ' => F'_tilde τ'.1 ^ 2)
            fun _ => sq_nonneg _
        dsimp only [p₀_H, piSub]
        calc ((zCard H L univ u₀ c : ℝ) / (zTot H L univ : ℝ)) * nuExp H' (L_c_H c) F'_tilde ^ 2
            ≤ ((zCard H L univ u₀ c : ℝ) / (zTot H L univ : ℝ)) *
                ((∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1 ^ 2) /
                  (zCard H L univ u₀ c : ℝ)) :=
              mul_le_mul_of_nonneg_left hnu_sq (div_nonneg hz_c_pos.le hZH_pos.le)
          _ = (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1 ^ 2) /
                (zTot H L univ : ℝ) := by rw [div_mul_div_cancel₀' hz_c_pos.ne']
          _ ≤ sum_V' / (zTot H L univ : ℝ) := div_le_div_of_nonneg_right hsum_sub hZH_pos.le
      · have h0 : zCard H L univ u₀ c = 0 := Nat.eq_zero_of_not_pos hzc
        have hp0 : p₀_H c = 0 := by dsimp only [p₀_H, piSub]; rw [h0, Nat.cast_zero, zero_div]
        rw [hp0, zero_mul]
        exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hZH_pos.le
    calc ∑ c ∈ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2
        ≤ ∑ _c ∈ S_bad, sum_V' / (zTot H L univ : ℝ) := sum_le_sum h_each
      _ = (S_bad.card : ℝ) * (sum_V' / (zTot H L univ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (((1 + a⁻¹) / a) * (zTot H L univ : ℝ) * var_T / (zTot H L univ : ℝ)) := by
          refine mul_le_mul (by exact_mod_cast hS_bad) (div_le_div_of_nonneg_right hV'_bound' hZH_pos.le)
            (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hZH_pos.le) (by norm_num)
      _ = (2 * (1 + a⁻¹) / a) * var_T := by
          rw [mul_right_comm ((1 + a⁻¹) / a) (zTot H L univ : ℝ) var_T,
            mul_div_cancel_right₀ _ hZH_pos.ne']; ring
  have hv1_ne : v₁ ≠ u₀ := hne.symm
  let v₁' : V' := ⟨v₁, hv1_ne⟩
  let D_c : Fin q → Type _ := fun c =>
    {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ' ∧ τ' v₁' = c}
  have h_good_bound : ∑ c ∈ univ \ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2 ≤
      16 * ∑ c : Fin q, p₀_T c * (condF'_T c - m_T) ^ 2 +
        (2 * (1 + a⁻¹) / a) * var_T := by
    have h_each : ∀ c ∈ univ \ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2 ≤
        16 * (p₀_T c * (condF'_T c - m_T) ^ 2) +
          (2 / (zTot H L univ : ℝ)) * ∑ x : D_c c, F'_tilde x.1 ^ 2 := by
      intro c hc_mem
      by_cases hzc_H : 0 < zCard H L univ u₀ c
      · have hzc_L : c ∈ L u₀ := (htv_H.1 c hzc_H).1
        have hzc_H_eq : zTot H' (L_c_H c) univ = zCard H L univ u₀ c := (htv_H.1 c hzc_H).2.2
        have hzc_T : 0 < zCard T_span L univ u₀ c := by
          rcases (htv_H.1 c hzc_H).2.1 with ⟨τ', hτ'⟩
          let τ : V → Fin q := fun v => if hv : v = u₀ then c else τ' ⟨v, hv⟩
          have hτ_T : IsProperOn T_span L univ τ ∧ τ u₀ = c := by
            refine ⟨⟨fun x _ => ?_, fun x _ y _ hadj => ?_, fun x hx => False.elim (hx (mem_univ _))⟩, by simp [τ]⟩
            · by_cases hx : x = u₀
              · subst hx; simp [τ, hzc_L]
              · simp only [τ, dif_neg hx]
                have hm := hτ'.1 ⟨x, hx⟩ (mem_univ _)
                dsimp only [L_c_H] at hm; split_ifs at hm
                · exact (mem_erase.mp hm).2
                · exact hm
            · by_cases hx : x = u₀ <;> by_cases hy : y = u₀
              · subst hx; subst hy; exact False.elim (T_span.loopless.irrefl _ hadj)
              · subst hx; simp only [τ, dif_pos rfl, dif_neg hy]
                have hm := hτ'.1 ⟨y, hy⟩ (mem_univ _)
                dsimp only [L_c_H] at hm; rw [if_pos (hT_span_le hadj)] at hm
                exact (mem_erase.mp hm).1.symm
              · subst hy; simp only [τ, dif_neg hx, dif_pos rfl]
                have hm := hτ'.1 ⟨x, hx⟩ (mem_univ _)
                dsimp only [L_c_H] at hm; rw [if_pos (hT_span_le hadj.symm)] at hm
                exact (mem_erase.mp hm).1
              · simp only [τ, dif_neg hx, dif_neg hy]
                exact hτ'.2.1 ⟨x, hx⟩ (mem_univ _) ⟨y, hy⟩ (mem_univ _) (hT_span_le hadj)
          rw [zCard, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
          exact ⟨⟨τ, hτ_T⟩⟩
        have hzc_T_eq : zTot H' (L_c_T c) univ = zCard T_span L univ u₀ c := by
          have h1 := (htv_T.1 c hzc_T).2.2
          have hT_ind' : T_span.induce {v : V | v ≠ u₀} = H' := hT_ind
          rw [hT_ind'] at h1
          exact h1
        have h_not_bad : zCard T_span L univ u₀ c ≤ 2 * zCard H L univ u₀ c := by
          rw [mem_sdiff] at hc_mem
          have hnb : ¬ (0 < zCard T_span L univ u₀ c ∧
              zCard T_span L univ u₀ c < 2 * (zCard T_span L univ u₀ c - zCard H L univ u₀ c)) := fun h =>
            hc_mem.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hle1 : zCard H L univ u₀ c ≤ zCard T_span L univ u₀ c := by
            rw [← hzc_H_eq, ← hzc_T_eq, zTot, zTot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            refine Fintype.card_le_of_injective (fun ⟨τ', hτ'⟩ => ⟨τ',
              ⟨fun w _ => by
                have hm := hτ'.1 w (mem_univ _)
                dsimp only [L_c_H, L_c_T] at hm ⊢
                by_cases h1 : H.Adj u₀ w.1 <;> by_cases h2 : T_span.Adj u₀ w.1
                · rw [if_pos h1] at hm; rwa [if_pos h2]
                · rw [if_pos h1] at hm; rw [if_neg h2]; exact (mem_erase.mp hm).2
                · exact False.elim (h1 (hT_span_le h2))
                · rw [if_neg h1] at hm; rwa [if_neg h2],
               hτ'.2.1, hτ'.2.2⟩⟩) (fun x y h => by cases x; cases y; cases h; rfl)
          omega
        let eSplit : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'} ≃
            {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} ⊕ D_c c :=
          { toFun := fun ⟨τ', hτ'⟩ =>
              if hne1 : τ' v₁' ≠ c then
                Sum.inl ⟨τ',
                  ⟨fun w _ => by
                    have hm := hτ'.1 w (mem_univ _)
                    dsimp only [L_c_H, L_c_T] at hm ⊢
                    by_cases hadjT : T_span.Adj u₀ w.1
                    · rw [if_pos hadjT] at hm; rwa [if_pos (hT_span_le hadjT)]
                    · by_cases hadjH : H.Adj u₀ w.1
                      · have hwv1 : w = v₁' := by
                          rw [hadj_iff] at hadjH
                          rcases hadjH with h | h01
                          · exact False.elim (hadjT h)
                          · rw [Sym2.eq_iff] at h01
                            rcases h01 with ⟨_, h⟩ | ⟨_, h⟩
                            · exact Subtype.ext h
                            · exact False.elim (w.2 h)
                        rw [if_neg hadjT] at hm; rw [if_pos hadjH]
                        exact mem_erase.mpr ⟨fun h => hne1 (by rw [← hwv1, h]), hm⟩
                      · rw [if_neg hadjT] at hm; rwa [if_neg hadjH],
                   hτ'.2.1, hτ'.2.2⟩⟩
              else Sum.inr ⟨τ', hτ', not_ne_iff.mp hne1⟩
            invFun := fun s => match s with
              | Sum.inl ⟨τ', hτ'⟩ => ⟨τ',
                  ⟨fun w _ => by
                    have hm := hτ'.1 w (mem_univ _)
                    dsimp only [L_c_H, L_c_T] at hm ⊢
                    by_cases h1 : H.Adj u₀ w.1 <;> by_cases h2 : T_span.Adj u₀ w.1
                    · rw [if_pos h1] at hm; rwa [if_pos h2]
                    · rw [if_pos h1] at hm; rw [if_neg h2]; exact (mem_erase.mp hm).2
                    · exact False.elim (h1 (hT_span_le h2))
                    · rw [if_neg h1] at hm; rwa [if_neg h2],
                   hτ'.2.1, hτ'.2.2⟩⟩
              | Sum.inr ⟨τ', hτ', _⟩ => ⟨τ', hτ'⟩
            left_inv := fun ⟨τ', _⟩ => by
              dsimp only; by_cases h : τ' v₁' ≠ c <;> simp [h]
            right_inv := fun s => by
              rcases s with ⟨τ', hτ'⟩ | ⟨τ', hτ', h2⟩
              · have hx : τ' v₁' ≠ c := by
                  have hm := hτ'.1 v₁' (mem_univ _)
                  dsimp only [L_c_H] at hm; rw [if_pos hadj_H] at hm
                  exact (mem_erase.mp hm).1
                dsimp only; rw [dif_pos hx]
              · have hx : ¬ τ' v₁' ≠ c := not_not.mpr h2
                dsimp only; rw [dif_neg hx] }
        have hcard_D : zCard T_span L univ u₀ c = zCard H L univ u₀ c + Fintype.card (D_c c) := by
          rw [← hzc_T_eq, ← hzc_H_eq, zTot, zTot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_congr eSplit, Fintype.card_sum]
        have hD_le_H : (Fintype.card (D_c c) : ℝ) ≤ (zCard H L univ u₀ c : ℝ) := by
          exact_mod_cast (by omega : Fintype.card (D_c c) ≤ zCard H L univ u₀ c)
        have hsum_split : (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'}, F'_tilde τ'.1) =
            (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1) +
              ∑ x : D_c c, F'_tilde x.1 := by
          have hcongr : ∀ x : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'},
              F'_tilde x.1 = match eSplit x with | Sum.inl y => F'_tilde y.1 | Sum.inr y => F'_tilde y.1 := by
            rintro ⟨τ', hτ'⟩
            by_cases h : τ' v₁' ≠ c
            · have he : eSplit ⟨τ', hτ'⟩ = Sum.inl ⟨τ',
                  ⟨fun w _ => by
                    have hm := hτ'.1 w (mem_univ _)
                    dsimp only [L_c_H, L_c_T] at hm ⊢
                    by_cases hadjT : T_span.Adj u₀ w.1
                    · rw [if_pos hadjT] at hm; rwa [if_pos (hT_span_le hadjT)]
                    · by_cases hadjH : H.Adj u₀ w.1
                      · have hwv1 : w = v₁' := by
                          rw [hadj_iff] at hadjH
                          rcases hadjH with h' | h01
                          · exact False.elim (hadjT h')
                          · rw [Sym2.eq_iff] at h01
                            rcases h01 with ⟨_, h'⟩ | ⟨_, h'⟩
                            · exact Subtype.ext h'
                            · exact False.elim (w.2 h')
                        rw [if_neg hadjT] at hm; rw [if_pos hadjH]
                        exact mem_erase.mpr ⟨fun h' => h (by rw [← hwv1, h']), hm⟩
                      · rw [if_neg hadjT] at hm; rwa [if_neg hadjH],
                   hτ'.2.1, hτ'.2.2⟩⟩ := dif_pos h
              rw [he]
            · have he : eSplit ⟨τ', hτ'⟩ = Sum.inr ⟨τ', hτ', not_ne_iff.mp h⟩ := dif_neg h
              rw [he]
          rw [Fintype.sum_equiv eSplit (fun τ' => F'_tilde τ'.1)
            (fun s => match s with | Sum.inl x => F'_tilde x.1 | Sum.inr x => F'_tilde x.1) hcongr,
            Fintype.sum_sum_type]
        have hzH_pos_r : (0 : ℝ) < zCard H L univ u₀ c := by exact_mod_cast hzc_H
        have hzT_pos_r : (0 : ℝ) < zCard T_span L univ u₀ c := by exact_mod_cast hzc_T
        have hcondH_eq : condF'_H c - m_T =
            (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1) /
              (zCard H L univ u₀ c : ℝ) := by
          dsimp only [condF'_H]
          rw [if_pos hzc_H]
          have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} : ℝ) =
              (zCard H L univ u₀ c : ℝ) := by rw [← hzc_H_eq, zTot, Nat.card_eq_fintype_card]
          dsimp only [nuExp, F'_tilde]
          have hsum_rw : (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F' (extend c τ'.1)) =
              ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_V' τ'.1 :=
            sum_congr rfl fun τ' _ => hF'_ext c τ'.1
          rw [hsum_rw, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, hzc_H_eq]
          rw [sub_div, mul_div_cancel_left₀ _ hzH_pos_r.ne']
        have hcondT_eq : condF'_T c - m_T =
            (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'}, F'_tilde τ'.1) /
              (zCard T_span L univ u₀ c : ℝ) := by
          dsimp only [condF'_T]
          rw [if_pos hzc_T, hT_ind]
          have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'} : ℝ) =
              (zCard T_span L univ u₀ c : ℝ) := by rw [← hzc_T_eq, zTot, Nat.card_eq_fintype_card]
          dsimp only [nuExp, F'_tilde]
          have hsum_rw : (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'}, F' (extend c τ'.1)) =
              ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'}, F'_V' τ'.1 :=
            sum_congr rfl fun τ' _ => hF'_ext c τ'.1
          rw [hsum_rw, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, hzc_T_eq]
          rw [sub_div, mul_div_cancel_left₀ _ hzT_pos_r.ne']
        set sH := ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'}, F'_tilde τ'.1
        set sT := ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_T c) univ τ'}, F'_tilde τ'.1
        set sD := ∑ x : D_c c, F'_tilde x.1
        set cH := (zCard H L univ u₀ c : ℝ)
        set cT := (zCard T_span L univ u₀ c : ℝ)
        have h_diff_expr : condF'_H c - m_T = (cT / cH) * (condF'_T c - m_T) - sD / cH := by
          rw [hcondH_eq, hcondT_eq, (by linarith [hsum_split] : sH = sT - sD)]
          field_simp [hzT_pos_r.ne', hzH_pos_r.ne']
        have hsq_split : (condF'_H c - m_T) ^ 2 ≤
            2 * ((cT / cH) * (condF'_T c - m_T)) ^ 2 + 2 * (sD / cH) ^ 2 := by
          rw [h_diff_expr]
          exact sq_sub_le_two_sq _ _
        have hratio_le : cT / cH ≤ 2 := by
          rw [div_le_iff₀ hzH_pos_r]
          dsimp only [cT, cH]
          exact_mod_cast h_not_bad
        have hratio_sq : (cT / cH) ^ 2 ≤ 4 := by
          have hr_nn : 0 ≤ cT / cH := div_nonneg hzT_pos_r.le hzH_pos_r.le
          calc (cT / cH) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hr_nn hratio_le 2
            _ = 4 := by norm_num
        have hcs_D : (sD / cH) ^ 2 ≤ (∑ x : D_c c, F'_tilde x.1 ^ 2) / cH := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (D_c c))) (f := fun x => F'_tilde x.1)
          rw [card_univ] at h1
          have hsum_nn : 0 ≤ ∑ x : D_c c, F'_tilde x.1 ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          have h2 : ((Fintype.card (D_c c) : ℝ) * ∑ x : D_c c, F'_tilde x.1 ^ 2) ≤
              cH * ∑ x : D_c c, F'_tilde x.1 ^ 2 :=
            mul_le_mul_of_nonneg_right hD_le_H hsum_nn
          have h3 : sD ^ 2 ≤ cH * ∑ x : D_c c, F'_tilde x.1 ^ 2 := le_trans h1 h2
          rw [div_pow, div_le_div_iff₀ (pow_pos hzH_pos_r 2) hzH_pos_r]
          calc sD ^ 2 * cH ≤ (cH * ∑ x : D_c c, F'_tilde x.1 ^ 2) * cH :=
                mul_le_mul_of_nonneg_right h3 hzH_pos_r.le
            _ = (∑ x : D_c c, F'_tilde x.1 ^ 2) * cH ^ 2 := by ring
        have h_term1_bd : p₀_H c * (2 * ((cT / cH) * (condF'_T c - m_T)) ^ 2) ≤
            16 * (p₀_T c * (condF'_T c - m_T) ^ 2) := by
          have hzt_pos : (0 : ℝ) < zTot T_span L univ := by exact_mod_cast zTot_pos_of_univ T_span L hfeas_T univ
          have hz_le_r : cH ≤ cT := by
            dsimp only [cH, cT]
            exact_mod_cast (by omega : zCard H L univ u₀ c ≤ zCard T_span L univ u₀ c)
          have hZT_2ZH : (zTot T_span L univ : ℝ) ≤ 2 * (zTot H L univ : ℝ) := by
            have ha1 : 1 + a⁻¹ ≤ 2 := by have := inv_le_one_of_one_le₀ (by linarith : 1 ≤ a); linarith
            calc (zTot T_span L univ : ℝ) ≤ (1 + a⁻¹) * (zTot H L univ : ℝ) := hZ_ub
              _ ≤ 2 * (zTot H L univ : ℝ) := mul_le_mul_of_nonneg_right ha1 hZH_pos.le
          have h8 : p₀_H c * 8 ≤ 16 * p₀_T c := by
            dsimp only [p₀_H, p₀_T, piSub]
            rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hZH_pos hzt_pos]
            have hmul : cH * (zTot T_span L univ : ℝ) ≤ cT * (2 * (zTot H L univ : ℝ)) :=
              mul_le_mul hz_le_r hZT_2ZH (by positivity) hzT_pos_r.le
            calc cH * 8 * (zTot T_span L univ : ℝ) = 8 * (cH * (zTot T_span L univ : ℝ)) := by ring
              _ ≤ 8 * (cT * (2 * (zTot H L univ : ℝ))) := mul_le_mul_of_nonneg_left hmul (by norm_num)
              _ = 16 * cT * (zTot H L univ : ℝ) := by ring
          have h8' : p₀_H c * (2 * (cT / cH) ^ 2) ≤ p₀_H c * 8 :=
            mul_le_mul_of_nonneg_left
              (by calc 2 * (cT / cH) ^ 2 ≤ 2 * 4 := mul_le_mul_of_nonneg_left hratio_sq (by norm_num)
                    _ = 8 := by norm_num)
              (piSub_nonneg H L univ u₀ c)
          calc p₀_H c * (2 * ((cT / cH) * (condF'_T c - m_T)) ^ 2)
              = (p₀_H c * (2 * (cT / cH) ^ 2)) * (condF'_T c - m_T) ^ 2 := by ring
            _ ≤ (p₀_H c * 8) * (condF'_T c - m_T) ^ 2 :=
                mul_le_mul_of_nonneg_right h8' (sq_nonneg _)
            _ ≤ (16 * p₀_T c) * (condF'_T c - m_T) ^ 2 :=
                mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
            _ = 16 * (p₀_T c * (condF'_T c - m_T) ^ 2) := by ring
        have h_term2_bd : p₀_H c * (2 * (sD / cH) ^ 2) ≤
            (2 / (zTot H L univ : ℝ)) * ∑ x : D_c c, F'_tilde x.1 ^ 2 := by
          dsimp only [p₀_H, piSub]
          set sum_D := ∑ x : D_c c, F'_tilde x.1 ^ 2
          set Z_H := (zTot H L univ : ℝ)
          calc (cH / Z_H) * (2 * (sD / cH) ^ 2)
              ≤ (cH / Z_H) * (2 * (sum_D / cH)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs_D (by norm_num))
                  (div_nonneg hzH_pos_r.le hZH_pos.le)
            _ = (2 / Z_H) * sum_D := by field_simp [hzH_pos_r.ne']
        have h_comb := mul_le_mul_of_nonneg_left hsq_split (piSub_nonneg H L univ u₀ c)
        rw [mul_add] at h_comb
        exact le_trans h_comb (add_le_add h_term1_bd h_term2_bd)
      · have h0 : zCard H L univ u₀ c = 0 := Nat.eq_zero_of_not_pos hzc_H
        have hp0 : p₀_H c = 0 := by dsimp only [p₀_H, piSub]; rw [h0, Nat.cast_zero, zero_div]
        rw [hp0, zero_mul]
        exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (piSub_nonneg T_span L univ u₀ c) (sq_nonneg _)))
          (mul_nonneg (div_nonneg (by norm_num) hZH_pos.le) (sum_nonneg fun _ _ => sq_nonneg _))
    let inj : (Σ c : Fin q, D_c c) → {τ' : V' → Fin q // IsProperOn H' L' univ τ'} :=
      fun ⟨c, τ', hτ', _⟩ => ⟨τ',
        ⟨fun w _ => by
          have hm := hτ'.1 w (mem_univ _)
          dsimp only [L_c_T] at hm; split_ifs at hm
          · exact (mem_erase.mp hm).2
          · exact hm,
         hτ'.2.1, hτ'.2.2⟩⟩
    have hinj : Function.Injective inj := by
      rintro ⟨c₁, τ₁, h₁, hc₁⟩ ⟨c₂, τ₂, h₂, hc₂⟩ heq
      have hτ : τ₁ = τ₂ := congrArg Subtype.val heq
      have hc_eq : c₁ = c₂ := by rw [← hc₁, ← hc₂, hτ]
      subst hc_eq
      congr 1; exact Subtype.ext hτ
    have hsum_D_le : ∑ c ∈ univ \ S_bad, ∑ x : D_c c, F'_tilde x.1 ^ 2 ≤ sum_V' := by
      have hsig_eq : (∑ c : Fin q, ∑ x : D_c c, F'_tilde x.1 ^ 2) =
          ∑ x : (Σ c : Fin q, D_c c), F'_tilde (inj x).1 ^ 2 := by
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun c _ => sum_congr rfl fun ⟨τ', hτ', hc⟩ _ => rfl
      calc ∑ c ∈ univ \ S_bad, ∑ x : D_c c, F'_tilde x.1 ^ 2
          ≤ ∑ c : Fin q, ∑ x : D_c c, F'_tilde x.1 ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
        _ = ∑ x : (Σ c : Fin q, D_c c), F'_tilde (inj x).1 ^ 2 := hsig_eq
        _ ≤ sum_V' := fintype_sum_le_of_inj inj hinj (fun τ' => F'_tilde τ'.1 ^ 2) fun _ => sq_nonneg _
    calc ∑ c ∈ univ \ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2
        ≤ ∑ c ∈ univ \ S_bad, (16 * (p₀_T c * (condF'_T c - m_T) ^ 2) +
            (2 / (zTot H L univ : ℝ)) * ∑ x : D_c c, F'_tilde x.1 ^ 2) := sum_le_sum h_each
      _ = 16 * ∑ c ∈ univ \ S_bad, p₀_T c * (condF'_T c - m_T) ^ 2 +
            (2 / (zTot H L univ : ℝ)) * ∑ c ∈ univ \ S_bad, ∑ x : D_c c, F'_tilde x.1 ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 16 * ∑ c : Fin q, p₀_T c * (condF'_T c - m_T) ^ 2 +
            (2 / (zTot H L univ : ℝ)) * (((1 + a⁻¹) / a) * (zTot H L univ : ℝ) * var_T) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (piSub_nonneg T_span L univ u₀ _) (sq_nonneg _))
              (by norm_num)
          · exact mul_le_mul_of_nonneg_left (le_trans hsum_D_le hV'_bound') (div_nonneg (by norm_num) hZH_pos.le)
      _ = 16 * ∑ c : Fin q, p₀_T c * (condF'_T c - m_T) ^ 2 + (2 * (1 + a⁻¹) / a) * var_T := by
          congr 1
          set Z_H := (zTot H L univ : ℝ)
          field_simp [hZH_pos.ne']
  have hpart_bad : ∑ c : Fin q, p₀_H c * (condF'_H c - m_T) ^ 2 =
      ∑ c ∈ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2 +
        ∑ c ∈ univ \ S_bad, p₀_H c * (condF'_H c - m_T) ^ 2 := by
    rw [add_comm, Finset.sum_sdiff (subset_univ S_bad)]
  have hsum_comb : (2 * (1 + a⁻¹) / a) * var_T + (2 * (1 + a⁻¹) / a) * var_T =
      (4 * (1 + a⁻¹) / a) * var_T := by ring
  rw [hLHS_sum, hRHS_sum]
  linarith [hmin_mT, hpart_bad, h_bad_bound, h_good_bound, hsum_comb]

private lemma lemma_tree_root_cond_cov {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    {d η γ ε a : ℝ} (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    {C_w A D : ℝ} {S : Finset (Fin n)} (hα : 1 < alphaW C_w d) (hα_le : alphaW C_w d ≤ d ^ (γ / 4))
    (hA_real : 4 / γ + 10 ≤ A + 1)
    {B : Finset (Fin n)} (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree)
    (hT_sub : ∀ u v, T.Adj u v → G.Adj u.1 v.1)
    (hS : IsValidPartition G d η A C_w D S) (hB : B ∈ blocks G S)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hfeas : ∃ τ, IsProperOn T L univ τ)
    (ha_pos : 0 < a) (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - ((T.neighborFinset v).card : ℝ))
    (hΘ_le2 : (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ 1 / 2)
    (u₀ : ↥(B : Set (Fin n))) (P' : Finset ↥(B : Set (Fin n)))
    (hP'_sub : ∀ ρ ∈ P', ρ.1 ∈ ports G B) (hu0_notin : u₀ ∉ P')
    (g : ↥(B : Set (Fin n)) → Fin q → ℝ) :
    let V' := ↥{v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let T' := T.induce {v : ↥(B : Set (Fin n)) | v ≠ u₀}
    let L_c : Fin q → V' → Finset (Fin q) := fun c v => if T.Adj u₀ v.1 then (L v.1).erase c else L v.1
    let extend : Fin q → (V' → Fin q) → ↥(B : Set (Fin n)) → Fin q := fun c τ' v =>
      if hv : v = u₀ then c else τ' ⟨v, hv⟩
    let g_cent : ↥(B : Set (Fin n)) → Fin q → ℝ := fun v col => g v col - nuExp T L (fun τ => g v (τ v))
    let condG : ↥(B : Set (Fin n)) → Fin q → ℝ := fun ρ c =>
      if 0 < zCard T L univ u₀ c then nuExp T' (L_c c) (fun τ' => g_cent ρ (extend c τ' ρ)) else 0
    let Θ : ℝ := Real.sqrt (92 * d ^ (-γ))
    nuExp T L (fun τ => (∑ ρ ∈ P', condG ρ (τ u₀)) ^ 2) ≤
      (Θ ^ 2 / (1 - Θ ^ 2)) * ∑ ρ ∈ P', nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
  intro V' T' L_c extend g_cent condG Θ
  have hd_pos : 0 < d := by linarith
  let M : ↥(B : Set (Fin n)) → ℝ := fun v => if (G.degree v.1 : ℝ) ≤ deltaBar d η then a⁻¹ else 1
  have hM_nn : ∀ v, 0 ≤ M v := fun v => by
    dsimp only [M]; split_ifs; exact inv_nonneg.mpr ha_pos.le; exact zero_le_one
  have hM_bd : ∀ x y : ↥(B : Set (Fin n)), T.Adj x y →
      (∀ a' ∈ subTree T hT x y, ∀ b' ∈ subTree T hT y x, T.Adj a' b' → a' = x ∧ b' = y) →
      (∀ c, piSub T L (subTree T hT x y) x c ≤ M x) ∧
      (∀ c, piSub T L (subTree T hT y x) y c ≤ M y) := by
    intro x y hadj _
    have h1 : ∀ u v : ↥(B : Set (Fin n)), T.Adj u v →
        ∀ c, piSub T L (subTree T hT u v) u c ≤ M u := fun u v huv c => by
      dsimp only [M]
      split_ifs with hdeg
      · refine piSub_le_inv_a T L hfeas (subTree T hT u v) (mem_subTree_self T hT huv.ne) ha_pos ?_ c
        have hu_deg : a ≤ ((L u).card : ℝ) - ((T.neighborFinset u).card : ℝ) := hL_deg u hdeg
        calc a ≤ ((L u).card : ℝ) - ((T.neighborFinset u).card : ℝ) := hu_deg
          _ ≤ ((L u).card : ℝ) - (((T.neighborFinset u).filter (· ∈ subTree T hT u v)).card : ℝ) := by
              refine sub_le_sub_left ?_ _
              exact_mod_cast (Finset.card_filter_le (T.neighborFinset u) (· ∈ subTree T hT u v))
      · rw [← piSub_sum_one T L hfeas (subTree T hT u v) u]
        exact single_le_sum (fun z _ => piSub_nonneg T L (subTree T hT u v) u z) (mem_univ c)
    exact ⟨h1 x y hadj, h1 y x hadj.symm⟩
  have hrho_bd : ∀ ρ ∈ P',
      Real.sqrt (nuExp T L (fun τ => condG ρ (τ u₀) ^ 2)) ≤
        walkTheta M (treePath T hT u₀ ρ) * Real.sqrt (nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2)) := by
    intro ρ hρ
    have htv := nuExp_total_variance T L hfeas u₀ (fun τ => g_cent ρ (τ ρ))
    have hg0 : nuExp T L (fun τ => g_cent ρ (τ ρ)) = 0 := by
      dsimp only [g_cent, nuExp]
      have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas univ
      have hcard : (Fintype.card {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ} : ℝ) =
          (zTot T L univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
      field_simp [hz_pos.ne']; ring
    have hcond_mean0 : nuExp T L (fun τ => condG ρ (τ u₀)) = 0 := by
      let eSig : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ} ≃
          Σ c : Fin q, {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c} :=
        { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
          invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
      have hce_sum : nuExp T L (fun τ => condG ρ (τ u₀)) =
          ∑ c : Fin q, piSub T L univ u₀ c * condG ρ c := by
        dsimp only [nuExp, piSub]
        rw [Fintype.sum_equiv eSig (fun τ => condG ρ (τ.1 u₀)) (fun x => condG ρ (x.2.1 u₀)) (fun _ => rfl),
          Fintype.sum_sigma, sum_div]
        refine sum_congr rfl fun c _ => ?_
        have ht : ∀ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c},
            condG ρ (τ.1 u₀) = condG ρ c := fun τ => by rw [τ.2.2]
        simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
        ring
      have h1' : nuExp T L (fun τ => g_cent ρ (τ ρ)) = ∑ c, piSub T L univ u₀ c * condG ρ c := htv.2.1
      rw [hg0] at h1'
      rw [hce_sum, ← h1']
    have hq_cut : ∀ (x y' : ↥(B : Set (Fin n))) (hadj' : T.Adj x y'),
        s(x, y') ∈ (treePath T hT u₀ ρ).edges → ρ ∈ subTree T hT y' x →
        ∀ a' ∈ subTree T hT x y', ∀ b' ∈ subTree T hT y' x, T.Adj a' b' → a' = x ∧ b' = y' :=
      fun x y' hadj' _ _ a' ha' b' hb' hab => subTree_adj_only_root T hT hadj' ha' hb' hab
    have hcov := nuExp_bridge_path_cov T T hT le_rfl L hfeas M hM_nn hM_bd
      (treePath T hT u₀ ρ) (treePath_isPath T hT u₀ ρ) hq_cut (condG ρ) (g_cent ρ) hcond_mean0 hg0
    have h_tower : nuExp T L (fun τ => condG ρ (τ u₀) ^ 2) =
        nuExp T L (fun τ => condG ρ (τ u₀) * g_cent ρ (τ ρ)) := by
      let eSig : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ} ≃
          Σ c : Fin q, {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c} :=
        { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
          invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
      dsimp only [nuExp]
      congr 1
      rw [Fintype.sum_equiv eSig (fun τ => condG ρ (τ.1 u₀) ^ 2) (fun x => condG ρ (x.2.1 u₀) ^ 2) (fun _ => rfl),
        Fintype.sum_equiv eSig (fun τ => condG ρ (τ.1 u₀) * g_cent ρ (τ.1 ρ))
          (fun x => condG ρ (x.2.1 u₀) * g_cent ρ (x.2.1 ρ)) (fun _ => rfl),
        Fintype.sum_sigma, Fintype.sum_sigma]
      refine sum_congr rfl fun c _ => ?_
      by_cases hzc : 0 < zCard T L univ u₀ c
      · have htv_g := nuExp_total_variance T L hfeas u₀ (fun τ => if τ u₀ = c then g_cent ρ (τ ρ) else 0)
        have h_sum_g : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c},
              g_cent ρ (τ.1 ρ)) =
            (zCard T L univ u₀ c : ℝ) * condG ρ c := by
          have hL_eq : nuExp T L (fun τ => if τ u₀ = c then g_cent ρ (τ ρ) else 0) =
              (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c},
                g_cent ρ (τ.1 ρ)) / (zTot T L univ : ℝ) := by
            dsimp only [nuExp]
            rw [Fintype.sum_equiv eSig (fun τ => if τ.1 u₀ = c then g_cent ρ (τ.1 ρ) else 0)
              (fun x => if x.2.1 u₀ = c then g_cent ρ (x.2.1 ρ) else 0) (fun _ => rfl), Fintype.sum_sigma]
            congr 1
            rw [← Finset.add_sum_erase univ _ (mem_univ c)]
            have h_er0 : ∑ c' ∈ univ.erase c, ∑ τ : {τ // IsProperOn T L univ τ ∧ τ u₀ = c'},
                (if τ.1 u₀ = c then g_cent ρ (τ.1 ρ) else 0) = 0 :=
              sum_eq_zero fun c' hc' => sum_eq_zero fun τ _ => by
                rw [τ.2.2, if_neg (mem_erase.mp hc').1]
            rw [h_er0, add_zero]
            refine sum_congr rfl fun τ _ => by rw [τ.2.2, if_pos rfl]
          have hR_eq : (∑ c' : Fin q, piSub T L univ u₀ c' *
                (if 0 < zCard T L univ u₀ c' then
                  nuExp T' (L_c c') (fun τ' => if extend c' τ' u₀ = c then g_cent ρ (extend c' τ' ρ) else 0) else 0)) =
              piSub T L univ u₀ c * condG ρ c := by
            rw [← Finset.add_sum_erase univ _ (mem_univ c)]
            have h_er0 : ∑ c' ∈ univ.erase c, piSub T L univ u₀ c' *
                (if 0 < zCard T L univ u₀ c' then
                  nuExp T' (L_c c') (fun τ' => if extend c' τ' u₀ = c then g_cent ρ (extend c' τ' ρ) else 0) else 0) = 0 := by
              refine sum_eq_zero fun c' hc' => ?_
              have hne : c' ≠ c := (mem_erase.mp hc').1
              have h0 : (fun τ' : V' → Fin q => if extend c' τ' u₀ = c then g_cent ρ (extend c' τ' ρ) else 0) =
                  fun _ => 0 := funext fun τ' => by simp [extend, hne]
              rw [h0]
              split_ifs <;> simp [nuExp]
            rw [h_er0, add_zero]
            dsimp only [condG]
            rw [if_pos hzc, if_pos hzc]
            refine congrArg (fun f => piSub T L univ u₀ c * nuExp T' (L_c c) f) (funext fun τ' => ?_)
            simp [extend]
          rw [htv_g.2.1, hR_eq] at hL_eq
          have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas univ
          dsimp only [piSub] at hL_eq
          field_simp [hz_pos.ne'] at hL_eq
          exact hL_eq.symm
        have hLHS : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c},
              condG ρ (τ.1 u₀) ^ 2) = (zCard T L univ u₀ c : ℝ) * condG ρ c ^ 2 := by
          have ht : ∀ τ : {τ // IsProperOn T L univ τ ∧ τ u₀ = c}, condG ρ (τ.1 u₀) ^ 2 = condG ρ c ^ 2 :=
            fun τ => by rw [τ.2.2]
          simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
        have hRHS : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c},
              condG ρ (τ.1 u₀) * g_cent ρ (τ.1 ρ)) =
            condG ρ c * ∑ τ : {τ // IsProperOn T L univ τ ∧ τ u₀ = c}, g_cent ρ (τ.1 ρ) := by
          have ht : ∀ τ : {τ // IsProperOn T L univ τ ∧ τ u₀ = c},
              condG ρ (τ.1 u₀) * g_cent ρ (τ.1 ρ) = condG ρ c * g_cent ρ (τ.1 ρ) :=
            fun τ => by rw [τ.2.2]
          simp_rw [ht, ← mul_sum]
        rw [hLHS, hRHS, h_sum_g]; ring
      · have hzc0 : zCard T L univ u₀ c = 0 := Nat.eq_zero_of_not_pos hzc
        have hcard0 : Fintype.card {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c} = 0 := by
          rw [← Nat.card_eq_fintype_card, ← zCard, hzc0]
        have : IsEmpty {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ ∧ τ u₀ = c} :=
          Fintype.card_eq_zero_iff.mp hcard0
        have h0L : (∑ τ : {τ // IsProperOn T L univ τ ∧ τ u₀ = c}, condG ρ (τ.1 u₀) ^ 2) = 0 := Fintype.sum_empty _
        have h0R : (∑ τ : {τ // IsProperOn T L univ τ ∧ τ u₀ = c}, condG ρ (τ.1 u₀) * g_cent ρ (τ.1 ρ)) = 0 := Fintype.sum_empty _
        rw [h0L, h0R]
    let A_r := Real.sqrt (nuExp T L (fun τ => condG ρ (τ u₀) ^ 2))
    let B_r := walkTheta M (treePath T hT u₀ ρ) * Real.sqrt (nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2))
    have hAB : A_r ^ 2 ≤ B_r * A_r := by
      calc A_r ^ 2 = nuExp T L (fun τ => condG ρ (τ u₀) ^ 2) :=
            Real.sq_sqrt (nuExp_nonneg _ _ fun _ => sq_nonneg _)
        _ = nuExp T L (fun τ => condG ρ (τ u₀) * g_cent ρ (τ ρ)) := h_tower
        _ ≤ walkTheta M (treePath T hT u₀ ρ) * A_r * Real.sqrt (nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2)) :=
            le_trans (le_abs_self _) hcov
        _ = B_r * A_r := by dsimp only [A_r, B_r]; ring
    change A_r ≤ B_r
    by_cases hA0 : A_r = 0
    · rw [hA0]; exact mul_nonneg (walkTheta_nonneg M _) (Real.sqrt_nonneg _)
    · have hA_pos : 0 < A_r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
      nlinarith
  have hsum_theta_le : ∑ ρ ∈ P', walkTheta M (treePath T hT u₀ ρ) ^ 2 ≤ Θ ^ 2 / (1 - Θ ^ 2) := by
    have h_term_le : ∀ ρ ∈ P', walkTheta M (treePath T hT u₀ ρ) ^ 2 ≤
        (walkK G d η γ Subtype.val T (treePath T hT u₀ ρ) * walkTheta M (treePath T hT u₀ ρ)) ^ 2 := by
      intro ρ hρ
      have hK_ge1 := walkK_ge_one_of_breakpoint G hd1 hα hα_le hγ_pos hA_real hS hB Subtype.val
        Subtype.val_injective (fun v => v.2) T hT_sub (hP'_sub ρ hρ)
        (treePath T hT u₀ ρ) (treePath_isPath T hT u₀ ρ)
      have h1 : walkTheta M (treePath T hT u₀ ρ) ≤
          walkK G d η γ Subtype.val T (treePath T hT u₀ ρ) * walkTheta M (treePath T hT u₀ ρ) :=
        le_mul_of_one_le_left (walkTheta_nonneg M _) hK_ge1
      rw [sq, sq]
      exact mul_self_le_mul_self (walkTheta_nonneg M _) h1
    have h_sub_desc : P'.filter (fun ρ => ρ ∈ descTree T hT u₀ u₀ ∧ ρ ≠ u₀) = P' := by
      ext ρ
      simp only [mem_filter, descTree, mem_univ, true_and]
      constructor
      · intro h; exact h.1
      · intro hρ
        exact ⟨hρ, (treePath T hT u₀ ρ).start_mem_support, fun h => hu0_notin (h ▸ hρ)⟩
    have hstep_P : ∀ u : ↥(B : Set (Fin n)),
        ∑ c ∈ (childSet T hT u₀ u).filter (fun c => ∃ ρ ∈ P', ρ ∈ descTree T hT u₀ c),
          (edgeK G d η γ Subtype.val u c * edgeTheta M u c) ^ 2 ≤ Θ ^ 2 := fun u =>
      lemma_tree_edgeK_step G Subtype.val Subtype.val_injective T hT_sub d η γ ε a
        hd1 hη_le hε hγ_pos ha_half ha_ge_8 M (fun _ => rfl) hM_nn u _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
    have h_branch := tree_root_branch_sum_le G d η γ Subtype.val T hT u₀ M (Real.sqrt_nonneg _)
      hΘ_le2 P' hstep_P (descTree T hT u₀ u₀).card u₀ le_rfl
    rw [h_sub_desc] at h_branch
    exact le_trans (sum_le_sum h_term_le) h_branch
  let X_vec : ↥(B : Set (Fin n)) → ℝ := fun ρ => Real.sqrt (nuExp T L (fun τ => condG ρ (τ u₀) ^ 2))
  have hL2_tri : nuExp T L (fun τ => (∑ ρ ∈ P', condG ρ (τ u₀)) ^ 2) ≤ (∑ ρ ∈ P', X_vec ρ) ^ 2 := by
    have hsq : ∀ τ : ↥(B : Set (Fin n)) → Fin q, (∑ ρ ∈ P', condG ρ (τ u₀)) ^ 2 =
        ∑ ρ₁ ∈ P', ∑ ρ₂ ∈ P', condG ρ₁ (τ u₀) * condG ρ₂ (τ u₀) := fun τ => by
      rw [sq, sum_mul]; refine sum_congr rfl fun _ _ => mul_sum ..
    have h_cs_pair : ∀ ρ₁ ρ₂, nuExp T L (fun τ => condG ρ₁ (τ u₀) * condG ρ₂ (τ u₀)) ≤
        X_vec ρ₁ * X_vec ρ₂ := fun ρ₁ ρ₂ => by
      dsimp only [X_vec, nuExp]
      have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas univ
      have hcs := sum_mul_sq_le_sq_mul_sq univ
        (fun τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ} => condG ρ₁ (τ.1 u₀))
        (fun τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ} => condG ρ₂ (τ.1 u₀))
      have hsq1 := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] at hsq1
      have hle1 := le_trans (le_abs_self _) hsq1
      rw [Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
        div_mul_div_comm, Real.mul_self_sqrt hz_pos.le]
      exact div_le_div_of_nonneg_right hle1 hz_pos.le
    have hnu_eq : nuExp T L (fun τ => (∑ ρ ∈ P', condG ρ (τ u₀)) ^ 2) =
        ∑ ρ₁ ∈ P', ∑ ρ₂ ∈ P', nuExp T L (fun τ => condG ρ₁ (τ u₀) * condG ρ₂ (τ u₀)) := by
      dsimp only [nuExp]
      have hsum_τ : (∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ},
            (∑ ρ ∈ P', condG ρ (τ.1 u₀)) ^ 2) =
          ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ},
            ∑ ρ₁ ∈ P', ∑ ρ₂ ∈ P', condG ρ₁ (τ.1 u₀) * condG ρ₂ (τ.1 u₀) :=
        sum_congr rfl fun τ _ => hsq τ.1
      rw [hsum_τ, sum_comm]
      have hswap : (∑ ρ₁ ∈ P', ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ},
            ∑ ρ₂ ∈ P', condG ρ₁ (τ.1 u₀) * condG ρ₂ (τ.1 u₀)) =
          ∑ ρ₁ ∈ P', ∑ ρ₂ ∈ P', ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ},
            condG ρ₁ (τ.1 u₀) * condG ρ₂ (τ.1 u₀) := sum_congr rfl fun _ _ => sum_comm
      rw [hswap, sum_div]
      refine sum_congr rfl fun _ _ => sum_div ..
    calc nuExp T L (fun τ => (∑ ρ ∈ P', condG ρ (τ u₀)) ^ 2)
        = ∑ ρ₁ ∈ P', ∑ ρ₂ ∈ P', nuExp T L (fun τ => condG ρ₁ (τ u₀) * condG ρ₂ (τ u₀)) := hnu_eq
      _ ≤ ∑ ρ₁ ∈ P', ∑ ρ₂ ∈ P', X_vec ρ₁ * X_vec ρ₂ :=
            sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => h_cs_pair ρ₁ ρ₂
      _ = (∑ ρ ∈ P', X_vec ρ) ^ 2 := by rw [sq, sum_mul]; refine sum_congr rfl fun _ _ => (mul_sum ..).symm
  have hCS_X : (∑ ρ ∈ P', X_vec ρ) ^ 2 ≤
      (∑ ρ ∈ P', walkTheta M (treePath T hT u₀ ρ) ^ 2) *
        ∑ ρ ∈ P', nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
    have h1 := pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum hrho_bd) 2
    have h3 := sum_mul_sq_le_sq_mul_sq P'
      (fun ρ => walkTheta M (treePath T hT u₀ ρ))
      (fun ρ => Real.sqrt (nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2)))
    have h_sq : ∀ ρ ∈ P', (Real.sqrt (nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2))) ^ 2 =
        nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2) := fun ρ _ =>
      Real.sq_sqrt (nuExp_nonneg _ _ fun _ => sq_nonneg _)
    rw [sum_congr rfl h_sq] at h3
    exact le_trans h1 h3
  have hsum_g_nn : 0 ≤ ∑ ρ ∈ P', nuExp T L (fun τ => g_cent ρ (τ ρ) ^ 2) :=
    sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _
  exact le_trans hL2_tri (le_trans hCS_X (mul_le_mul_of_nonneg_right hsum_theta_le hsum_g_nn))

private lemma lemma_3_23_case2 {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    {d η A C_w D ε γ δ₁ : ℝ} {S : Finset (Fin n)}
    (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (hα : 1 < alphaW C_w d) (hα_le : alphaW C_w d ≤ d ^ (γ / 4))
    (hA_ge : 4 / γ + 10 ≤ A + 1) (hS : IsValidPartition G d η A C_w D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S) (hUni : IsUnicyclicBlock G B)
    (T : SimpleGraph ↥(B : Set (Fin n))) (hT : T.IsTree)
    (hTH : T ≤ G.induce (B : Set (Fin n)))
    {u₁ u₂ u₀ : ↥(B : Set (Fin n))} (hne_12 : u₁ ≠ u₂)
    (hadj_12 : (G.induce (B : Set (Fin n))).Adj u₁ u₂) (hnT_12 : ¬ T.Adj u₁ u₂)
    (hadj_iff : ∀ x y, (G.induce (B : Set (Fin n))).Adj x y ↔ T.Adj x y ∨ s(x, y) = s(u₁, u₂))
    (hu₀ : u₀ ∈ (treePath T hT u₁ u₂).support)
    (hdeg_u0 : (G.degree u₀.1 : ℝ) ≤ deltaBar d η)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hfeas_H : ∃ τ, IsProperOn (G.induce (B : Set (Fin n))) L univ τ)
    {a : ℝ} (ha_pos : 0 < a) (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (hL_deg : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset v).card : ℝ))
    (hδ_th : 4 * Real.sqrt (92 * d ^ (-γ)) + 4 * (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ δ₁)
    (hΘ_le : (Real.sqrt (92 * d ^ (-γ))) ^ 2 ≤ 1 / 4)
    (P : Finset ↥(B : Set (Fin n))) (hP_sub : ∀ ρ ∈ P, ρ.1 ∈ ports G B)
    (g : ↥(B : Set (Fin n)) → Fin q → ℝ) :
    let H := G.induce (B : Set (Fin n))
    let g_cent : ↥(B : Set (Fin n)) → Fin q → ℝ := fun v col =>
      g v col - nuExp H L (fun τ => g v (τ v))
    let Θ : ℝ := Real.sqrt (92 * d ^ (-γ))
    let δ_cyc : ℝ := (16 * (Θ ^ 2 / (1 - Θ ^ 2)) + 4 * (1 + a⁻¹) / a * (1 + δ₁)) * (1 + a⁻¹)
    let η₂ : ℝ := Real.sqrt δ_cyc
    nuExp H L (fun τ => (∑ ρ ∈ P, g_cent ρ (τ ρ)) ^ 2) ≤
      (1 + δ₁ + η₂ + η₂ ^ 2) * ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
  intro H g_cent Θ δ_cyc η₂
  have hΘ_le2 : Θ ^ 2 ≤ 1 / 2 := le_trans hΘ_le (by norm_num)
  have h1δ_nn : 0 ≤ 1 + δ₁ := by
    have hΘ_nn : 0 ≤ Θ := Real.sqrt_nonneg _
    nlinarith [hδ_th]
  obtain ⟨v₁, T_span, hT_span, hT_span_le, hne_01, hadj_01, hnT_01, hadj_iff_span⟩ :=
    unicyclic_span_at_nonhub G B T hT hTH hne_12 hadj_12 hnT_12 hadj_iff hu₀
  have hZ := lemma_3_23_case2_span_Z H T_span hT_span_le hne_01 hadj_01 hnT_01 hadj_iff_span
    L hfeas_H ha_pos (hL_deg u₀ hdeg_u0)
  have hfeas_T := hZ.1
  let P' := P.erase u₀
  have hP'_sub : ∀ ρ ∈ P', ρ ≠ u₀ := fun ρ hρ => (mem_erase.mp hρ).1
  have hP'_ports : ∀ ρ ∈ P', ρ.1 ∈ ports G B := fun ρ hρ => hP_sub ρ (erase_subset _ _ hρ)
  let F : (↥(B : Set (Fin n)) → Fin q) → ℝ := fun τ => ∑ ρ ∈ P, g_cent ρ (τ ρ)
  let F' : (↥(B : Set (Fin n)) → Fin q) → ℝ := fun τ => ∑ ρ ∈ P', g_cent ρ (τ ρ)
  have hg_mean0 : ∀ ρ, nuExp H L (fun τ => g_cent ρ (τ ρ)) = 0 := fun ρ => by
    dsimp only [g_cent, nuExp]
    have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
    have hcard : (Fintype.card {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} : ℝ) =
        (zTot H L univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
    field_simp [hz_pos.ne']; ring
  have hF_mean0 : nuExp H L F = 0 := by
    dsimp only [F, nuExp]
    rw [sum_comm]
    have h0 : ∑ ρ ∈ P, ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ}, g_cent ρ (τ.1 ρ) = 0 := by
      refine sum_eq_zero fun ρ _ => ?_
      have h1 := hg_mean0 ρ
      have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
      dsimp only [nuExp] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right hz_pos.ne'
    rw [h0, zero_div]
  have hF'_mean0 : nuExp H L F' = 0 := by
    dsimp only [F', nuExp]
    rw [sum_comm]
    have h0 : ∑ ρ ∈ P', ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ}, g_cent ρ (τ.1 ρ) = 0 := by
      refine sum_eq_zero fun ρ _ => ?_
      have h1 := hg_mean0 ρ
      have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
      dsimp only [nuExp] at h1
      exact (div_eq_zero_iff.mp h1).resolve_right hz_pos.ne'
    rw [h0, zero_div]
  have htv := nuExp_total_variance H L hfeas_H u₀ F
  let V' := ↥{v : ↥(B : Set (Fin n)) | v ≠ u₀}
  let H' := H.induce {v : ↥(B : Set (Fin n)) | v ≠ u₀}
  let L_c_H : Fin q → V' → Finset (Fin q) := fun c v => if H.Adj u₀ v.1 then (L v.1).erase c else L v.1
  let extend : Fin q → (V' → Fin q) → ↥(B : Set (Fin n)) → Fin q := fun c τ' v =>
    if hv : v = u₀ then c else τ' ⟨v, hv⟩
  let p₀_H := piSub H L univ u₀
  let condF : Fin q → ℝ := fun c =>
    if 0 < zCard H L univ u₀ c then nuExp H' (L_c_H c) (fun τ' => F (extend c τ')) else 0
  let condF' : Fin q → ℝ := fun c =>
    if 0 < zCard H L univ u₀ c then nuExp H' (L_c_H c) (fun τ' => F' (extend c τ')) else 0
  let condG : ↥(B : Set (Fin n)) → Fin q → ℝ := fun ρ c =>
    if 0 < zCard H L univ u₀ c then nuExp H' (L_c_H c) (fun τ' => g_cent ρ (extend c τ' ρ)) else 0
  have hterm1_bd : (∑ c : Fin q, p₀_H c * nuExp H' (L_c_H c) (fun τ' => (F (extend c τ') - condF c) ^ 2)) ≤
      (1 + δ₁) * ∑ ρ ∈ P', nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
    have ht1 := lemma_3_23_term1 G hd1 hη_le hε hγ_pos hα hα_le hA_ge hS hB hUni T hT hTH
      hadj_12 hadj_iff hu₀ L hfeas_H ha_pos ha_half ha_ge_8 hL_deg hδ_th hΘ_le P hP_sub g_cent
    have h_single : ∀ ρ ∈ P, ∑ c : Fin q, p₀_H c *
          nuExp H' (L_c_H c) (fun τ' => (g_cent ρ (extend c τ' ρ) - condG ρ c) ^ 2) ≤
        if ρ = u₀ then 0 else nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
      intro ρ _
      by_cases hρu : ρ = u₀
      · subst hρu
        rw [if_pos rfl]
        refine le_of_eq (sum_eq_zero fun c _ => ?_)
        by_cases hzc : 0 < zCard H L univ ρ c
        · have hfeas_c : ∃ τ', IsProperOn H' (L_c_H c) univ τ' := (htv.1 c hzc).2.1
          have hconst : (fun τ' : V' → Fin q => g_cent ρ (extend c τ' ρ)) = fun _ => g_cent ρ c :=
            funext fun τ' => by simp [extend]
          dsimp only [condG]
          rw [if_pos hzc, hconst]
          have hnu_c : nuExp H' (L_c_H c) (fun _ => g_cent ρ c) = g_cent ρ c := by
            dsimp only [nuExp]
            have hz_pos : (0 : ℝ) < zTot H' (L_c_H c) univ := by
              exact_mod_cast zTot_pos_of_univ H' (L_c_H c) hfeas_c univ
            have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} : ℝ) =
                (zTot H' (L_c_H c) univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
            rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_div_cancel_left₀ _ hz_pos.ne']
          rw [hnu_c]
          have hex : ∀ x : V' → Fin q, extend c x ρ = c := fun x => dif_pos rfl
          dsimp only [nuExp]
          simp_rw [hex, sub_self, sq, mul_zero, sum_const_zero, zero_div, mul_zero]
        · have hp0 : p₀_H c = 0 := by
            dsimp only [p₀_H, piSub]; rw [Nat.eq_zero_of_not_pos hzc, Nat.cast_zero, zero_div]
          rw [hp0, zero_mul]
      · rw [if_neg hρu]
        have htv_u0 := nuExp_total_variance H L hfeas_H u₀ (fun τ => g_cent ρ (τ ρ))
        have hnn2 : 0 ≤ ∑ c : Fin q, p₀_H c * (condG ρ c - nuExp H L (fun τ => g_cent ρ (τ ρ))) ^ 2 :=
          sum_nonneg fun c _ => mul_nonneg (piSub_nonneg H L univ u₀ c) (sq_nonneg _)
        have hvar_eq : nuExp H L (fun τ => (g_cent ρ (τ ρ) - nuExp H L (fun τ' => g_cent ρ (τ' ρ))) ^ 2) =
            nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
          rw [hg_mean0 ρ]; simp
        have h2 := htv_u0.2.2
        rw [hvar_eq] at h2
        calc ∑ c : Fin q, p₀_H c *
              nuExp H' (L_c_H c) (fun τ' => (g_cent ρ (extend c τ' ρ) - condG ρ c) ^ 2)
            ≤ (∑ c : Fin q, p₀_H c *
                nuExp H' (L_c_H c) (fun τ' => (g_cent ρ (extend c τ' ρ) - condG ρ c) ^ 2)) +
                ∑ c : Fin q, p₀_H c * (condG ρ c - nuExp H L (fun τ => g_cent ρ (τ ρ))) ^ 2 :=
              le_add_of_nonneg_right hnn2
          _ = nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := h2.symm
    have hsum_P_le : (∑ ρ ∈ P, ∑ c : Fin q, p₀_H c *
          nuExp H' (L_c_H c) (fun τ' => (g_cent ρ (extend c τ' ρ) - condG ρ c) ^ 2)) ≤
        ∑ ρ ∈ P', nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
      have h1 : (∑ ρ ∈ P, ∑ c : Fin q, p₀_H c *
            nuExp H' (L_c_H c) (fun τ' => (g_cent ρ (extend c τ' ρ) - condG ρ c) ^ 2)) ≤
          ∑ ρ ∈ P, if ρ = u₀ then 0 else nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) :=
        sum_le_sum h_single
      have h2 : (∑ ρ ∈ P, if ρ = u₀ then 0 else nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2)) =
          ∑ ρ ∈ P', nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
        by_cases hu : u₀ ∈ P
        · rw [← Finset.add_sum_erase P _ hu, if_pos rfl, zero_add]
          refine sum_congr rfl fun ρ hρ => if_neg (mem_erase.mp hρ).1
        · dsimp only [P']; rw [Finset.erase_eq_of_notMem hu]
          refine sum_congr rfl fun ρ hρ => if_neg (fun (h : ρ = u₀) => hu (h ▸ hρ))
      linarith
    exact le_trans ht1 (mul_le_mul_of_nonneg_left hsum_P_le h1δ_nn)
  let T' := T_span.induce {v : ↥(B : Set (Fin n)) | v ≠ u₀}
  let L_c_T : Fin q → V' → Finset (Fin q) := fun c v => if T_span.Adj u₀ v.1 then (L v.1).erase c else L v.1
  let condF'_T : Fin q → ℝ := fun c =>
    if 0 < zCard T_span L univ u₀ c then nuExp T' (L_c_T c) (fun τ' => F' (extend c τ')) else 0
  let B' := Real.sqrt (∑ ρ ∈ P', nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2))
  have hB'_nn : 0 ≤ B' := Real.sqrt_nonneg _
  have hcond_bd : nuExp H L (fun τ => condF' (τ u₀) ^ 2) ≤ δ_cyc * B' ^ 2 := by
    have hL_deg_T : ∀ v : ↥(B : Set (Fin n)), (G.degree v.1 : ℝ) ≤ deltaBar d η →
        a ≤ ((L v).card : ℝ) - ((T_span.neighborFinset v).card : ℝ) := fun v hdeg => by
      have hsub : T_span.neighborFinset v ⊆ H.neighborFinset v := fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hT_span_le hw
      have hle : ((T_span.neighborFinset v).card : ℝ) ≤ ((H.neighborFinset v).card : ℝ) :=
        by exact_mod_cast card_le_card hsub
      linarith [hL_deg v hdeg]
    have hT_sub : ∀ u v, T_span.Adj u v → G.Adj u.1 v.1 := fun _ _ h => hT_span_le h
    have h_cond_le := lemma_3_23_case2_cond H T_span hT_span hT_span_le hne_01 hadj_01 hnT_01
      hadj_iff_span L hfeas_H ha_pos ha_ge_8 (hL_deg u₀ hdeg_u0) P' hP'_sub g_cent
    dsimp only at h_cond_le
    rw [hF'_mean0] at h_cond_le
    simp_rw [sub_zero] at h_cond_le
    have hvar_T_cov : nuExp T_span L (fun τ => (F' τ - nuExp T_span L F') ^ 2) ≤
        (1 + δ₁) * (1 + a⁻¹) * B' ^ 2 := by
      let g_T : ↥(B : Set (Fin n)) → Fin q → ℝ := fun v col =>
        g_cent v col - nuExp T_span L (fun τ => g_cent v (τ v))
      have hF'_diff : ∀ τ, F' τ - nuExp T_span L F' = ∑ ρ ∈ P', g_T ρ (τ ρ) := fun τ => by
        dsimp only [F', g_T]
        have hE : nuExp T_span L (fun τ => ∑ ρ ∈ P', g_cent ρ (τ ρ)) =
            ∑ ρ ∈ P', nuExp T_span L (fun τ => g_cent ρ (τ ρ)) := by
          dsimp only [nuExp]; rw [sum_comm, sum_div]
        rw [hE, ← sum_sub_distrib]
      simp_rw [hF'_diff]
      have htcov := nuExp_tree_cov_of_sub G hd1 hη_le hε hγ_pos hα hα_le hA_ge hS hB Subtype.val
        Subtype.val_injective (fun v => v.2) T_span hT_span hT_sub L hfeas_T ha_pos ha_half ha_ge_8
        (fun u v _ hdeg => by
          have h1 := hL_deg_T u hdeg
          have h2 : (((T_span.neighborFinset u).erase v).card : ℝ) ≤ ((T_span.neighborFinset u).card : ℝ) :=
            by exact_mod_cast (Finset.card_erase_le : ((T_span.neighborFinset u).erase v).card ≤ _)
          linarith)
        hδ_th hΘ_le P' hP'_ports g_cent
      have h_single_T : ∑ ρ ∈ P', nuExp T_span L (fun τ => g_T ρ (τ ρ) ^ 2) ≤
          (1 + a⁻¹) * B' ^ 2 := by
        rw [Real.sq_sqrt (sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _)]
        rw [mul_sum]
        refine sum_le_sum fun ρ hρ => ?_
        have h1 := hZ.2.2.2.2 g_cent ρ (hP'_sub ρ hρ)
        rw [hg_mean0 ρ] at h1
        simp_rw [sub_zero] at h1
        exact h1
      calc nuExp T_span L (fun τ => (∑ ρ ∈ P', g_T ρ (τ ρ)) ^ 2)
          ≤ (1 + δ₁) * ∑ ρ ∈ P', nuExp T_span L (fun τ => g_T ρ (τ ρ) ^ 2) := htcov
        _ ≤ (1 + δ₁) * ((1 + a⁻¹) * B' ^ 2) := mul_le_mul_of_nonneg_left h_single_T h1δ_nn
        _ = (1 + δ₁) * (1 + a⁻¹) * B' ^ 2 := by ring
    have hT_cond_cov : nuExp T_span L (fun τ => (condF'_T (τ u₀) - nuExp T_span L F') ^ 2) ≤
        (Θ ^ 2 / (1 - Θ ^ 2)) * (1 + a⁻¹) * B' ^ 2 := by
      let g_T : ↥(B : Set (Fin n)) → Fin q → ℝ := fun v col =>
        g_cent v col - nuExp T_span L (fun τ => g_cent v (τ v))
      let condG_T : ↥(B : Set (Fin n)) → Fin q → ℝ := fun ρ c =>
        if 0 < zCard T_span L univ u₀ c then nuExp T' (L_c_T c) (fun τ' => g_T ρ (extend c τ' ρ)) else 0
      have h_diff_c : ∀ c, 0 < zCard T_span L univ u₀ c →
          condF'_T c - nuExp T_span L F' = ∑ ρ ∈ P', condG_T ρ c := fun c hzc => by
        dsimp only [condF'_T, condG_T, F']
        rw [if_pos hzc]
        simp_rw [if_pos hzc]
        have hE : nuExp T_span L (fun τ => ∑ ρ ∈ P', g_cent ρ (τ ρ)) =
            ∑ ρ ∈ P', nuExp T_span L (fun τ => g_cent ρ (τ ρ)) := by
          dsimp only [nuExp]; rw [sum_comm, sum_div]
        rw [hE]
        have htv_T := nuExp_total_variance T_span L hfeas_T u₀ F'
        have hfeas_c : ∃ τ', IsProperOn T' (L_c_T c) univ τ' := (htv_T.1 c hzc).2.1
        have hz_pos : (0 : ℝ) < zTot T' (L_c_T c) univ := by
          exact_mod_cast zTot_pos_of_univ T' (L_c_T c) hfeas_c univ
        have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn T' (L_c_T c) univ τ'} : ℝ) =
            (zTot T' (L_c_T c) univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
        have hsum1 : (∑ τ' : {τ' : V' → Fin q // IsProperOn T' (L_c_T c) univ τ'},
              ∑ ρ ∈ P', g_cent ρ (extend c τ'.1 ρ)) =
            ∑ ρ ∈ P', ∑ τ' : {τ' : V' → Fin q // IsProperOn T' (L_c_T c) univ τ'},
              g_cent ρ (extend c τ'.1 ρ) := sum_comm
        have h_nu1 : nuExp T' (L_c_T c) (fun τ' => ∑ ρ ∈ P', g_cent ρ (extend c τ' ρ)) =
            ∑ ρ ∈ P', nuExp T' (L_c_T c) (fun τ' => g_cent ρ (extend c τ' ρ)) := by
          dsimp only [nuExp]; rw [hsum1, sum_div]
        rw [h_nu1, ← sum_sub_distrib]
        refine sum_congr rfl fun ρ _ => ?_
        have hsub_ρ : (∑ τ' : {τ' : V' → Fin q // IsProperOn T' (L_c_T c) univ τ'}, g_T ρ (extend c τ'.1 ρ)) =
            (∑ τ' : {τ' : V' → Fin q // IsProperOn T' (L_c_T c) univ τ'}, g_cent ρ (extend c τ'.1 ρ)) -
              (zTot T' (L_c_T c) univ : ℝ) *
                ((∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T_span L univ τ}, g_cent ρ (τ.1 ρ)) /
                  (zTot T_span L univ : ℝ)) := by
          dsimp only [g_T, nuExp]
          rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, mul_comm]
        change nuExp T' (L_c_T c) (fun τ' => g_cent ρ (extend c τ' ρ)) -
            nuExp T_span L (fun τ => g_cent ρ (τ ρ)) =
          nuExp T' (L_c_T c) (fun τ' => g_T ρ (extend c τ' ρ))
        dsimp only [nuExp]
        rw [hsub_ρ, sub_div, mul_div_cancel_left₀ _ hz_pos.ne']
      have h_eq_nu : nuExp T_span L (fun τ => (condF'_T (τ u₀) - nuExp T_span L F') ^ 2) =
          nuExp T_span L (fun τ => (∑ ρ ∈ P', condG_T ρ (τ u₀)) ^ 2) := by
        refine congrArg (fun s => s / (zTot T_span L univ : ℝ)) (sum_congr rfl fun τ _ => ?_)
        dsimp only
        have hzc : 0 < zCard T_span L univ u₀ (τ.1 u₀) := by
          rw [zCard, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
          exact ⟨⟨τ.1, τ.2, rfl⟩⟩
        rw [h_diff_c (τ.1 u₀) hzc]
      rw [h_eq_nu]
      have htr := lemma_tree_root_cond_cov G hd1 hη_le hε hγ_pos hα hα_le hA_ge
        T_span hT_span hT_sub hS hB L hfeas_T ha_pos ha_half ha_ge_8 hL_deg_T hΘ_le2
        u₀ P' hP'_ports (fun h => hP'_sub u₀ h rfl) g_cent
      have h_single_T : ∑ ρ ∈ P', nuExp T_span L (fun τ => g_T ρ (τ ρ) ^ 2) ≤
          (1 + a⁻¹) * B' ^ 2 := by
        rw [Real.sq_sqrt (sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _)]
        rw [mul_sum]
        refine sum_le_sum fun ρ hρ => ?_
        have h1 := hZ.2.2.2.2 g_cent ρ (hP'_sub ρ hρ)
        rw [hg_mean0 ρ] at h1
        simp_rw [sub_zero] at h1
        exact h1
      have h1Θ_pos : 0 < 1 - Θ ^ 2 := by linarith [hΘ_le]
      calc nuExp T_span L (fun τ => (∑ ρ ∈ P', condG_T ρ (τ u₀)) ^ 2)
          ≤ (Θ ^ 2 / (1 - Θ ^ 2)) * ∑ ρ ∈ P', nuExp T_span L (fun τ => g_T ρ (τ ρ) ^ 2) := htr
        _ ≤ (Θ ^ 2 / (1 - Θ ^ 2)) * ((1 + a⁻¹) * B' ^ 2) :=
            mul_le_mul_of_nonneg_left h_single_T (div_nonneg (sq_nonneg _) h1Θ_pos.le)
        _ = (Θ ^ 2 / (1 - Θ ^ 2)) * (1 + a⁻¹) * B' ^ 2 := by ring
    have h_comb : 16 * nuExp T_span L (fun τ => (condF'_T (τ u₀) - nuExp T_span L F') ^ 2) +
          (4 * (1 + a⁻¹) / a) * nuExp T_span L (fun τ => (F' τ - nuExp T_span L F') ^ 2) ≤
        δ_cyc * B' ^ 2 := by
      have h16 := mul_le_mul_of_nonneg_left hT_cond_cov (by norm_num : (0 : ℝ) ≤ 16)
      have h4 := mul_le_mul_of_nonneg_left hvar_T_cov (by positivity : 0 ≤ 4 * (1 + a⁻¹) / a)
      calc 16 * nuExp T_span L (fun τ => (condF'_T (τ u₀) - nuExp T_span L F') ^ 2) +
            (4 * (1 + a⁻¹) / a) * nuExp T_span L (fun τ => (F' τ - nuExp T_span L F') ^ 2)
          ≤ 16 * ((Θ ^ 2 / (1 - Θ ^ 2)) * (1 + a⁻¹) * B' ^ 2) +
              (4 * (1 + a⁻¹) / a) * ((1 + δ₁) * (1 + a⁻¹) * B' ^ 2) := add_le_add h16 h4
        _ = δ_cyc * B' ^ 2 := by dsimp only [δ_cyc]; ring
    change nuExp H L (fun τ => condF' (τ u₀) ^ 2) ≤ _ at h_cond_le
    exact le_trans h_cond_le h_comb
  let S₀ : Fin q → ℝ := fun c => if u₀ ∈ P then g_cent u₀ c else 0
  have hterm2_bd : (∑ c : Fin q, p₀_H c * (condF c - nuExp H L F) ^ 2) ≤
      (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) + η₂ * B') ^ 2 := by
    simp_rw [hF_mean0, sub_zero]
    have h_cond_split : ∀ c, 0 < zCard H L univ u₀ c → condF c = S₀ c + condF' c := fun c hzc => by
      dsimp only [condF, condF', S₀, F, F']
      rw [if_pos hzc, if_pos hzc]
      have hfeas_c : ∃ τ', IsProperOn H' (L_c_H c) univ τ' := (htv.1 c hzc).2.1
      have hz_pos : (0 : ℝ) < zTot H' (L_c_H c) univ := by
        exact_mod_cast zTot_pos_of_univ H' (L_c_H c) hfeas_c univ
      have hcard : (Fintype.card {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'} : ℝ) =
          (zTot H' (L_c_H c) univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
      dsimp only [nuExp]
      by_cases hu : u₀ ∈ P
      · rw [if_pos hu]
        have hsum_τ : (∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'},
              ∑ ρ ∈ P, g_cent ρ (extend c τ'.1 ρ)) =
            ∑ τ' : {τ' : V' → Fin q // IsProperOn H' (L_c_H c) univ τ'},
              (g_cent u₀ c + ∑ ρ ∈ P', g_cent ρ (extend c τ'.1 ρ)) := by
          refine sum_congr rfl fun τ' _ => ?_
          rw [← Finset.add_sum_erase P _ hu]
          congr 1; simp [extend]
        rw [hsum_τ, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, add_div,
          mul_div_cancel_left₀ _ hz_pos.ne']
      · rw [if_neg hu, zero_add]
        simp [P', Finset.erase_eq_of_notMem hu]
    have h_eq_sum : ∑ c : Fin q, p₀_H c * condF c ^ 2 =
        ∑ c : Fin q, p₀_H c * (S₀ c + condF' c) ^ 2 := by
      refine sum_congr rfl fun c _ => ?_
      by_cases hzc : 0 < zCard H L univ u₀ c
      · rw [h_cond_split c hzc]
      · have hp0 : p₀_H c = 0 := by
          dsimp only [p₀_H, piSub]; rw [Nat.eq_zero_of_not_pos hzc, Nat.cast_zero, zero_div]
        rw [hp0, zero_mul, zero_mul]
    rw [h_eq_sum]
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin q))
      (fun c => Real.sqrt (p₀_H c) * S₀ c) (fun c => Real.sqrt (p₀_H c) * condF' c)
    have h1 : (∑ c : Fin q, (Real.sqrt (p₀_H c) * S₀ c) ^ 2) = ∑ c : Fin q, p₀_H c * S₀ c ^ 2 := by
      refine sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (piSub_nonneg H L univ u₀ c)]
    have h2 : (∑ c : Fin q, (Real.sqrt (p₀_H c) * condF' c) ^ 2) = ∑ c : Fin q, p₀_H c * condF' c ^ 2 := by
      refine sum_congr rfl fun c _ => ?_
      rw [mul_pow, Real.sq_sqrt (piSub_nonneg H L univ u₀ c)]
    have h3 : (∑ c : Fin q, (Real.sqrt (p₀_H c) * S₀ c) * (Real.sqrt (p₀_H c) * condF' c)) =
        ∑ c : Fin q, p₀_H c * (S₀ c * condF' c) := by
      refine sum_congr rfl fun c _ => ?_
      calc Real.sqrt (p₀_H c) * S₀ c * (Real.sqrt (p₀_H c) * condF' c)
          = (Real.sqrt (p₀_H c) * Real.sqrt (p₀_H c)) * (S₀ c * condF' c) := by ring
        _ = p₀_H c * (S₀ c * condF' c) := by rw [Real.mul_self_sqrt (piSub_nonneg H L univ u₀ c)]
    have h_cross : ∑ c : Fin q, p₀_H c * (S₀ c * condF' c) ≤
        Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) *
          Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2) := by
      rw [← h3]
      have hsq := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, h1, h2, Real.sqrt_mul (sum_nonneg fun c _ => mul_nonneg (piSub_nonneg H L univ u₀ c) (sq_nonneg _))] at hsq
      exact le_trans (le_abs_self _) hsq
    have hB_cond : Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2) ≤ η₂ * B' := by
      have h_eq_nu : ∑ c : Fin q, p₀_H c * condF' c ^ 2 = nuExp H L (fun τ => condF' (τ u₀) ^ 2) := by
        let eSig : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} ≃
            Σ c : Fin q, {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} :=
          { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
            invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
        dsimp only [nuExp, p₀_H, piSub]
        rw [Fintype.sum_equiv eSig (fun τ => condF' (τ.1 u₀) ^ 2) (fun x => condF' (x.2.1 u₀) ^ 2) (fun _ => rfl),
          Fintype.sum_sigma, sum_div]
        refine sum_congr rfl fun c _ => ?_
        have ht : ∀ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c},
            condF' (τ.1 u₀) ^ 2 = condF' c ^ 2 := fun τ => by rw [τ.2.2]
        simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
        ring
      rw [h_eq_nu]
      have h_sq_eta : (η₂ * B') ^ 2 = δ_cyc * B' ^ 2 := by
        dsimp only [η₂]
        have hδ_nn : 0 ≤ δ_cyc := by
          have h1Θ_pos : 0 < 1 - Θ ^ 2 := by linarith [hΘ_le]
          dsimp only [δ_cyc]
          positivity
        rw [mul_pow, Real.sq_sqrt hδ_nn]
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hB'_nn), h_sq_eta]
      exact Real.sqrt_le_sqrt hcond_bd
    have h_exp : ∑ c : Fin q, p₀_H c * (S₀ c + condF' c) ^ 2 =
        ∑ c : Fin q, p₀_H c * S₀ c ^ 2 + 2 * ∑ c : Fin q, p₀_H c * (S₀ c * condF' c) +
          ∑ c : Fin q, p₀_H c * condF' c ^ 2 := by
      have ht : ∀ c : Fin q, p₀_H c * (S₀ c + condF' c) ^ 2 =
          p₀_H c * S₀ c ^ 2 + 2 * (p₀_H c * (S₀ c * condF' c)) + p₀_H c * condF' c ^ 2 := fun _ => by ring
      simp_rw [ht, sum_add_distrib, ← mul_sum]
    have hS0_sq : (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2)) ^ 2 = ∑ c : Fin q, p₀_H c * S₀ c ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (piSub_nonneg H L univ u₀ c) (sq_nonneg _))
    have hcF'_sq : (Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2)) ^ 2 = ∑ c : Fin q, p₀_H c * condF' c ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (piSub_nonneg H L univ u₀ c) (sq_nonneg _))
    have h_mid : (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) +
          Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2)) ^ 2 ≤
        (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) + η₂ * B') ^ 2 := by
      have h_le : Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) +
            Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2) ≤
          Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) + η₂ * B' := add_le_add le_rfl hB_cond
      exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h_le 2
    rw [h_exp]
    calc ∑ c : Fin q, p₀_H c * S₀ c ^ 2 + 2 * ∑ c : Fin q, p₀_H c * (S₀ c * condF' c) +
          ∑ c : Fin q, p₀_H c * condF' c ^ 2
        ≤ (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2)) ^ 2 +
            2 * (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) *
              Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2)) +
            (Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2)) ^ 2 := by
          rw [hS0_sq, hcF'_sq]; linarith [h_cross]
      _ = (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) +
            Real.sqrt (∑ c : Fin q, p₀_H c * condF' c ^ 2)) ^ 2 := by ring
      _ ≤ (Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2) + η₂ * B') ^ 2 := h_mid
  have hS0_eq : ∑ c : Fin q, p₀_H c * S₀ c ^ 2 =
      if u₀ ∈ P then nuExp H L (fun τ => g_cent u₀ (τ u₀) ^ 2) else 0 := by
    by_cases hu : u₀ ∈ P
    · rw [if_pos hu]
      have hS_eq : ∀ c, S₀ c = g_cent u₀ c := fun c => by dsimp only [S₀]; rw [if_pos hu]
      simp_rw [hS_eq]
      let eSig : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ} ≃
          Σ c : Fin q, {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c} :=
        { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₀, ⟨τ, hτ, rfl⟩⟩
          invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
      dsimp only [nuExp, p₀_H, piSub]
      rw [Fintype.sum_equiv eSig (fun τ => g_cent u₀ (τ.1 u₀) ^ 2) (fun x => g_cent u₀ (x.2.1 u₀) ^ 2) (fun _ => rfl),
        Fintype.sum_sigma, sum_div]
      refine sum_congr rfl fun c _ => ?_
      have ht : ∀ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn H L univ τ ∧ τ u₀ = c},
          g_cent u₀ (τ.1 u₀) ^ 2 = g_cent u₀ c ^ 2 := fun τ => by rw [τ.2.2]
      simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
      ring
    · rw [if_neg hu]
      refine sum_eq_zero fun c _ => ?_
      dsimp only [S₀]; rw [if_neg hu]; ring
  have hP_split : ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) =
      (∑ c : Fin q, p₀_H c * S₀ c ^ 2) + B' ^ 2 := by
    rw [hS0_eq, Real.sq_sqrt (sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _)]
    by_cases hu : u₀ ∈ P
    · rw [if_pos hu, ← Finset.add_sum_erase P _ hu]
    · rw [if_neg hu, zero_add]; dsimp only [P']; rw [Finset.erase_eq_of_notMem hu]
  set A₀ := Real.sqrt (∑ c : Fin q, p₀_H c * S₀ c ^ 2)
  have hA0_sq : A₀ ^ 2 = ∑ c : Fin q, p₀_H c * S₀ c ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun c _ => mul_nonneg (piSub_nonneg H L univ u₀ c) (sq_nonneg _))
  have hB'_sq : B' ^ 2 = ∑ ρ ∈ P', nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) :=
    Real.sq_sqrt (sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _)
  have h_amgm : 2 * A₀ * B' ≤ A₀ ^ 2 + B' ^ 2 := by nlinarith [sq_nonneg (A₀ - B')]
  have h_eta_nn : 0 ≤ η₂ := Real.sqrt_nonneg _
  have h_del_nn : 0 ≤ δ₁ := by
    have hΘ_nn : 0 ≤ Θ := Real.sqrt_nonneg _
    nlinarith [hδ_th]
  rw [← hB'_sq] at hterm1_bd
  have hA0_le : (1 + η₂) * A₀ ^ 2 ≤ (1 + δ₁ + η₂ + η₂ ^ 2) * A₀ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg η₂]) (sq_nonneg A₀)
  calc nuExp H L (fun τ => (∑ ρ ∈ P, g_cent ρ (τ ρ)) ^ 2)
      = nuExp H L (fun τ => (F τ - nuExp H L F) ^ 2) := by simp only [F, hF_mean0, sub_zero]
    _ = (∑ c : Fin q, p₀_H c * nuExp H' (L_c_H c) (fun τ' => (F (extend c τ') - condF c) ^ 2)) +
          ∑ c : Fin q, p₀_H c * (condF c - nuExp H L F) ^ 2 := htv.2.2
    _ ≤ (1 + δ₁) * B' ^ 2 + (A₀ + η₂ * B') ^ 2 := add_le_add hterm1_bd hterm2_bd
    _ = A₀ ^ 2 + η₂ * (2 * A₀ * B') + (1 + δ₁ + η₂ ^ 2) * B' ^ 2 := by ring
    _ ≤ A₀ ^ 2 + η₂ * (A₀ ^ 2 + B' ^ 2) + (1 + δ₁ + η₂ ^ 2) * B' ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left h_amgm h_eta_nn]
    _ = (1 + η₂) * A₀ ^ 2 + (1 + δ₁ + η₂ + η₂ ^ 2) * B' ^ 2 := by ring
    _ ≤ (1 + δ₁ + η₂ + η₂ ^ 2) * A₀ ^ 2 + (1 + δ₁ + η₂ + η₂ ^ 2) * B' ^ 2 :=
        add_le_add hA0_le le_rfl
    _ = (1 + δ₁ + η₂ + η₂ ^ 2) * (A₀ ^ 2 + B' ^ 2) := by ring
    _ = (1 + δ₁ + η₂ + η₂ ^ 2) * ∑ ρ ∈ P, nuExp H L (fun τ => g_cent ρ (τ ρ) ^ 2) := by
        rw [hP_split, hA0_sq]

private lemma lemma_3_23_deg_bound {n q : ℕ} (G : SimpleGraph (Fin n)) (d η : ℝ)
    (B : Finset (Fin n)) (x : Fin n → Fin q)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hL_eq : ∀ v : ↥(B : Set (Fin n)),
      L v = univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c))
    {u : ↥(B : Set (Fin n))} (hdeg : (G.degree u.1 : ℝ) ≤ deltaBar d η) :
    (q : ℝ) - deltaBar d η ≤
      ((L u).card : ℝ) - (((G.induce (B : Set (Fin n))).neighborFinset u).card : ℝ) := by
  let H := G.induce (B : Set (Fin n))
  let N_ext := (G.neighborFinset u.1).filter (fun w => w ∉ B)
  let N_int := (G.neighborFinset u.1).filter (fun w => w ∈ B)
  have hdeg_split : N_ext.card + N_int.card = G.degree u.1 := by
    have h1 := sum_filter_add_sum_filter_not (G.neighborFinset u.1) (fun w => w ∉ B) (fun _ => (1 : ℕ))
    simp only [sum_const, nsmul_eq_mul, mul_one, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have heq : (G.neighborFinset u.1).filter (fun w => ¬ w ∉ B) = N_int := by
      ext w; simp [N_int]
    rw [heq] at h1
    exact h1
  have hLu_ge : (q : ℝ) - (N_ext.card : ℝ) ≤ ((L u).card : ℝ) := by
    have hsub_compl : (univ \ L u) ⊆ N_ext.image x := by
      intro c hc
      rw [mem_sdiff, hL_eq u, mem_filter] at hc
      have hnot : ¬ ∀ w ∉ B, G.Adj u.1 w → x w ≠ c := fun h => hc.2 ⟨mem_univ _, h⟩
      push Not at hnot
      rcases hnot with ⟨w, hwB, hadj_w, hxw⟩
      rw [mem_image]
      exact ⟨w, mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hadj_w, hwB⟩, hxw⟩
    have hcard_le : (univ \ L u).card ≤ N_ext.card :=
      le_trans (card_le_card hsub_compl) card_image_le
    have hsplit_q : (L u).card + (univ \ L u).card = q := by
      rw [add_comm, card_sdiff_add_card_eq_card (subset_univ _), card_fin]
    have : ((L u).card : ℝ) + ((univ \ L u).card : ℝ) = q := by exact_mod_cast hsplit_q
    have hcard_r : ((univ \ L u).card : ℝ) ≤ N_ext.card := by exact_mod_cast hcard_le
    linarith
  have hch_le : (H.neighborFinset u).card ≤ N_int.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
    rw [mem_coe, SimpleGraph.mem_neighborFinset] at hw
    exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hw, w.2⟩
  have hch_r : ((H.neighborFinset u).card : ℝ) ≤ N_int.card := by exact_mod_cast hch_le
  have hdeg_r : (N_ext.card : ℝ) + (N_int.card : ℝ) = (G.degree u.1 : ℝ) := by exact_mod_cast hdeg_split
  linarith

private lemma pin_expect_eq_nuExp {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (x : Fin n → Fin q) (hx : IsFeasible G q B x)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hL_eq : ∀ v : ↥(B : Set (Fin n)),
      L v = univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c))
    (H : (↥(B : Set (Fin n)) → Fin q) → ℝ) :
    expect (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
        (fun σ => H (fun v => σ v.1)) =
      nuExp (G.induce (B : Set (Fin n))) L H := by
  set μ := MarkovMixing.properColoringDist G q
  let T := G.induce (B : Set (Fin n))
  rcases hx with ⟨y, hy_prop, hy_eq⟩
  have hB_ext : ∀ u ∉ B, ∀ w ∉ B, G.Adj u w → x u ≠ x w := fun u hu w hw hadj => by
    rw [← hy_eq u hu, ← hy_eq w hw]; exact hy_prop u w hadj
  let e : {σ : Fin n → Fin q // (∀ w ∈ univ \ B, σ w = x w) ∧ MarkovMixing.IsProperColoring G σ} ≃
      {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ} :=
    { toFun := fun s =>
        let σ := s.1
        let hσ_eq := s.2.1
        let hσ_prop := s.2.2
        ⟨fun v => σ v.1,
          ⟨fun v _ => by
            rw [hL_eq v, mem_filter]
            refine ⟨mem_univ _, fun u hu hadj => ?_⟩
            rw [← hσ_eq u (mem_sdiff.mpr ⟨mem_univ _, hu⟩)]
            exact hσ_prop u v.1 hadj.symm,
           fun v₁ _ v₂ _ hadj => hσ_prop v₁.1 v₂.1 hadj,
           fun v hv => False.elim (hv (mem_univ _))⟩⟩
      invFun := fun t =>
        let τ := t.1
        let hτ := t.2
        ⟨fun w => if hw : w ∈ B then τ ⟨w, hw⟩ else x w,
          ⟨fun w hw => by dsimp only; rw [dif_neg (mem_sdiff.mp hw).2],
           fun u w hadj => by
             by_cases hu : u ∈ B <;> by_cases hw : w ∈ B
             · simp only [dif_pos hu, dif_pos hw]
               exact hτ.2.1 ⟨u, hu⟩ (mem_univ _) ⟨w, hw⟩ (mem_univ _) hadj
             · simp only [dif_pos hu, dif_neg hw]
               have hmem : τ ⟨u, hu⟩ ∈ L ⟨u, hu⟩ := hτ.1 ⟨u, hu⟩ (mem_univ _)
               rw [hL_eq ⟨u, hu⟩, mem_filter] at hmem
               exact (hmem.2 w hw hadj).symm
             · simp only [dif_neg hu, dif_pos hw]
               have hmem : τ ⟨w, hw⟩ ∈ L ⟨w, hw⟩ := hτ.1 ⟨w, hw⟩ (mem_univ _)
               rw [hL_eq ⟨w, hw⟩, mem_filter] at hmem
               exact hmem.2 u hu hadj.symm
             · simp only [dif_neg hu, dif_neg hw]
               exact hB_ext u hu w hw hadj⟩⟩
      left_inv := fun s => by
        refine Subtype.ext (funext fun w => ?_)
        by_cases hw : w ∈ B
        · simp [hw]
        · simp [hw, s.2.1 w (mem_sdiff.mpr ⟨mem_univ _, hw⟩)]
      right_inv := fun t => by
        refine Subtype.ext (funext fun v => ?_)
        simp }
  let u0 : ℝ := (Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} : ℝ)⁻¹
  have hu0_pos : 0 < u0 := by
    have : Nonempty {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} := ⟨⟨y, hy_prop⟩⟩
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hμ_eq : ∀ σ, μ σ = if MarkovMixing.IsProperColoring G σ then u0 else 0 := fun σ => by
    by_cases h : MarkovMixing.IsProperColoring G σ <;> simp [μ, MarkovMixing.properColoringDist, u0, h]
  let Fset := univ.filter (fun σ : Fin n → Fin q => (∀ w ∈ univ \ B, σ w = x w) ∧ MarkovMixing.IsProperColoring G σ)
  have hF_card : (Fset.card : ℝ) = (zTot T L univ : ℝ) := by
    have h1 : Fset.card = Fintype.card {σ : Fin n → Fin q // (∀ w ∈ univ \ B, σ w = x w) ∧ MarkovMixing.IsProperColoring G σ} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, zTot, Nat.card_eq_fintype_card]
  have hden : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z) =
      u0 * (zTot T L univ : ℝ) := by
    have ht : ∀ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w),
        μ z = if MarkovMixing.IsProperColoring G z then u0 else 0 := fun z _ => hμ_eq z
    rw [sum_congr rfl ht, ← sum_filter]
    have hfe : (univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w)).filter
        (fun z => MarkovMixing.IsProperColoring G z) = Fset := by
      ext z; simp [Fset, and_comm]
    rw [hfe, sum_const, nsmul_eq_mul, mul_comm, hF_card]
  have hnum : (∑ σ : Fin n → Fin q, if ∀ w ∈ univ \ B, σ w = x w then μ σ * H (fun v => σ v.1) else 0) =
      u0 * ∑ τ : {τ : ↥(B : Set (Fin n)) → Fin q // IsProperOn T L univ τ}, H τ.1 := by
    have ht : ∀ σ ∈ (univ : Finset (Fin n → Fin q)),
        (if ∀ w ∈ univ \ B, σ w = x w then μ σ * H (fun v => σ v.1) else 0) =
        if σ ∈ Fset then u0 * H (fun v => σ v.1) else 0 := fun σ _ => by
      by_cases h1 : ∀ w ∈ univ \ B, σ w = x w <;> by_cases h2 : MarkovMixing.IsProperColoring G σ
      · rw [if_pos h1, if_pos (mem_filter.mpr ⟨mem_univ _, h1, h2⟩), hμ_eq σ, if_pos h2]
      · rw [if_pos h1, if_neg (fun h => h2 (mem_filter.mp h).2.2), hμ_eq σ, if_neg h2, zero_mul]
      · rw [if_neg h1, if_neg (fun h => h1 (mem_filter.mp h).2.1)]
      · rw [if_neg h1, if_neg (fun h => h1 (mem_filter.mp h).2.1)]
    rw [sum_congr rfl ht, ← sum_filter, filter_univ_mem, ← mul_sum]
    congr 1
    rw [← Finset.sum_coe_sort Fset]
    let e' : Fset ≃ {σ : Fin n → Fin q // (∀ w ∈ univ \ B, σ w = x w) ∧ MarkovMixing.IsProperColoring G σ} :=
      { toFun := fun ⟨σ, hσ⟩ => ⟨σ, (mem_filter.mp hσ).2⟩
        invFun := fun ⟨σ, hσ⟩ => ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv (e'.trans e) (fun s => H (fun v => s.1 v.1)) (fun τ => H τ.1) (fun _ => rfl)]
  have hL : expect (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x) (fun σ => H (fun v => σ v.1)) =
      (∑ σ : Fin n → Fin q, if ∀ w ∈ univ \ B, σ w = x w then μ σ * H (fun v => σ v.1) else 0) /
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z) := by
    dsimp only [expect, SpinGirth5.pin]
    rw [sum_div]
    refine sum_congr rfl fun σ _ => ?_
    by_cases hσ : ∀ w ∈ univ \ B, σ w = x w
    · rw [if_pos hσ, if_pos hσ]
      convert (show μ σ / (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z) *
          H (fun v => σ v.1) =
          (μ σ * H (fun v => σ v.1)) /
          (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z) by ring) using 2
      congr 2
      ext z; simp only [mem_filter, mem_univ, true_and]
    · rw [if_neg hσ, if_neg hσ, zero_mul, zero_div]
  dsimp only [nuExp]
  rw [hL, hnum, hden, mul_div_mul_left _ _ hu0_pos.ne']

private lemma lemma_3_23_case2_arith (Θ δ' a δ₁ δ : ℝ)
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ δ) (hδ'_sq_le : δ' ^ 2 ≤ δ')
    (ha_pos : 0 < a) (ha_ge_8 : 8 ≤ a) (ha_ge_112 : 112 / δ' ^ 2 ≤ a)
    (_hΘ_nn : 0 ≤ Θ) (_hΘ_le : Θ ^ 2 ≤ 1 / 4) (hΘ_sq_le : Θ ^ 2 ≤ δ' ^ 2 / 576)
    (hδ₁_nn : 0 ≤ δ₁) (hδ₁_le : δ₁ ≤ δ' / 5) (hδ'_le1 : δ' ≤ 1) :
    let δ_cyc := (16 * (Θ ^ 2 / (1 - Θ ^ 2)) + 4 * (1 + a⁻¹) / a * (1 + δ₁)) * (1 + a⁻¹)
    let η₂ := Real.sqrt δ_cyc
    1 + δ₁ + η₂ + η₂ ^ 2 ≤ 1 + δ := by
  intro δ_cyc η₂
  have h1Θ_ge : 3 / 4 ≤ 1 - Θ ^ 2 := by linarith
  have ht1_le : Θ ^ 2 / (1 - Θ ^ 2) ≤ (4 / 3) * Θ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc Θ ^ 2 = (4 / 3 * Θ ^ 2) * (3 / 4) := by ring
      _ ≤ (4 / 3 * Θ ^ 2) * (1 - Θ ^ 2) := mul_le_mul_of_nonneg_left h1Θ_ge (by positivity)
  have ha_inv_le : a⁻¹ ≤ 1 / 8 := by
    rw [inv_le_comm₀ ha_pos (by norm_num)]; linarith
  have h1a_le : 1 + a⁻¹ ≤ 9 / 8 := by linarith
  have h1d_le : 1 + δ₁ ≤ 6 / 5 := by linarith
  have hp1 : 16 * (Θ ^ 2 / (1 - Θ ^ 2)) ≤ δ' ^ 2 / 24 := by
    have h1 : 16 * (Θ ^ 2 / (1 - Θ ^ 2)) ≤ 16 * ((4 / 3) * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left ht1_le (by norm_num)
    have h2 : 16 * ((4 / 3) * Θ ^ 2) ≤ 16 * ((4 / 3) * (δ' ^ 2 / 576)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΘ_sq_le (by norm_num)) (by norm_num)
    have h3 : 16 * ((4 / 3) * (δ' ^ 2 / 576)) = δ' ^ 2 / 27 := by ring
    have h4 : δ' ^ 2 / 27 ≤ δ' ^ 2 / 24 := div_le_div_of_nonneg_left (sq_nonneg δ') (by norm_num) (by norm_num)
    linarith [h1, h2, h3, h4]
  have hp2 : 4 * (1 + a⁻¹) / a * (1 + δ₁) ≤ 6 / a := by
    have h1 : 4 * (1 + a⁻¹) * (1 + δ₁) ≤ 4 * (9 / 8) * (6 / 5) := by
      have h1a : 4 * (1 + a⁻¹) ≤ 4 * (9 / 8) := by linarith
      exact mul_le_mul h1a h1d_le (by linarith) (by norm_num)
    have h2 : 4 * (1 + a⁻¹) / a * (1 + δ₁) = (4 * (1 + a⁻¹) * (1 + δ₁)) / a := by ring
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith [h1]) ha_pos.le
  have hp3 : 6 / a ≤ δ' ^ 2 / 18 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num)]
    calc (6 : ℝ) * 18 ≤ 112 := by norm_num
      _ = (112 / δ' ^ 2) * δ' ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hδ'_pos.ne')).symm
      _ ≤ a * δ' ^ 2 := mul_le_mul_of_nonneg_right ha_ge_112 (sq_nonneg _)
      _ = δ' ^ 2 * a := mul_comm _ _
  have hsum_in : 16 * (Θ ^ 2 / (1 - Θ ^ 2)) + 4 * (1 + a⁻¹) / a * (1 + δ₁) ≤ δ' ^ 2 / 10 := by
    have h1 : δ' ^ 2 / 24 + δ' ^ 2 / 18 = (7 / 72 : ℝ) * δ' ^ 2 := by ring
    have h2 : (7 / 72 : ℝ) * δ' ^ 2 ≤ (1 / 10 : ℝ) * δ' ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have h3 : (1 / 10 : ℝ) * δ' ^ 2 = δ' ^ 2 / 10 := by ring
    linarith [hp1, hp2, hp3, h1, h2, h3]
  have hδ_cyc_le : δ_cyc ≤ δ' ^ 2 / 8 := by
    have h_fin : δ_cyc ≤ (δ' ^ 2 / 10) * (9 / 8) := by
      dsimp only [δ_cyc]
      exact mul_le_mul hsum_in h1a_le (by positivity) (by positivity)
    have h1 : (δ' ^ 2 / 10) * (9 / 8) = (9 / 80 : ℝ) * δ' ^ 2 := by ring
    have h2 : (9 / 80 : ℝ) * δ' ^ 2 ≤ (1 / 8 : ℝ) * δ' ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have h3 : (1 / 8 : ℝ) * δ' ^ 2 = δ' ^ 2 / 8 := by ring
    linarith [h_fin, h1, h2, h3]
  have hη₂_le : η₂ ≤ δ' / 2 := by
    have h1 : δ_cyc ≤ (δ' / 2) ^ 2 := by
      have h2 : (δ' / 2) ^ 2 = δ' ^ 2 / 4 := by ring
      have h3 : δ' ^ 2 / 8 ≤ δ' ^ 2 / 4 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)
      linarith [hδ_cyc_le, h2, h3]
    calc η₂ = Real.sqrt δ_cyc := rfl
      _ ≤ Real.sqrt ((δ' / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = δ' / 2 := Real.sqrt_sq (by positivity)
  have hη₂_sq : η₂ ^ 2 ≤ δ' / 8 := by
    have hδ_nn : 0 ≤ δ_cyc := by
      dsimp only [δ_cyc]
      have : 0 < 1 - Θ ^ 2 := by linarith
      have : 0 ≤ 1 + δ₁ := by positivity
      positivity
    rw [Real.sq_sqrt hδ_nn]
    have h1 : δ' ^ 2 / 8 ≤ δ' / 8 := div_le_div_of_nonneg_right hδ'_sq_le (by norm_num)
    linarith
  linarith

private lemma lemma_3_23_case1_arith (Θ δ' d γ δ₁ δ : ℝ)
    (hδ'_nn : 0 ≤ δ') (hδ'_le : δ' ≤ δ) (hδ'_sq_le : δ' ^ 2 ≤ δ')
    (hΘ_le : Θ ^ 2 ≤ 1 / 4) (hΘ_sq_le : Θ ^ 2 ≤ δ' ^ 2 / 576)
    (hd_neg_le : d ^ (-γ) ≤ 1 / 2) (hδ₁_le : δ₁ ≤ δ' / 5) :
    δ₁ + (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) ≤ δ := by
  have h1Θ_ge : 3 / 4 ≤ 1 - Θ ^ 2 := by linarith
  have h1dg_ge : 1 / 2 ≤ 1 - d ^ (-γ) := by linarith
  have ht1_le : Θ ^ 2 / (1 - Θ ^ 2) ≤ (4 / 3) * Θ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc Θ ^ 2 = (4 / 3 * Θ ^ 2) * (3 / 4) := by ring
      _ ≤ (4 / 3 * Θ ^ 2) * (1 - Θ ^ 2) := mul_le_mul_of_nonneg_left h1Θ_ge (by positivity)
  have ht2_le : 1 / (1 - d ^ (-γ)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hprod : (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) ≤ (8 / 3) * Θ ^ 2 := by
    calc (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ)))
        ≤ ((4 / 3) * Θ ^ 2) * 2 := mul_le_mul ht1_le ht2_le (by positivity) (by positivity)
      _ = (8 / 3) * Θ ^ 2 := by ring
  have h3 : (8 / 3) * Θ ^ 2 ≤ δ' / 200 := by
    have h3a : (8 / 3) * Θ ^ 2 ≤ (8 / 3) * (δ' ^ 2 / 576) :=
      mul_le_mul_of_nonneg_left hΘ_sq_le (by norm_num)
    have h3b : (8 / 3) * (δ' ^ 2 / 576) ≤ (8 / 3) * (δ' / 576) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδ'_sq_le (by norm_num)) (by norm_num)
    have h3c : (8 / 3) * (δ' / 576) = δ' / 216 := by ring
    have h3d : δ' / 216 ≤ δ' / 200 := div_le_div_of_nonneg_left hδ'_nn (by norm_num) (by norm_num)
    linarith [h3a, h3b, h3c, h3d]
  linarith [hδ₁_le, hδ'_le, hprod, h3, hδ'_nn]

theorem lemma_3_23 :
    ∀ ε η : ℝ, 0 < η → η < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ C : ℝ, 0 < C →
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d → ∀ q : ℕ, d + d ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (D : ℝ) (S : Finset (Fin n)),
      IsValidPartition G d η A C D S →
      ∀ B ∈ blocks G S, IsUnicyclicBlock G B →
      ∀ x : Fin n → Fin q, IsFeasible G q B x → PortCovBound G q B x (1 + δ) := by
  intro ε η hη hηε hε δ hδ
  have hε_pos : 0 < ε := by linarith
  let γ : ℝ := ε / 2
  have hγ_pos : 0 < γ := by positivity
  refine ⟨4 / γ + 9, fun A hA C hC => ?_⟩
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h52992_pos : 0 < 52992 / δ' ^ 2 := by positivity
  have h224_pos : 0 < 224 / δ' ^ 2 := by positivity
  let d₀ : ℝ := max 64 (max (Real.exp (2 / C))
    (max ((C / (γ / 8)) ^ (1 / (γ / 8)))
      (max (2 ^ (1 / (ε - η)))
        (max (2 ^ (1 / γ))
          (max ((52992 / δ' ^ 2) ^ (1 / γ))
            (max (16 ^ (1 / ((1 : ℝ) / 2 + ε))) ((224 / δ' ^ 2) ^ (1 / ((1 : ℝ) / 2 + ε)))))))))
  refine ⟨d₀, fun d hd_ge q hq n G D S hS B hB hUni x hx_feas g => ?_⟩
  have hd64 : 64 ≤ d := le_trans (le_max_left _ _) hd_ge
  have hm1 := le_trans (le_max_right _ _) hd_ge
  have hd_exp : Real.exp (2 / C) ≤ d := le_trans (le_max_left _ _) hm1
  have hm2 := le_trans (le_max_right _ _) hm1
  have hd_logpow : (C / (γ / 8)) ^ (1 / (γ / 8)) ≤ d := le_trans (le_max_left _ _) hm2
  have hm3 := le_trans (le_max_right _ _) hm2
  have hd_eta : 2 ^ (1 / (ε - η)) ≤ d := le_trans (le_max_left _ _) hm3
  have hm4 := le_trans (le_max_right _ _) hm3
  have hd_2g : 2 ^ (1 / γ) ≤ d := le_trans (le_max_left _ _) hm4
  have hm5 := le_trans (le_max_right _ _) hm4
  have hd_del : (52992 / δ' ^ 2) ^ (1 / γ) ≤ d := le_trans (le_max_left _ _) hm5
  have hm6 := le_trans (le_max_right _ _) hm5
  have hd_16 : 16 ^ (1 / ((1 : ℝ) / 2 + ε)) ≤ d := le_trans (le_max_left _ _) hm6
  have hd_a224 : (224 / δ' ^ 2) ^ (1 / ((1 : ℝ) / 2 + ε)) ≤ d := le_trans (le_max_right _ _) hm6
  have hd1 : 1 ≤ d := by linarith
  have hd_pos : 0 < d := by linarith
  have hα : 1 < alphaW C d := by
    dsimp only [alphaW]
    have hlog : 2 / C ≤ Real.log d := by
      have := Real.log_le_log (Real.exp_pos _) hd_exp
      rwa [Real.log_exp] at this
    have := mul_le_mul_of_nonneg_left hlog hC.le
    rw [mul_div_cancel₀ _ hC.ne'] at this
    linarith
  have hα_le : alphaW C d ≤ d ^ (γ / 4) := by
    have hp_pos : 0 < γ / 8 := by positivity
    have hd_p : C / (γ / 8) ≤ d ^ (γ / 8) := by
      have h1 : 0 ≤ C / (γ / 8) := by positivity
      calc C / (γ / 8) = ((C / (γ / 8)) ^ (1 / (γ / 8))) ^ (γ / 8) := by
            rw [← Real.rpow_mul h1, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ d ^ (γ / 8) := Real.rpow_le_rpow (by positivity) hd_logpow hp_pos.le
    have := log_le_rpow_of_pos hC hp_pos hd1 hd_p
    dsimp only [alphaW]
    convert this using 2; ring
  let a : ℝ := (q : ℝ) - deltaBar d η
  have ha_ge_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a := by
    have hηε_pos : 0 < ε - η := by linarith
    have hd_diff : 2 ≤ d ^ (ε - η) := by
      calc (2 : ℝ) = (2 ^ (1 / (ε - η))) ^ (ε - η) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hηε_pos.ne', Real.rpow_one]
        _ ≤ d ^ (ε - η) := Real.rpow_le_rpow (by positivity) hd_eta hηε_pos.le
    have hrpow_rel : d ^ ((1 : ℝ) / 2 + η) ≤ d ^ ((1 : ℝ) / 2 + ε) / 2 := by
      have hsplit : d ^ ((1 : ℝ) / 2 + ε) = d ^ ((1 : ℝ) / 2 + η) * d ^ (ε - η) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring
      have hpos1 : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd_pos _
      rw [hsplit]
      nlinarith
    dsimp only [a, deltaBar]
    linarith
  have hd_pow16 : 16 ≤ d ^ ((1 : ℝ) / 2 + ε) := by
    have hexp_pos : 0 < (1 : ℝ) / 2 + ε := by linarith
    calc (16 : ℝ) = (16 ^ (1 / ((1 : ℝ) / 2 + ε))) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
      _ ≤ d ^ ((1 : ℝ) / 2 + ε) := Real.rpow_le_rpow (by positivity) hd_16 hexp_pos.le
  have ha_ge_8 : 8 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have ha_ge_112 : 112 / δ' ^ 2 ≤ a := by
    have hexp_pos : 0 < (1 : ℝ) / 2 + ε := by linarith
    have hd_pow224 : 224 / δ' ^ 2 ≤ d ^ ((1 : ℝ) / 2 + ε) := by
      calc 224 / δ' ^ 2 = ((224 / δ' ^ 2) ^ (1 / ((1 : ℝ) / 2 + ε))) ^ ((1 : ℝ) / 2 + ε) := by
            rw [← Real.rpow_mul h224_pos.le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
        _ ≤ d ^ ((1 : ℝ) / 2 + ε) := Real.rpow_le_rpow (by positivity) hd_a224 hexp_pos.le
    have h_half : 112 / δ' ^ 2 = (224 / δ' ^ 2) / 2 := by ring
    linarith [ha_ge_half, hd_pow224, h_half]
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by
      dsimp only [a, deltaBar] at ha_pos
      have : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd_pos _
      linarith
    exact_mod_cast this
  have : NeZero q := ⟨hq_pos.ne'⟩
  let Θ : ℝ := Real.sqrt (92 * d ^ (-γ))
  have hΘ_nn : 0 ≤ Θ := Real.sqrt_nonneg _
  have hΘ_sq_le : Θ ^ 2 ≤ δ' ^ 2 / 576 := by
    have hpow : 52992 / δ' ^ 2 ≤ d ^ γ := by
      calc 52992 / δ' ^ 2 = ((52992 / δ' ^ 2) ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul h52992_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
        _ ≤ d ^ γ := Real.rpow_le_rpow (by positivity) hd_del hγ_pos.le
    have hneg : 92 * d ^ (-γ) ≤ δ' ^ 2 / 576 := by
      rw [Real.rpow_neg hd_pos.le]
      have hdg_pos : 0 < d ^ γ := Real.rpow_pos_of_pos hd_pos γ
      rw [mul_inv_le_iff₀ hdg_pos]
      have hmul : 52992 ≤ d ^ γ * δ' ^ 2 := by
        calc 52992 = (52992 / δ' ^ 2) * δ' ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hδ'_pos.ne')).symm
          _ ≤ d ^ γ * δ' ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      calc 92 ≤ 52992 / 576 := by norm_num
        _ ≤ (d ^ γ * δ' ^ 2) / 576 := div_le_div_of_nonneg_right hmul (by norm_num)
        _ = (δ' ^ 2 / 576) * d ^ γ := by ring
    rw [Real.sq_sqrt (by positivity)]
    exact hneg
  have hδ'_sq_le1 : δ' ^ 2 ≤ 1 := by
    calc δ' ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hδ'_pos.le hδ'_le1 2
      _ = 1 := by norm_num
  have hδ'_sq_le : δ' ^ 2 ≤ δ' := by
    calc δ' ^ 2 = δ' * δ' := sq δ'
      _ ≤ δ' * 1 := mul_le_mul_of_nonneg_left hδ'_le1 hδ'_pos.le
      _ = δ' := mul_one _
  have hΘ_le_div24 : Θ ≤ δ' / 24 := by
    have h1 : Θ ^ 2 ≤ (δ' / 24) ^ 2 := by
      calc Θ ^ 2 ≤ δ' ^ 2 / 576 := hΘ_sq_le
        _ = (δ' / 24) ^ 2 := by ring
    calc Θ = Real.sqrt (Θ ^ 2) := (Real.sqrt_sq hΘ_nn).symm
      _ ≤ Real.sqrt ((δ' / 24) ^ 2) := Real.sqrt_le_sqrt h1
      _ = δ' / 24 := Real.sqrt_sq (by positivity)
  have hΘ_le : Θ ^ 2 ≤ 1 / 4 := by
    calc Θ ^ 2 ≤ δ' ^ 2 / 576 := hΘ_sq_le
      _ ≤ 1 / 576 := div_le_div_of_nonneg_right hδ'_sq_le1 (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hΘ_le2 : Θ ^ 2 ≤ 1 / 2 := by linarith [hΘ_le]
  have hd_neg_le : d ^ (-γ) ≤ 1 / 2 := by
    have hpow : 2 ≤ d ^ γ := by
      calc (2 : ℝ) = (2 ^ (1 / γ)) ^ γ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
        _ ≤ d ^ γ := Real.rpow_le_rpow (by positivity) hd_2g hγ_pos.le
    rw [Real.rpow_neg hd_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hd_pos γ) (by norm_num)]
    linarith [hpow]
  let δ₁ : ℝ := 4 * Θ + 4 * Θ ^ 2
  have hδ₁_le : δ₁ ≤ δ' / 5 := by
    have h1 : 4 * Θ ≤ δ' / 6 := by linarith [hΘ_le_div24]
    have h2 : 4 * Θ ^ 2 ≤ δ' ^ 2 / 144 := by linarith [hΘ_sq_le]
    dsimp only [δ₁]; linarith [h1, h2, hδ'_sq_le]
  let V := ↥(B : Set (Fin n))
  let H := G.induce (B : Set (Fin n))
  let L : V → Finset (Fin q) := fun v =>
    univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c)
  have hL_eq : ∀ v : V, L v = univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c) := fun _ => rfl
  have hfeas_H : ∃ τ, IsProperOn H L univ τ := by
    rcases hx_feas with ⟨y, hy_prop, hy_eq⟩
    refine ⟨fun v => y v.1, fun v _ => ?_, fun v₁ _ v₂ _ hadj => hy_prop v₁.1 v₂.1 hadj,
      fun v hv => False.elim (hv (mem_univ _))⟩
    rw [hL_eq v, mem_filter]
    refine ⟨mem_univ _, fun u hu hadj => ?_⟩
    rw [← hy_eq u hu]; exact hy_prop u v.1 hadj.symm
  let P : Finset V := univ.filter (fun v : V => v.1 ∈ ports G B)
  have hP_sub : ∀ ρ ∈ P, ρ.1 ∈ ports G B := fun ρ hρ => (mem_filter.mp hρ).2
  have hL_deg : ∀ v : V, (G.degree v.1 : ℝ) ≤ deltaBar d η →
      a ≤ ((L v).card : ℝ) - ((H.neighborFinset v).card : ℝ) := fun v hdeg =>
    lemma_3_23_deg_bound G d η B x L hL_eq hdeg
  let g_cent : V → Fin q → ℝ := fun v c => g v.1 c - nuExp H L (fun τ => g v.1 (τ v))
  have hvar_port : ∀ v : V,
      variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
        (fun σ => g v.1 (σ v.1)) =
      nuExp H L (fun τ => g_cent v (τ v) ^ 2) := by
    intro v
    rw [variance, pin_expect_eq_nuExp G B x hx_feas L hL_eq (fun τ => g v.1 (τ v) ^ 2),
        pin_expect_eq_nuExp G B x hx_feas L hL_eq (fun τ => g v.1 (τ v))]
    dsimp only [g_cent, nuExp]
    have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
    have hcard_eq : (Fintype.card {τ : V → Fin q // IsProperOn H L univ τ} : ℝ) = (zTot H L univ : ℝ) := by
      rw [zTot, Nat.card_eq_fintype_card]
    set Z := (zTot H L univ : ℝ)
    set m := (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, g v.1 (τ.1 v)) / Z
    have hexp : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (g v.1 (τ.1 v) - m) ^ 2 =
        ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, g v.1 (τ.1 v) ^ 2 -
          2 * m * ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, g v.1 (τ.1 v) +
          m ^ 2 * Z := by
      have ht : ∀ τ : {τ : V → Fin q // IsProperOn H L univ τ},
          (g v.1 (τ.1 v) - m) ^ 2 = g v.1 (τ.1 v) ^ 2 - 2 * m * g v.1 (τ.1 v) + m ^ 2 :=
        fun _ => by ring
      simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, hcard_eq]
      ring
    rw [hexp]
    have hm_eq : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, g v.1 (τ.1 v) = m * Z := by
      dsimp only [m]; field_simp [hz_pos.ne']
    rw [hm_eq]
    field_simp [hz_pos.ne']; ring
  have hvar_sum : variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
        (fun σ => ∑ ρ ∈ ports G B, g ρ (σ ρ)) =
      nuExp H L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) := by
    have hsum_port_eq : ∀ σ : Fin n → Fin q,
        (∑ ρ ∈ ports G B, g ρ (σ ρ)) = ∑ v ∈ P, g v.1 (σ v.1) := fun σ => by
      symm
      refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (mem_filter.mp hv).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun ρ hρ => ?_) (fun _ _ => rfl)
      have hρB : ρ ∈ B := (mem_filter.mp hρ).1
      exact ⟨⟨ρ, hρB⟩, mem_filter.mpr ⟨mem_univ _, hρ⟩, rfl⟩
    simp_rw [hsum_port_eq]
    rw [variance,
        pin_expect_eq_nuExp G B x hx_feas L hL_eq (fun τ => (∑ v ∈ P, g v.1 (τ v)) ^ 2),
        pin_expect_eq_nuExp G B x hx_feas L hL_eq (fun τ => ∑ v ∈ P, g v.1 (τ v))]
    have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
    have hcard_eq : (Fintype.card {τ : V → Fin q // IsProperOn H L univ τ} : ℝ) = (zTot H L univ : ℝ) := by
      rw [zTot, Nat.card_eq_fintype_card]
    let μ_map : V → ℝ := fun v => nuExp H L (fun τ => g v.1 (τ v))
    have hE_sum : nuExp H L (fun τ => ∑ v ∈ P, g v.1 (τ v)) = ∑ v ∈ P, μ_map v := by
      dsimp only [nuExp, μ_map]
      rw [sum_comm, ← sum_div]
    have hsub_sum : ∀ τ : V → Fin q, (∑ v ∈ P, g_cent v (τ v)) =
        (∑ v ∈ P, g v.1 (τ v)) - ∑ v ∈ P, μ_map v := fun τ => by
      dsimp only [g_cent, μ_map]; rw [sum_sub_distrib]
    simp_rw [hsub_sum]
    rw [hE_sum]
    dsimp only [nuExp]
    set Z := (zTot H L univ : ℝ)
    set m := ∑ v ∈ P, μ_map v
    have hm_eq : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, ∑ v ∈ P, g v.1 (τ.1 v) = m * Z := by
      have h1 : m = (∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, ∑ v ∈ P, g v.1 (τ.1 v)) / Z := by
        dsimp only [m, μ_map, nuExp]; rw [← sum_div, sum_comm]
      rw [h1]; field_simp [hz_pos.ne']
    have hexp : ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, ((∑ v ∈ P, g v.1 (τ.1 v)) - m) ^ 2 =
        ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (∑ v ∈ P, g v.1 (τ.1 v)) ^ 2 -
          2 * m * ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, (∑ v ∈ P, g v.1 (τ.1 v)) +
          m ^ 2 * Z := by
      have ht : ∀ τ : {τ : V → Fin q // IsProperOn H L univ τ},
          ((∑ v ∈ P, g v.1 (τ.1 v)) - m) ^ 2 =
            (∑ v ∈ P, g v.1 (τ.1 v)) ^ 2 - 2 * m * (∑ v ∈ P, g v.1 (τ.1 v)) + m ^ 2 :=
        fun _ => by ring
      simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, hcard_eq]
      ring
    rw [hexp, hm_eq]
    field_simp [hz_pos.ne']; ring
  have hrhs_eq : ∑ ρ ∈ ports G B, variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
        (fun σ => g ρ (σ ρ)) =
      ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) := by
    symm
    refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun ρ hρ => ?_) (fun v _ => (hvar_port v).symm)
    have hρB : ρ ∈ B := (mem_filter.mp hρ).1
    exact ⟨⟨ρ, hρB⟩, mem_filter.mpr ⟨mem_univ _, hρ⟩, rfl⟩
  rw [hvar_sum, hrhs_eq]
  obtain ⟨T, hT, u₁, u₂, hTH, hne_12, hadj_12, hnT_12, hadj_iff⟩ := unicyclic_tree_plus_edge G B hUni
  let V_cyc : Finset V := (treePath T hT u₁ u₂).support.toFinset
  have hsum_nn : 0 ≤ ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) :=
    sum_nonneg fun _ _ => nuExp_nonneg _ _ fun _ => sq_nonneg _
  by_cases hhub : ∀ z ∈ V_cyc, deltaBar d η < (G.degree z.1 : ℝ)
  · -- Case 1: all cycle vertices are hubs
    let F : (V → Fin q) → ℝ := fun τ => ∑ v ∈ P, g_cent v (τ v)
    have hg_mean0 : ∀ v, nuExp H L (fun τ => g_cent v (τ v)) = 0 := fun v => by
      dsimp only [g_cent, nuExp]
      have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
      have hcard : (Fintype.card {τ : V → Fin q // IsProperOn H L univ τ} : ℝ) =
          (zTot H L univ : ℝ) := by rw [zTot, Nat.card_eq_fintype_card]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard]
      field_simp [hz_pos.ne']; ring
    have hF_mean0 : nuExp H L F = 0 := by
      dsimp only [F, nuExp]; rw [sum_comm]
      have h0 : ∑ v ∈ P, ∑ τ : {τ : V → Fin q // IsProperOn H L univ τ}, g_cent v (τ.1 v) = 0 := by
        refine sum_eq_zero fun v _ => ?_
        have h1 := hg_mean0 v
        have hz_pos : (0 : ℝ) < zTot H L univ := by exact_mod_cast zTot_pos_of_univ H L hfeas_H univ
        dsimp only [nuExp] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right hz_pos.ne'
      rw [h0, zero_div]
    have htv := nuExp_total_variance H L hfeas_H u₁ F
    let V' := ↥{v : V | v ≠ u₁}
    let H' := H.induce {v : V | v ≠ u₁}
    let L_c : Fin q → V' → Finset (Fin q) := fun c v => if H.Adj u₁ v.1 then (L v.1).erase c else L v.1
    let extend : Fin q → (V' → Fin q) → V → Fin q := fun c τ' v => if hv : v = u₁ then c else τ' ⟨v, hv⟩
    let p₀ := piSub H L univ u₁
    let condF : Fin q → ℝ := fun c =>
      if 0 < zCard H L univ u₁ c then nuExp H' (L_c c) (fun τ' => F (extend c τ')) else 0
    let condG : V → Fin q → ℝ := fun ρ c =>
      if 0 < zCard H L univ u₁ c then nuExp H' (L_c c) (fun τ' => g_cent ρ (extend c τ' ρ)) else 0
    have hu1_cyc : u₁ ∈ (treePath T hT u₁ u₂).support := (treePath T hT u₁ u₂).start_mem_support
    have ht1 := lemma_3_23_term1 G hd1 (by linarith [hη]) (by dsimp [γ]; ring) hγ_pos hα hα_le
      (by linarith [hA] : 4 / γ + 10 ≤ A + 1) hS hB hUni T hT hTH hadj_12 hadj_iff hu1_cyc L hfeas_H
      ha_pos ha_ge_half ha_ge_8 hL_deg le_rfl hΘ_le P hP_sub g_cent
    have ht1_clean : (∑ c : Fin q, p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condF c) ^ 2)) ≤
        (1 + δ₁) * ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) := by
      have h1δ_nn : 0 ≤ 1 + δ₁ := by positivity
      have h_single : ∀ v ∈ P, ∑ c : Fin q, p₀ c *
            nuExp H' (L_c c) (fun τ' => (g_cent v (extend c τ' v) - condG v c) ^ 2) ≤
          nuExp H L (fun τ => g_cent v (τ v) ^ 2) := fun v _ => by
        have htv_v := nuExp_total_variance H L hfeas_H u₁ (fun τ => g_cent v (τ v))
        have hnn2 : 0 ≤ ∑ c : Fin q, p₀ c * (condG v c - nuExp H L (fun τ => g_cent v (τ v))) ^ 2 :=
          sum_nonneg fun c _ => mul_nonneg (piSub_nonneg H L univ u₁ c) (sq_nonneg _)
        have hvar_eq : nuExp H L (fun τ => (g_cent v (τ v) - nuExp H L (fun τ' => g_cent v (τ' v))) ^ 2) =
            nuExp H L (fun τ => g_cent v (τ v) ^ 2) := by rw [hg_mean0 v]; simp
        have h2 := htv_v.2.2
        rw [hvar_eq] at h2
        calc ∑ c : Fin q, p₀ c *
              nuExp H' (L_c c) (fun τ' => (g_cent v (extend c τ' v) - condG v c) ^ 2)
            ≤ (∑ c : Fin q, p₀ c *
                nuExp H' (L_c c) (fun τ' => (g_cent v (extend c τ' v) - condG v c) ^ 2)) +
                ∑ c : Fin q, p₀ c * (condG v c - nuExp H L (fun τ => g_cent v (τ v))) ^ 2 :=
              le_add_of_nonneg_right hnn2
          _ = nuExp H L (fun τ => g_cent v (τ v) ^ 2) := h2.symm
      exact le_trans ht1 (mul_le_mul_of_nonneg_left (sum_le_sum h_single) h1δ_nn)
    have ht2 := lemma_3_23_case1 G (by linarith [hd64] : 2 ≤ d) (by linarith [hη]) (by dsimp [γ]; ring)
      hγ_pos hα hα_le (by linarith [hA] : 4 / γ + 10 ≤ A + 1) hS hB T hT hTH hadj_iff hhub L hfeas_H
      ha_pos ha_ge_half ha_ge_8 hL_deg hΘ_le2 P hP_sub (fun v c => g v.1 c)
    have hcondF_sum : ∀ c, condF c = ∑ ρ ∈ P, condG ρ c := fun c => by
      dsimp only [condF, condG, F]
      by_cases hzc : 0 < zCard H L univ u₁ c
      · rw [if_pos hzc]
        simp_rw [if_pos hzc]
        dsimp only [nuExp]
        rw [sum_comm, ← sum_div]
      · rw [if_neg hzc]; simp_rw [if_neg hzc, sum_const_zero]
    have ht2_eq : (∑ c : Fin q, p₀ c * (condF c - nuExp H L F) ^ 2) =
        nuExp H L (fun τ => (∑ ρ ∈ P, condG ρ (τ u₁)) ^ 2) := by
      rw [hF_mean0]
      simp_rw [sub_zero, hcondF_sum]
      let eSig : {τ : V → Fin q // IsProperOn H L univ τ} ≃
          Σ c : Fin q, {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c} :=
        { toFun := fun ⟨τ, hτ⟩ => ⟨τ u₁, ⟨τ, hτ, rfl⟩⟩
          invFun := fun ⟨_, ⟨τ, hτ, _⟩⟩ => ⟨τ, hτ⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨c, ⟨τ, hτ, hc⟩⟩ => by subst hc; rfl }
      dsimp only [nuExp, p₀, piSub]
      rw [Fintype.sum_equiv eSig (fun τ => (∑ ρ ∈ P, condG ρ (τ.1 u₁)) ^ 2)
        (fun x => (∑ ρ ∈ P, condG ρ (x.2.1 u₁)) ^ 2) (fun _ => rfl),
        Fintype.sum_sigma, sum_div]
      refine sum_congr rfl fun c _ => ?_
      have ht : ∀ τ : {τ : V → Fin q // IsProperOn H L univ τ ∧ τ u₁ = c},
          (∑ ρ ∈ P, condG ρ (τ.1 u₁)) ^ 2 = (∑ ρ ∈ P, condG ρ c) ^ 2 := fun τ => by rw [τ.2.2]
      simp_rw [ht, sum_const, card_univ, nsmul_eq_mul, zCard, Nat.card_eq_fintype_card]
      ring
    have hcoeff_c1 := lemma_3_23_case1_arith Θ δ' d γ δ₁ δ hδ'_pos.le hδ'_le hδ'_sq_le hΘ_le hΘ_sq_le hd_neg_le hδ₁_le
    calc nuExp H L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2)
        = nuExp H L (fun τ => (F τ - nuExp H L F) ^ 2) := by simp only [F, hF_mean0, sub_zero]
      _ = (∑ c : Fin q, p₀ c * nuExp H' (L_c c) (fun τ' => (F (extend c τ') - condF c) ^ 2)) +
            ∑ c : Fin q, p₀ c * (condF c - nuExp H L F) ^ 2 := htv.2.2
      _ ≤ (1 + δ₁) * ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) +
            (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))) *
              ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) := by
          rw [ht2_eq]; exact add_le_add ht1_clean ht2
      _ = (1 + (δ₁ + (Θ ^ 2 / (1 - Θ ^ 2)) * (1 / (1 - d ^ (-γ))))) *
            ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) := by ring
      _ ≤ (1 + δ) * ∑ v ∈ P, nuExp H L (fun τ => g_cent v (τ v) ^ 2) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hcoeff_c1) hsum_nn
  · -- Case 2: there exists a non-hub cycle vertex u₀
    push Not at hhub
    rcases hhub with ⟨u₀, hu₀_cyc, hdeg_u0⟩
    have hu₀_supp : u₀ ∈ (treePath T hT u₁ u₂).support := List.mem_toFinset.mp hu₀_cyc
    have hc2 := lemma_3_23_case2 G hd1 (by linarith [hη]) (by dsimp [γ]; ring) hγ_pos hα hα_le
      (by linarith [hA] : 4 / γ + 10 ≤ A + 1) hS hB hUni T hT hTH hne_12 hadj_12 hnT_12 hadj_iff
      hu₀_supp hdeg_u0 L hfeas_H ha_pos ha_ge_half ha_ge_8 hL_deg le_rfl hΘ_le P hP_sub (fun v c => g v.1 c)
    have hcoeff_c2 := lemma_3_23_case2_arith Θ δ' a δ₁ δ hδ'_pos hδ'_le hδ'_sq_le
      ha_pos ha_ge_8 ha_ge_112 hΘ_nn hΘ_le hΘ_sq_le (by positivity) hδ₁_le hδ'_le1
    exact le_trans hc2 (mul_le_mul_of_nonneg_right hcoeff_c2 hsum_nn)

end GnpColoring

theorem solution :
    ∀ ε η : ℝ, 0 < η → η < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ C : ℝ, 0 < C →
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d → ∀ q : ℕ, d + d ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (D : ℝ) (S : Finset (Fin n)),
      GnpColoring.IsValidPartition G d η A C D S →
      ∀ B ∈ GnpColoring.blocks G S, GnpColoring.IsUnicyclicBlock G B →
      ∀ x : Fin n → Fin q, GnpColoring.IsFeasible G q B x → GnpColoring.PortCovBound G q B x (1 + δ) :=
  GnpColoring.lemma_3_23
