-- Prove2me | solution 1 for GnpColoring.lemma_3_18
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T10:52:01.146042+00:00
-- url     : https://prove2.me/submissions/242da5ad-471f-4edc-ad58-d8d5476bfe80

import Mathlib
import Definitions.hex_64.hex_82.Def_GnpColoring_IsTreeBlock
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

-- Step 9: Bridge from tree MRF to GnpColoring.lemma_3_18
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
    (B : Finset (Fin n)) (u v : ↥(B : Set (Fin n))) : ℝ :=
  if (G.degree u.1 : ℝ) ≤ deltaBar d η then
    (if (G.degree v.1 : ℝ) ≤ deltaBar d η then d ^ γ else d ^ (-(1 : ℝ) / 2))
  else (d ^ γ * (G.degree u.1 : ℝ)) ^ (-(1 : ℝ) / 2)

private lemma edgeK_pos {n : ℕ} (G : SimpleGraph (Fin n)) {d η γ : ℝ} (hd : 0 < d)
    (B : Finset (Fin n)) (u v : ↥(B : Set (Fin n))) :
    0 < edgeK G d η γ B u v := by
  dsimp only [edgeK]
  split_ifs with hu hv
  · exact Real.rpow_pos_of_pos hd _
  · exact Real.rpow_pos_of_pos hd _
  · have hΔ : 0 < deltaBar d η := by
      dsimp only [deltaBar]; have := Real.rpow_pos_of_pos hd ((1 : ℝ) / 2 + η); linarith
    have hdeg : (0 : ℝ) < G.degree u.1 := by linarith [not_le.mp hu]
    exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hd _) hdeg) _

private noncomputable def walkK {n : ℕ} (G : SimpleGraph (Fin n)) (d η γ : ℝ)
    (B : Finset (Fin n)) :
    ∀ {u w : ↥(B : Set (Fin n))}, (G.induce (B : Set (Fin n))).Walk u w → ℝ
  | _, _, SimpleGraph.Walk.nil => 1
  | _, _, SimpleGraph.Walk.cons (u := u) (v := v) _ p' => edgeK G d η γ B u v * walkK G d η γ B p'

private lemma walkK_pos {n : ℕ} (G : SimpleGraph (Fin n)) {d η γ : ℝ} (hd : 0 < d)
    (B : Finset (Fin n)) {u w : ↥(B : Set (Fin n))}
    (p : (G.induce (B : Set (Fin n))).Walk u w) : 0 < walkK G d η γ B p := by
  induction p with
  | nil => simp [walkK]
  | @cons u v w _ p' ih => exact mul_pos (edgeK_pos G hd B u v) ih

private lemma walkK_ge_one_of_breakpoint {n : ℕ} (G : SimpleGraph (Fin n))
    {d η A C D γ : ℝ} {S : Finset (Fin n)} (hd : 1 ≤ d) (_hη : 0 < η)
    (hα : 1 < alphaW C d) (hα_le : alphaW C d ≤ d ^ (γ / 4))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hA_ge : 4 / γ + 10 ≤ A + 1)
    (hS : IsValidPartition G d η A C D S)
    {B : Finset (Fin n)} (hB : B ∈ blocks G S)
    {u ρ : ↥(B : Set (Fin n))} (hρ : ρ.1 ∈ ports G B)
    (p : (G.induce (B : Set (Fin n))).Walk u ρ) (hp : p.IsPath) :
    1 ≤ walkK G d η γ B p := by
  have hd_pos : 0 < d := by linarith
  have hA_gt1 : 1 < A := by
    have : 0 < 4 / γ := by positivity
    linarith
  -- Obtain s ∈ S adjacent to ρ.1 with s ∉ B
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
  have hρ_not_hub : (G.degree ρ.1 : ℝ) ≤ deltaBar d η :=
    port_not_hub G hd_pos hα hA_gt1 hS hB hρ
  have hs_not_hub : (G.degree s : ℝ) ≤ deltaBar d η := by
    by_contra hgt
    have hbp := isRBreakpoint_of_mem_S G hS hsS 0 s SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil (by simp)
    simp only [SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at hbp
    have hW := vertexWeight_hub_ge G d η A C hd_pos hα (by linarith) (lt_of_not_ge hgt)
    have h1 : 1 ≤ alphaW C d ^ A := Real.one_le_rpow hα.le (by linarith)
    linarith
  -- Map p.reverse to a G.Walk ρ.1 u.1, prepend s -> ρ.1
  let pG_rev : G.Walk ρ.1 u.1 := p.reverse.map (SimpleGraph.Embedding.induce (B : Set (Fin n))).toHom
  let P : G.Walk s u.1 := SimpleGraph.Walk.cons hadj_ρs.symm pG_rev
  have hp_rev_path : p.reverse.IsPath := hp.reverse
  have hmap_supp : pG_rev.support = p.reverse.support.map Subtype.val := by
    exact SimpleGraph.Walk.support_map _ _
  have hpG_path : pG_rev.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hmap_supp]
    exact hp_rev_path.support_nodup.map Subtype.val_injective
  have hP_path : P.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hpG_path, fun hmem => ?_⟩
    rw [hmap_supp, List.mem_map] at hmem
    rcases hmem with ⟨x, _, hxs⟩
    exact hsB (hxs ▸ x.2)
  have hbp := isRBreakpoint_of_mem_S G hS hsS P.length u.1 P hP_path le_rfl
  -- Count hubs on p.support
  let isHub : ↥(B : Set (Fin n)) → Prop := fun v => deltaBar d η < (G.degree v.1 : ℝ)
  let H_set : Finset ↥(B : Set (Fin n)) := p.support.toFinset.filter isHub
  let h : ℕ := H_set.card
  let m : ℕ := p.length
  by_cases hh0 : h = 0
  · -- No hubs on p: every step has edgeK = d ^ γ ≥ 1
    have hno_hub : ∀ v ∈ p.support, (G.degree v.1 : ℝ) ≤ deltaBar d η := fun v hv => by
      by_contra hgt
      have hv_mem : v ∈ H_set := mem_filter.mpr ⟨List.mem_toFinset.mpr hv, lt_of_not_ge hgt⟩
      have hpos : 0 < h := card_pos.mpr ⟨v, hv_mem⟩
      omega
    have hwalk_ge : ∀ {a b : ↥(B : Set (Fin n))} (q : (G.induce (B : Set (Fin n))).Walk a b),
        (∀ v ∈ q.support, (G.degree v.1 : ℝ) ≤ deltaBar d η) → 1 ≤ walkK G d η γ B q := by
      intro a b q hq
      induction q with
      | nil => simp [walkK]
      | @cons x y z _ q' ih =>
        dsimp only [walkK]
        have hx : (G.degree x.1 : ℝ) ≤ deltaBar d η := hq x (SimpleGraph.Walk.start_mem_support _)
        have hy : (G.degree y.1 : ℝ) ≤ deltaBar d η := hq y (by simp [SimpleGraph.Walk.support_cons, q'.start_mem_support])
        have hK : 1 ≤ edgeK G d η γ B x y := by
          dsimp only [edgeK]; rw [if_pos hx, if_pos hy]
          exact Real.one_le_rpow hd hγ_pos.le
        have ih' := ih (fun v hv => hq v (by simp [SimpleGraph.Walk.support_cons, hv]))
        exact one_le_mul_of_one_le_of_one_le hK ih'
    exact hwalk_ge p hno_hub
  · -- At least 1 hub on p
    have hh_pos : 0 < h := Nat.pos_of_ne_zero hh0
    -- Every hub in p.support is strictly before ρ, so m ≥ 1 (in fact (A + 1)*h ≤ m + 2)
    have hprod_P : (P.support.map (vertexWeight G d η A C)).prod =
        vertexWeight G d η A C s * ∏ v ∈ p.support.toFinset, vertexWeight G d η A C v.1 := by
      have hp_rev_nd : p.reverse.support.Nodup := hp_rev_path.support_nodup
      have hmap_P : P.support.map (vertexWeight G d η A C) =
          vertexWeight G d η A C s :: (p.reverse.support.map (fun v => vertexWeight G d η A C v.1)) := by
        dsimp only [P]
        rw [SimpleGraph.Walk.support_cons, List.map_cons, hmap_supp, List.map_map]
        rfl
      rw [hmap_P, List.prod_cons]
      congr 1
      have hto : p.reverse.support.toFinset = p.support.toFinset := by
        ext v; simp [SimpleGraph.Walk.support_reverse]
      rw [← hto]
      exact (List.prod_toFinset _ hp_rev_nd).symm
    -- Split ∏ v ∈ p.support.toFinset into H_set and non-hubs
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
    have hW_non : ∏ v ∈ p.support.toFinset \ H_set, vertexWeight G d η A C v.1 =
        (alphaW C d) ^ (-(m + 1 - h : ℝ)) := by
      have ht : ∀ v ∈ p.support.toFinset \ H_set, vertexWeight G d η A C v.1 = (alphaW C d)⁻¹ := by
        intro v hv
        rw [mem_sdiff, mem_filter] at hv
        have hnot : (G.degree v.1 : ℝ) ≤ deltaBar d η := by
          by_contra hgt; exact hv.2 ⟨hv.1, lt_of_not_ge hgt⟩
        dsimp only [vertexWeight]; rw [if_pos hnot]
      rw [prod_congr rfl ht, prod_const, hnon_card, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hα_pos.le]
      congr 1; push_cast [hH_le_len]; rfl
    have hW_hub : ∏ v ∈ H_set, vertexWeight G d η A C v.1 =
        (alphaW C d) ^ (A * (h : ℝ)) * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) := by
      have ht : ∀ v ∈ H_set, vertexWeight G d η A C v.1 =
          alphaW C d ^ A * ((G.degree v.1 : ℝ) / d) := fun v hv => by
        have hgt : deltaBar d η < (G.degree v.1 : ℝ) := (mem_filter.mp hv).2
        dsimp only [vertexWeight]; rw [if_neg (not_le.mpr hgt)]; ring
      rw [prod_congr rfl ht, prod_mul_distrib, prod_const, ← Real.rpow_natCast,
        ← Real.rpow_mul hα_pos.le]
    have hdeg_gt1 : ∀ v ∈ H_set, 1 < (G.degree v.1 : ℝ) / d := fun v hv => by
      have hgt : deltaBar d η < (G.degree v.1 : ℝ) := (mem_filter.mp hv).2
      have hΔ : d < deltaBar d η := by
        dsimp only [deltaBar]; have := Real.rpow_pos_of_pos hd_pos ((1 : ℝ) / 2 + η); linarith
      exact (one_lt_div hd_pos).mpr (lt_trans hΔ hgt)
    have hprod_deg_ge1 : 1 ≤ ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) :=
      Finset.one_le_prod fun v hv => (hdeg_gt1 v hv).le
    have hbp_eq : (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) *
        ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) ≤ 1 := by
      have h1 : (P.support.map (vertexWeight G d η A C)).prod =
          (alphaW C d) ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) *
          ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) := by
        rw [hprod_P, ← Finset.prod_sdiff hH_sub, hWs, hW_non, hW_hub]
        have h2 : (alphaW C d)⁻¹ * ((alphaW C d) ^ (-(m + 1 - h : ℝ)) *
            ((alphaW C d) ^ (A * (h : ℝ)) * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d))) =
            ((alphaW C d) ^ (-1 : ℝ) * (alphaW C d) ^ (-(m + 1 - h : ℝ)) * (alphaW C d) ^ (A * (h : ℝ))) *
            ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) := by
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
    have hprod_deg_le : ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) ≤ alphaW C d ^ ((m : ℝ) + 2) := by
      have hA_nn : 0 ≤ A := by
        have : 0 < 4 / γ + 10 := by positivity
        linarith
      have h1_le_Ah : 1 ≤ alphaW C d ^ (A * (h : ℝ)) :=
        Real.one_le_rpow hα.le (mul_nonneg hA_nn (Nat.cast_nonneg _))
      have h1 : alphaW C d ^ (-(m + 2 : ℝ)) * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) ≤ 1 := by
        have hle_exp : -(m + 2 : ℝ) ≤ -(m + 2 - h : ℝ) + A * (h : ℝ) := by
          have : 0 ≤ (h : ℝ) + A * (h : ℝ) := add_nonneg (Nat.cast_nonneg _) (mul_nonneg hA_nn (Nat.cast_nonneg _))
          linarith
        have hpow_le : alphaW C d ^ (-(m + 2 : ℝ)) ≤ alphaW C d ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hα.le hle_exp
        calc alphaW C d ^ (-(m + 2 : ℝ)) * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)
            ≤ alphaW C d ^ (-(m + 2 - h : ℝ) + A * (h : ℝ)) * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) :=
              mul_le_mul_of_nonneg_right hpow_le (by linarith)
          _ ≤ 1 := hbp_eq
      rw [Real.rpow_neg hα_pos.le] at h1
      have hpow_pos : 0 < alphaW C d ^ ((m : ℝ) + 2) := Real.rpow_pos_of_pos hα_pos _
      calc ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)
          = alphaW C d ^ ((m : ℝ) + 2) * ((alphaW C d ^ ((m : ℝ) + 2))⁻¹ * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) := by
              field_simp [hpow_pos.ne']
        _ ≤ alphaW C d ^ ((m : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left h1 hpow_pos.le
        _ = alphaW C d ^ ((m : ℝ) + 2) := mul_one _
    let pen₁ : ↥(B : Set (Fin n)) → ℝ := fun v => if v ∈ H_set then d ^ (-γ - 1 / 2 : ℝ) else 1
    let pen₂ : ↥(B : Set (Fin n)) → ℝ := fun v =>
      if v ∈ H_set then d ^ (-(3 : ℝ) * γ / 2) * (G.degree v.1 : ℝ) ^ (-(1 : ℝ) / 2) else 1
    have hpen₁_pos : ∀ v, 0 < pen₁ v := fun v => by
      dsimp only [pen₁]; split_ifs; exact Real.rpow_pos_of_pos hd_pos _; exact one_pos
    have hpen₂_pos : ∀ v, 0 < pen₂ v := fun v => by
      dsimp only [pen₂]; split_ifs with hv
      · have hdeg : (0 : ℝ) < G.degree v.1 := by
          have hgt := (mem_filter.mp hv).2
          have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
          linarith
        exact mul_pos (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hdeg _)
      · exact one_pos
    have hpen₁_le1 : ∀ v, pen₁ v ≤ 1 := fun v => by
      dsimp only [pen₁]; split_ifs
      · exact Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)
      · exact le_rfl
    have hwalk_lb : ∀ {a b : ↥(B : Set (Fin n))} (q : (G.induce (B : Set (Fin n))).Walk a b),
        q.IsPath → q.support.toFinset ⊆ p.support.toFinset →
        d ^ (γ * (q.length : ℝ)) *
          (∏ v ∈ q.support.toFinset, pen₁ v) * (∏ v ∈ q.support.toFinset, pen₂ v) ≤
          walkK G d η γ B q * pen₁ a * pen₂ b := by
      intro a b q hq hq_sub
      induction q with
      | @nil a0 =>
        simp [walkK]
      | @cons x y z hadj_xy q' ih =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq
        have hq'_sub : q'.support.toFinset ⊆ p.support.toFinset := fun v hv =>
          hq_sub (List.mem_toFinset.mpr (by simp [SimpleGraph.Walk.support_cons, List.mem_toFinset.mp hv]))
        have ih' := ih hq.1 hq'_sub
        have hx_notin : x ∉ q'.support.toFinset := fun h => hq.2 (List.mem_toFinset.mp h)
        have hto : (SimpleGraph.Walk.cons hadj_xy q').support.toFinset = insert x q'.support.toFinset := by
          ext v; simp [SimpleGraph.Walk.support_cons]
        have hlen : ((SimpleGraph.Walk.cons hadj_xy q').length : ℝ) = (q'.length : ℝ) + 1 := by
          simp
        rw [hto, prod_insert hx_notin, prod_insert hx_notin, hlen, mul_add, mul_one,
          Real.rpow_add hd_pos, walkK]
        have hstep : d ^ γ * pen₂ x * pen₁ y ≤ edgeK G d η γ B x y := by
          have hx_iff : x ∈ H_set ↔ ¬ (G.degree x.1 : ℝ) ≤ deltaBar d η := by
            have hx_in : x ∈ p.support.toFinset := hq_sub (by simp)
            simp only [H_set, mem_filter, isHub, not_le]
            exact ⟨fun h => h.2, fun h => ⟨hx_in, h⟩⟩
          have hy_iff : y ∈ H_set ↔ ¬ (G.degree y.1 : ℝ) ≤ deltaBar d η := by
            have hy_in : y ∈ p.support.toFinset := hq'_sub (by simp [q'.start_mem_support])
            simp only [H_set, mem_filter, isHub, not_le]
            exact ⟨fun h => h.2, fun h => ⟨hy_in, h⟩⟩
          dsimp only [pen₂, pen₁, edgeK]
          by_cases hx : (G.degree x.1 : ℝ) ≤ deltaBar d η <;> by_cases hy : (G.degree y.1 : ℝ) ≤ deltaBar d η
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
            have hdeg_pos : (0 : ℝ) < G.degree x.1 := by
              have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
              linarith [not_le.mp hx]
            rw [Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le hdeg_pos.le,
              ← Real.rpow_mul hd_pos.le, ← mul_assoc, ← Real.rpow_add hd_pos]
            have hexp : γ + -(3 : ℝ) * γ / 2 = γ * (-(1 : ℝ) / 2) := by ring
            rw [hexp]
          · have hx' : x ∈ H_set := hx_iff.mpr hx
            have hy' : y ∈ H_set := hy_iff.mpr hy
            rw [if_pos hx', if_pos hy', if_neg hx]
            have hdeg_pos : (0 : ℝ) < G.degree x.1 := by
              have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
              linarith [not_le.mp hx]
            have hpen_le : d ^ (-γ - 1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)
            calc d ^ γ * (d ^ (-(3 : ℝ) * γ / 2) * (G.degree x.1 : ℝ) ^ (-(1 : ℝ) / 2)) * d ^ (-γ - 1 / 2 : ℝ)
                ≤ d ^ γ * (d ^ (-(3 : ℝ) * γ / 2) * (G.degree x.1 : ℝ) ^ (-(1 : ℝ) / 2)) * 1 :=
                    mul_le_mul_of_nonneg_left hpen_le (by positivity)
              _ = (d ^ γ * (G.degree x.1 : ℝ)) ^ (-(1 : ℝ) / 2) := by
                    rw [mul_one, Real.mul_rpow (Real.rpow_pos_of_pos hd_pos _).le hdeg_pos.le,
                      ← Real.rpow_mul hd_pos.le, ← mul_assoc, ← Real.rpow_add hd_pos]
                    have hexp : γ + -(3 : ℝ) * γ / 2 = γ * (-(1 : ℝ) / 2) := by ring
                    rw [hexp]
        calc (d ^ (γ * (q'.length : ℝ)) * d ^ γ) * (pen₁ x * ∏ v ∈ q'.support.toFinset, pen₁ v) *
              (pen₂ x * ∏ v ∈ q'.support.toFinset, pen₂ v)
            = (d ^ (γ * (q'.length : ℝ)) * (∏ v ∈ q'.support.toFinset, pen₁ v) *
                (∏ v ∈ q'.support.toFinset, pen₂ v)) * (d ^ γ * pen₂ x) * pen₁ x := by ring
          _ ≤ (walkK G d η γ B q' * pen₁ y * pen₂ z) * (d ^ γ * pen₂ x) * pen₁ x := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ih' (mul_nonneg (Real.rpow_pos_of_pos hd_pos _).le (hpen₂_pos x).le))
                  (hpen₁_pos x).le
          _ = walkK G d η γ B q' * (d ^ γ * pen₂ x * pen₁ y) * pen₁ x * pen₂ z := by ring
          _ ≤ walkK G d η γ B q' * edgeK G d η γ B x y * pen₁ x * pen₂ z := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hstep (walkK_pos G hd_pos B q').le)
                  (hpen₁_pos x).le) (hpen₂_pos z).le
          _ = edgeK G d η γ B x y * walkK G d η γ B q' * pen₁ x * pen₂ z := by ring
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
          (∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) ^ (-(1 : ℝ) / 2) := by
      rw [← Finset.prod_sdiff hH_sub]
      have hnon2 : ∏ v ∈ p.support.toFinset \ H_set, pen₂ v = 1 :=
        prod_eq_one fun v hv => by simp [pen₂, (mem_sdiff.mp hv).2]
      have hhub2 : ∏ v ∈ H_set, pen₂ v =
          d ^ ((-(3 : ℝ) * γ / 2) * (h : ℝ)) *
            (∏ v ∈ H_set, (G.degree v.1 : ℝ)) ^ (-(1 : ℝ) / 2) := by
        have ht : ∀ v ∈ H_set, pen₂ v =
            d ^ (-(3 : ℝ) * γ / 2) * (G.degree v.1 : ℝ) ^ (-(1 : ℝ) / 2) :=
          fun v hv => by simp [pen₂, hv]
        rw [prod_congr rfl ht, prod_mul_distrib, prod_const, ← Real.rpow_natCast,
          ← Real.rpow_mul hd_pos.le]
        congr 1
        rw [Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
      have hdeg_split : (∏ v ∈ H_set, (G.degree v.1 : ℝ)) =
          d ^ (h : ℝ) * ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) := by
        have ht : ∀ v ∈ H_set, (G.degree v.1 : ℝ) = d * ((G.degree v.1 : ℝ) / d) :=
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
    have hα_bd : (∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) ^ (-(1 : ℝ) / 2) ≥
        d ^ (-(γ / 4 : ℝ) * (m : ℝ)) := by
      have hpow_le : ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d) ≤ d ^ ((γ / 4) * ((m : ℝ) + 2)) := by
        calc ∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)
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
          (∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (le_trans hpow_le hpow_le2) (by norm_num)
      rw [← Real.rpow_mul hd_pos.le] at hinv
      calc d ^ (-(γ / 4 : ℝ) * (m : ℝ))
          = d ^ ((γ / 2) * (m : ℝ) * (-(1 : ℝ) / 2)) := by congr 1; ring
        _ ≤ (∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) ^ (-(1 : ℝ) / 2) := hinv
    have hRHS_le : walkK G d η γ B p * pen₁ u * pen₂ ρ ≤ walkK G d η γ B p := by
      rw [hpen₂_ρ, mul_one]
      exact mul_le_of_le_one_right (walkK_pos G hd_pos B p).le (hpen₁_le1 u)
    have hLHS_ge1 : 1 ≤ d ^ (γ * (m : ℝ)) * (∏ v ∈ p.support.toFinset, pen₁ v) *
        (∏ v ∈ p.support.toFinset, pen₂ v) := by
      rw [hpen₁_split, hpen₂_split]
      have hmul1 : d ^ (γ * (m : ℝ) + (-γ - 1 / 2 : ℝ) * (h : ℝ) +
              (-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ) - (γ / 4 : ℝ) * (m : ℝ)) ≤
            d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) *
                (∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) ^ (-(1 : ℝ) / 2)) := by
        have hmul0 : d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) * d ^ (-(γ / 4 : ℝ) * (m : ℝ))) ≤
            d ^ (γ * (m : ℝ)) * d ^ ((-γ - 1 / 2 : ℝ) * (h : ℝ)) *
              (d ^ ((-(3 : ℝ) * γ / 2 - 1 / 2) * (h : ℝ)) *
                (∏ v ∈ H_set, ((G.degree v.1 : ℝ) / d)) ^ (-(1 : ℝ) / 2)) := by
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

private lemma properColoringDist_pos_iff318 {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 < MarkovMixing.properColoringDist G q x ↔ MarkovMixing.IsProperColoring G x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have hcard : 0 < Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} :=
        Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩
      positivity
  · exact ⟨fun hlt => by linarith, fun hx => False.elim (h hx)⟩

private lemma pin_expect_eq_nuExp {n q : ℕ} [NeZero q] (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (x : Fin n → Fin q) (hx : IsFeasible G q B x)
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
  have hL : expect (SpinGirth5.pin μ (univ \ B) x) (fun σ => H (fun v => σ v.1)) =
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

private lemma lemma_3_18_deg_bound {n q : ℕ} (G : SimpleGraph (Fin n)) (d η : ℝ)
    (B : Finset (Fin n)) (x : Fin n → Fin q)
    (L : ↥(B : Set (Fin n)) → Finset (Fin q))
    (hL_eq : ∀ v : ↥(B : Set (Fin n)),
      L v = univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c))
    {u v : ↥(B : Set (Fin n))} (hdeg : (G.degree u.1 : ℝ) ≤ deltaBar d η) :
    (q : ℝ) - deltaBar d η ≤
      ((L u).card : ℝ) - ((((G.induce (B : Set (Fin n))).neighborFinset u).erase v).card : ℝ) := by
  let T := G.induce (B : Set (Fin n))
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
  have hch_le : ((T.neighborFinset u).erase v).card ≤ N_int.card := by
    have hle1 : ((T.neighborFinset u).erase v).card ≤ (T.neighborFinset u).card := card_erase_le
    have hle2 : (T.neighborFinset u).card ≤ N_int.card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
      rw [mem_coe, SimpleGraph.mem_neighborFinset] at hw
      exact mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset ..).mpr hw, w.2⟩
    exact le_trans hle1 hle2
  have hch_r : (((T.neighborFinset u).erase v).card : ℝ) ≤ N_int.card := by exact_mod_cast hch_le
  have hdeg_r : (N_ext.card : ℝ) + (N_int.card : ℝ) = (G.degree u.1 : ℝ) := by exact_mod_cast hdeg_split
  linarith

private lemma lemma_3_18_lam_step {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (hT : (G.induce (B : Set (Fin n))).IsTree)
    (d η γ ε a : ℝ) (hd1 : 1 ≤ d) (hη_le : η ≤ 1 / 2) (hε : ε = 2 * γ) (hγ_pos : 0 < γ)
    (ha_half : d ^ ((1 : ℝ) / 2 + ε) / 2 ≤ a) (ha_ge_8 : 8 ≤ a)
    (r : ↥(B : Set (Fin n))) (P : Finset ↥(B : Set (Fin n)))
    (M : ↥(B : Set (Fin n)) → ℝ)
    (hM_eq : ∀ v, M v = if (G.degree v.1 : ℝ) ≤ deltaBar d η then a⁻¹ else 1)
    (hM_nn : ∀ v, 0 ≤ M v)
    (lam : ↥(B : Set (Fin n)) → ℝ)
    (hlam_ge : ∀ v, 1 ≤ lam v)
    (hlam_eq : ∀ u : ↥(B : Set (Fin n)), ∀ h : (P.filter (fun ρ => ρ ∈ descTree _ hT r u)).Nonempty,
      lam u = ((P.filter (fun ρ => ρ ∈ descTree _ hT r u)).image
        (fun ρ => walkK G d η γ B (treePath _ hT u ρ))).min' (h.image _))
    (u : ↥(B : Set (Fin n))) :
    ∑ c ∈ (childSet _ hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree _ hT r c),
      (lam u * edgeTheta M u c / lam c) ^ 2 ≤ (Real.sqrt (92 * d ^ (-γ))) ^ 2 := by
  have hd_pos : 0 < d := by linarith
  have ha_pos : 0 < a := by linarith
  let T := G.induce (B : Set (Fin n))
  let ch' := (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c)
  have hterm_K : ∀ c ∈ ch', (lam u * edgeTheta M u c / lam c) ^ 2 ≤
      (edgeK G d η γ B u c * edgeTheta M u c) ^ 2 := by
    intro c hc
    rw [mem_filter] at hc
    rcases hc.2 with ⟨ρ, hρP, hρc⟩
    have hne_c : (P.filter (fun ρ' => ρ' ∈ descTree T hT r c)).Nonempty :=
      ⟨ρ, mem_filter.mpr ⟨hρP, hρc⟩⟩
    have hmin_c := Finset.min'_mem ((P.filter (fun ρ' => ρ' ∈ descTree T hT r c)).image
      (fun ρ' => walkK G d η γ B (treePath T hT c ρ'))) (hne_c.image _)
    rw [mem_image] at hmin_c
    rcases hmin_c with ⟨ρc, hρc_mem, hρc_eq⟩
    have hlam_c_eq : lam c = walkK G d η γ B (treePath T hT c ρc) := by
      rw [hlam_eq c hne_c, ← hρc_eq]
    rw [mem_filter] at hρc_mem
    have hsub_u : descTree T hT r c ⊆ (descTree T hT r u).erase u := by
      rw [← (descTree_children_partition T hT r u).2]
      exact subset_biUnion_of_mem (descTree T hT r) hc.1
    have hne_u : (P.filter (fun ρ' => ρ' ∈ descTree T hT r u)).Nonempty :=
      ⟨ρc, mem_filter.mpr ⟨hρc_mem.1, (mem_erase.mp (hsub_u hρc_mem.2)).2⟩⟩
    have hlam_u_le : lam u ≤ walkK G d η γ B (treePath T hT u ρc) := by
      rw [hlam_eq u hne_u]
      exact Finset.min'_le _ _ (mem_image.mpr ⟨ρc, mem_filter.mpr ⟨hρc_mem.1,
        (mem_erase.mp (hsub_u hρc_mem.2)).2⟩, rfl⟩)
    have huc_walk : walkK G d η γ B (treePath T hT u ρc) =
        edgeK G d η γ B u c * walkK G d η γ B (treePath T hT c ρc) := by
      have hadj : T.Adj u c := (SimpleGraph.mem_neighborFinset ..).mp (mem_filter.mp hc.1).1
      have hc_sub := (treePath_dropUntil_isPath T hT r c ρc hρc_mem.2).2
      have hu_notin : u ∉ (treePath T hT c ρc).support := fun hmem =>
        (mem_erase.mp (hsub_u (hc_sub u hmem))).1 rfl
      let q : T.Walk u ρc := SimpleGraph.Walk.cons hadj (treePath T hT c ρc)
      have hq_path : q.IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨treePath_isPath T hT c ρc, hu_notin⟩
      rw [← treePath_eq_of_isPath T hT q hq_path]
      rfl
    have hlam_ratio : lam u / lam c ≤ edgeK G d η γ B u c := by
      have hlc_pos : 0 < lam c := by linarith [hlam_ge c]
      rw [div_le_iff₀ hlc_pos, hlam_c_eq, ← huc_walk]
      exact hlam_u_le
    have hprod_le : 0 ≤ lam u * edgeTheta M u c / lam c :=
      div_nonneg (mul_nonneg (by linarith [hlam_ge u]) (edgeTheta_nonneg M u c)) (by linarith [hlam_ge c])
    have hle_rhs : lam u * edgeTheta M u c / lam c ≤ edgeK G d η γ B u c * edgeTheta M u c := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hlam_ratio (edgeTheta_nonneg M u c)
    rw [sq, sq]; exact mul_self_le_mul_self hprod_le hle_rhs
  refine le_trans (sum_le_sum hterm_K) ?_
  rw [Real.sq_sqrt (by positivity)]
  have hT_deg : T.degree u ≤ G.degree u.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
    rw [mem_coe, SimpleGraph.mem_neighborFinset] at hw
    exact (SimpleGraph.mem_neighborFinset ..).mpr hw
  have hch_deg : ch'.card ≤ G.degree u.1 := by
    have h1 : ch'.card ≤ (T.neighborFinset u).card :=
      le_trans (card_le_card (filter_subset _ _)) (card_le_card (filter_subset _ _))
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact le_trans h1 hT_deg
  by_cases hu_hub : (G.degree u.1 : ℝ) ≤ deltaBar d η
  · have hch_card : (ch'.card : ℝ) ≤ 2 * d := by
      have h3 : deltaBar d η ≤ 2 * d := by
        dsimp only [deltaBar]
        have hle_exp : (1 : ℝ) / 2 + η ≤ 1 := by linarith
        have hle1 : d ^ ((1 : ℝ) / 2 + η) ≤ d := by
          calc d ^ ((1 : ℝ) / 2 + η) ≤ d ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 hle_exp
            _ = d := Real.rpow_one d
        linarith
      have : (ch'.card : ℝ) ≤ (G.degree u.1 : ℝ) := by exact_mod_cast hch_deg
      linarith
    have hterm_bd : ∀ c ∈ ch', (edgeK G d η γ B u c * edgeTheta M u c) ^ 2 ≤ 46 * d ^ (-γ - 1) := by
      intro c _
      have ha_inv_half : a⁻¹ ≤ 1 / 2 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by linarith)
      have hMu_eq : M u = a⁻¹ := by rw [hM_eq u, if_pos hu_hub]
      have hMu_le : M u ≤ 1 / 2 := hMu_eq ▸ ha_inv_half
      dsimp only [edgeK]
      rw [if_pos hu_hub]
      by_cases hc_hub : (G.degree c.1 : ℝ) ≤ deltaBar d η
      · have hMc_eq : M c = a⁻¹ := by rw [hM_eq c, if_pos hc_hub]
        have hMc_le : M c ≤ 1 / 2 := hMc_eq ▸ ha_inv_half
        rw [if_pos hc_hub, mul_pow, edgeTheta_sq_ge M hM_nn u c, if_pos hMu_le, if_pos hMc_le,
          hMu_eq, hMc_eq]
        have hK2 : (d ^ γ) ^ 2 = d ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; congr 1; norm_num; linarith
        have hda_pos : 0 < d ^ ((1 : ℝ) / 2 + ε) := Real.rpow_pos_of_pos hd_pos _
        have ha_sq : (d ^ ((1 : ℝ) / 2 + ε)) ^ 2 / 4 ≤ a ^ 2 := by
          nlinarith [sq_nonneg (a - d ^ ((1 : ℝ) / 2 + ε) / 2), hda_pos]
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
          refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
          linarith
        calc (d ^ γ) ^ 2 * (9 * a⁻¹ * a⁻¹)
            ≤ d ^ ε * (9 * (4 * d ^ (-1 - 2 * ε))) := by
                rw [hK2]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hd_pos _).le
          _ = 36 * (d ^ ε * d ^ (-1 - 2 * ε)) := by ring
          _ = 36 * d ^ (-1 - ε) := by
                rw [← Real.rpow_add hd_pos]; congr 2; ring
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
          refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
          linarith
        calc (d ^ (-(1 : ℝ) / 2)) ^ 2 * (5 * a⁻¹)
            ≤ d ^ (-1 : ℝ) * (5 * (2 * d ^ (-(1 : ℝ) / 2 - ε))) := by
                rw [hK2]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hd_pos _).le
          _ = 10 * (d ^ (-1 : ℝ) * d ^ (-(1 : ℝ) / 2 - ε)) := by ring
          _ = 10 * d ^ (-(3 : ℝ) / 2 - ε) := by
                rw [← Real.rpow_add hd_pos]; congr 2; ring
          _ ≤ 10 * d ^ (-γ - 1) := by linarith [Real.rpow_pos_of_pos hd_pos (-(3 : ℝ) / 2 - ε)]
          _ ≤ 46 * d ^ (-γ - 1) := by linarith [Real.rpow_pos_of_pos hd_pos (-γ - 1)]
    calc ∑ c ∈ ch', (edgeK G d η γ B u c * edgeTheta M u c) ^ 2
        ≤ ∑ _c ∈ ch', (46 * d ^ (-γ - 1)) := sum_le_sum hterm_bd
      _ = (ch'.card : ℝ) * (46 * d ^ (-γ - 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * d) * (46 * d ^ (-γ - 1)) :=
          mul_le_mul_of_nonneg_right hch_card (by positivity)
      _ = 92 * (d ^ (1 : ℝ) * d ^ (-γ - 1)) := by rw [Real.rpow_one]; ring
      _ = 92 * d ^ (-γ) := by rw [← Real.rpow_add hd_pos]; congr 2; ring
  · have hch_card : (ch'.card : ℝ) ≤ (G.degree u.1 : ℝ) := by exact_mod_cast hch_deg
    have hdeg_pos : (0 : ℝ) < G.degree u.1 := by
      have hΔ : 0 < deltaBar d η := by dsimp [deltaBar]; positivity
      linarith [not_le.mp hu_hub]
    have hterm_bd : ∀ c ∈ ch', (edgeK G d η γ B u c * edgeTheta M u c) ^ 2 ≤
        (d ^ γ * (G.degree u.1 : ℝ))⁻¹ := by
      intro c _
      have hMu_eq : M u = 1 := by rw [hM_eq u, if_neg hu_hub]
      have hMu_gt : ¬ M u ≤ 1 / 2 := by rw [hMu_eq]; norm_num
      have htheta_sq : (edgeTheta M u c) ^ 2 ≤ 1 := by
        rw [edgeTheta_sq_ge M hM_nn u c, if_neg hMu_gt]
        by_cases hc_hub : (G.degree c.1 : ℝ) ≤ deltaBar d η
        · have hMc_eq : M c = a⁻¹ := by rw [hM_eq c, if_pos hc_hub]
          have ha_inv_half : a⁻¹ ≤ 1 / 2 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by linarith)
          have hMc_le : M c ≤ 1 / 2 := hMc_eq ▸ ha_inv_half
          rw [if_pos hMc_le, hMc_eq]
          have : a⁻¹ ≤ 1 / 8 := (inv_le_comm₀ ha_pos (by norm_num)).mpr (by norm_num; exact ha_ge_8)
          linarith
        · have hMc_eq : M c = 1 := by rw [hM_eq c, if_neg hc_hub]
          have hMc_gt : ¬ M c ≤ 1 / 2 := by rw [hMc_eq]; norm_num
          rw [if_neg hMc_gt]
      have hK2 : (edgeK G d η γ B u c) ^ 2 = (d ^ γ * (G.degree u.1 : ℝ))⁻¹ := by
        dsimp only [edgeK]; rw [if_neg hu_hub]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [mul_pow, hK2]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) htheta_sq
    calc ∑ c ∈ ch', (edgeK G d η γ B u c * edgeTheta M u c) ^ 2
        ≤ ∑ _c ∈ ch', (d ^ γ * (G.degree u.1 : ℝ))⁻¹ := sum_le_sum hterm_bd
      _ = (ch'.card : ℝ) * (d ^ γ * (G.degree u.1 : ℝ))⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (G.degree u.1 : ℝ) * (d ^ γ * (G.degree u.1 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hch_card (inv_nonneg.mpr (by positivity))
      _ = d ^ (-γ) := by
          rw [Real.rpow_neg hd_pos.le, mul_inv_rev]; field_simp [(Real.rpow_pos_of_pos hd_pos γ).ne', hdeg_pos.ne']
      _ ≤ 92 * d ^ (-γ) := by linarith [Real.rpow_pos_of_pos hd_pos (-γ)]

theorem lemma_3_18 :
    ∀ ε η : ℝ, 0 < η → η < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ C : ℝ, 0 < C →
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d → ∀ q : ℕ, d + d ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (D : ℝ) (S : Finset (Fin n)),
      IsValidPartition G d η A C D S →
      ∀ B ∈ blocks G S, IsTreeBlock G B →
      ∀ x : Fin n → Fin q, IsFeasible G q B x → PortCovBound G q B x (1 + δ) := by
  intro ε η hη hηε hε δ hδ
  have hε_pos : 0 < ε := by linarith
  let γ : ℝ := ε / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 4 := by dsimp [γ]; linarith
  refine ⟨4 / γ + 10, fun A hA C hC => ?_⟩
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h5888_pos : 0 < 5888 / δ' ^ 2 := by positivity
  let d₀ : ℝ := max 64 (max (Real.exp (2 / C))
    (max ((C / (γ / 8)) ^ (1 / (γ / 8)))
      (max (2 ^ (1 / (ε - η)))
        (max ((5888 / δ' ^ 2) ^ (1 / γ)) (16 ^ (1 / ((1 : ℝ) / 2 + ε)))))))
  refine ⟨d₀, fun d hd_ge q hq n G D S hS B hB hTree x hx_feas g => ?_⟩
  have hd64 : 64 ≤ d := le_trans (le_max_left _ _) hd_ge
  have hm1 : max (Real.exp (2 / C)) (max ((C / (γ / 8)) ^ (1 / (γ / 8)))
      (max (2 ^ (1 / (ε - η))) (max ((5888 / δ' ^ 2) ^ (1 / γ)) (16 ^ (1 / ((1 : ℝ) / 2 + ε)))))) ≤ d :=
    le_trans (le_max_right _ _) hd_ge
  have hd_exp : Real.exp (2 / C) ≤ d := le_trans (le_max_left _ _) hm1
  have hm2 : max ((C / (γ / 8)) ^ (1 / (γ / 8)))
      (max (2 ^ (1 / (ε - η))) (max ((5888 / δ' ^ 2) ^ (1 / γ)) (16 ^ (1 / ((1 : ℝ) / 2 + ε))))) ≤ d :=
    le_trans (le_max_right _ _) hm1
  have hd_logpow : (C / (γ / 8)) ^ (1 / (γ / 8)) ≤ d := le_trans (le_max_left _ _) hm2
  have hm3 : max (2 ^ (1 / (ε - η))) (max ((5888 / δ' ^ 2) ^ (1 / γ)) (16 ^ (1 / ((1 : ℝ) / 2 + ε)))) ≤ d :=
    le_trans (le_max_right _ _) hm2
  have hd_eta : 2 ^ (1 / (ε - η)) ≤ d := le_trans (le_max_left _ _) hm3
  have hm4 : max ((5888 / δ' ^ 2) ^ (1 / γ)) (16 ^ (1 / ((1 : ℝ) / 2 + ε))) ≤ d :=
    le_trans (le_max_right _ _) hm3
  have hd_del : (5888 / δ' ^ 2) ^ (1 / γ) ≤ d := le_trans (le_max_left _ _) hm4
  have hd_16 : 16 ^ (1 / ((1 : ℝ) / 2 + ε)) ≤ d := le_trans (le_max_right _ _) hm4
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
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by
      dsimp only [a, deltaBar] at ha_pos
      have : 0 < d ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hd_pos _
      linarith
    exact_mod_cast this
  have : NeZero q := ⟨hq_pos.ne'⟩
  by_cases hPB_empty : (ports G B).Nonempty
  · obtain ⟨ρ₀_val, hρ₀_mem⟩ := hPB_empty
    have hρ₀B : ρ₀_val ∈ B := (mem_filter.mp hρ₀_mem).1
    let V := ↥(B : Set (Fin n))
    let T := G.induce (B : Set (Fin n))
    have hT : T.IsTree := isTree_of_isTreeBlock G B hTree
    let L : V → Finset (Fin q) := fun v =>
      univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c)
    have hL_eq : ∀ v : V, L v = univ.filter (fun c => ∀ u ∉ B, G.Adj v.1 u → x u ≠ c) := fun _ => rfl
    have hfeas_T : ∃ τ, IsProperOn T L univ τ := by
      rcases hx_feas with ⟨y, hy_prop, hy_eq⟩
      refine ⟨fun v => y v.1, fun v _ => ?_, fun v₁ _ v₂ _ hadj => hy_prop v₁.1 v₂.1 hadj,
        fun v hv => False.elim (hv (mem_univ _))⟩
      rw [hL_eq v, mem_filter]
      refine ⟨mem_univ _, fun u hu hadj => ?_⟩
      rw [← hy_eq u hu]; exact hy_prop u v.1 hadj.symm
    let P : Finset V := univ.filter (fun v : V => v.1 ∈ ports G B)
    let r : V := ⟨ρ₀_val, hρ₀B⟩
    let M : V → ℝ := fun v => if (G.degree v.1 : ℝ) ≤ deltaBar d η then a⁻¹ else 1
    have hM_nn : ∀ v, 0 ≤ M v := fun v => by
      dsimp only [M]; split_ifs; exact inv_nonneg.mpr ha_pos.le; exact zero_le_one
    have hM_bd : ∀ u v, T.Adj u v → ∀ c, tildePi T hT L u v c ≤ M u := by
      intro u v hadj c
      dsimp only [M]
      split_ifs with hdeg
      · exact tildePi_le_inv_a T hT L hfeas_T hadj ha_pos
          (lemma_3_18_deg_bound G d η B x L hL_eq hdeg) c
      · rw [← tildePi_sum_one T hT L hfeas_T u v]
        exact single_le_sum (fun x _ => tildePi_nonneg T hT L u v x) (mem_univ c)
    let lam : V → ℝ := fun u =>
      if h : (P.filter (fun ρ => ρ ∈ descTree T hT r u)).Nonempty then
        ((P.filter (fun ρ => ρ ∈ descTree T hT r u)).image
          (fun ρ => walkK G d η γ B (treePath T hT u ρ))).min' (h.image _)
      else 1
    have hlam_ge : ∀ u, 1 ≤ lam u := by
      intro u
      dsimp only [lam]
      split_ifs with h
      · rw [Finset.le_min'_iff]
        intro val hval
        rw [mem_image] at hval
        rcases hval with ⟨ρ, hρ, rfl⟩
        rw [mem_filter, mem_filter] at hρ
        exact walkK_ge_one_of_breakpoint G hd1 hη hα hα_le hγ_pos hγ_le (by linarith : 4 / γ + 10 ≤ A + 1)
          hS hB hρ.1.2 (treePath T hT u ρ) (treePath_isPath T hT u ρ)
      · exact le_rfl
    have hlam_port : ∀ ρ ∈ P, lam ρ = 1 := by
      intro ρ hρ
      have hne : (P.filter (fun ρ' => ρ' ∈ descTree T hT r ρ)).Nonempty :=
        ⟨ρ, mem_filter.mpr ⟨hρ, mem_descTree_self T hT r ρ⟩⟩
      have hle1 : lam ρ ≤ 1 := by
        dsimp only [lam]; rw [dif_pos hne]
        have hmem1 : (1 : ℝ) ∈ (P.filter (fun ρ' => ρ' ∈ descTree T hT r ρ)).image
            (fun ρ' => walkK G d η γ B (treePath T hT ρ ρ')) := by
          rw [mem_image]
          refine ⟨ρ, mem_filter.mpr ⟨hρ, mem_descTree_self T hT r ρ⟩, ?_⟩
          have hnil : treePath T hT ρ ρ = SimpleGraph.Walk.nil :=
            (treePath_eq_of_isPath T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
          rw [hnil, walkK]
        exact Finset.min'_le _ _ hmem1
      exact le_antisymm hle1 (hlam_ge ρ)
    let Θ : ℝ := Real.sqrt (92 * d ^ (-γ))
    have hΘ_sq_le : Θ ^ 2 ≤ δ' ^ 2 / 64 := by
      have hpow : 5888 / δ' ^ 2 ≤ d ^ γ := by
        calc 5888 / δ' ^ 2 = ((5888 / δ' ^ 2) ^ (1 / γ)) ^ γ := by
              rw [← Real.rpow_mul h5888_pos.le, one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
          _ ≤ d ^ γ := Real.rpow_le_rpow (by positivity) hd_del hγ_pos.le
      have hneg : 92 * d ^ (-γ) ≤ δ' ^ 2 / 64 := by
        rw [Real.rpow_neg hd_pos.le]
        have hdg_pos : 0 < d ^ γ := Real.rpow_pos_of_pos hd_pos γ
        rw [mul_inv_le_iff₀ hdg_pos]
        nlinarith [div_mul_cancel₀ (5888 : ℝ) (pow_ne_zero 2 hδ'_pos.ne')]
      rw [Real.sq_sqrt (by positivity)]
      exact hneg
    have hΘ_le : Θ ^ 2 ≤ 1 / 4 := by
      have : δ' ^ 2 / 64 ≤ 1 / 4 := by nlinarith
      linarith
    have hΘ_nn : 0 ≤ Θ := Real.sqrt_nonneg _
    have hlam_step : ∀ u : V, (∃ ρ ∈ P, ρ ∈ descTree T hT r u) →
        ∑ c ∈ (childSet T hT r u).filter (fun c => ∃ ρ ∈ P, ρ ∈ descTree T hT r c),
          (lam u * edgeTheta M u c / lam c) ^ 2 ≤ Θ ^ 2 := fun u _ =>
      lemma_3_18_lam_step G B hT d η γ ε a hd1 (by linarith) (by dsimp [γ]; ring) hγ_pos ha_ge_half ha_ge_8 r P M
        (fun _ => rfl) hM_nn lam hlam_ge (fun v hv => by dsimp only [lam]; exact dif_pos hv) u
    -- Apply nuExp_path_cov and tree_lca_quadratic_bound!
    let g_cent : V → Fin q → ℝ := fun v c =>
      g v.1 c - nuExp T L (fun τ => g v.1 (τ v))
    let x_vec : V → ℝ := fun v =>
      if v ∈ P then Real.sqrt (nuExp T L (fun τ => g_cent v (τ v) ^ 2)) else 0
    have hx_nn : ∀ v, 0 ≤ x_vec v := fun v => by
      dsimp only [x_vec]; split_ifs; exact Real.sqrt_nonneg _; exact le_rfl
    have hx_supp : ∀ v, v ∉ P → x_vec v = 0 := fun v hv => by dsimp only [x_vec]; rw [if_neg hv]
    have hvar_port : ∀ v : V,
        variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
          (fun σ => g v.1 (σ v.1)) =
        nuExp T L (fun τ => g_cent v (τ v) ^ 2) := by
      intro v
      rw [variance, pin_expect_eq_nuExp G B x hx_feas L hL_eq (fun τ => g v.1 (τ v) ^ 2),
          pin_expect_eq_nuExp G B x hx_feas L hL_eq (fun τ => g v.1 (τ v))]
      dsimp only [g_cent, nuExp]
      have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas_T univ
      have hcard_eq : (Fintype.card {τ : V → Fin q // IsProperOn T L univ τ} : ℝ) = (zTot T L univ : ℝ) := by
        rw [zTot, Nat.card_eq_fintype_card]
      set Z := (zTot T L univ : ℝ)
      set m := (∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, g v.1 (τ.1 v)) / Z
      have hexp : ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, (g v.1 (τ.1 v) - m) ^ 2 =
          ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, g v.1 (τ.1 v) ^ 2 -
            2 * m * ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, g v.1 (τ.1 v) +
            m ^ 2 * Z := by
        have ht : ∀ τ : {τ : V → Fin q // IsProperOn T L univ τ},
            (g v.1 (τ.1 v) - m) ^ 2 = g v.1 (τ.1 v) ^ 2 - 2 * m * g v.1 (τ.1 v) + m ^ 2 :=
          fun _ => by ring
        simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          nsmul_eq_mul, hcard_eq]
        ring
      rw [hexp]
      have hm_eq : ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, g v.1 (τ.1 v) = m * Z := by
        dsimp only [m]; field_simp [hz_pos.ne']
      rw [hm_eq]
      field_simp [hz_pos.ne']; ring
    have hvar_sum : variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
          (fun σ => ∑ ρ ∈ ports G B, g ρ (σ ρ)) =
        nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) := by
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
      have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas_T univ
      have hcard_eq : (Fintype.card {τ : V → Fin q // IsProperOn T L univ τ} : ℝ) = (zTot T L univ : ℝ) := by
        rw [zTot, Nat.card_eq_fintype_card]
      let μ_map : V → ℝ := fun v => nuExp T L (fun τ => g v.1 (τ v))
      have hE_sum : nuExp T L (fun τ => ∑ v ∈ P, g v.1 (τ v)) = ∑ v ∈ P, μ_map v := by
        dsimp only [nuExp, μ_map]
        rw [sum_comm, ← sum_div]
      have hsub_sum : ∀ τ : V → Fin q, (∑ v ∈ P, g_cent v (τ v)) =
          (∑ v ∈ P, g v.1 (τ v)) - ∑ v ∈ P, μ_map v := fun τ => by
        dsimp only [g_cent, μ_map]; rw [sum_sub_distrib]
      simp_rw [hsub_sum]
      rw [hE_sum]
      dsimp only [nuExp]
      set Z := (zTot T L univ : ℝ)
      set m := ∑ v ∈ P, μ_map v
      have hm_eq : ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, ∑ v ∈ P, g v.1 (τ.1 v) = m * Z := by
        have h1 : m = (∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, ∑ v ∈ P, g v.1 (τ.1 v)) / Z := by
          dsimp only [m, μ_map, nuExp]; rw [← sum_div, sum_comm]
        rw [h1]; field_simp [hz_pos.ne']
      have hexp : ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, ((∑ v ∈ P, g v.1 (τ.1 v)) - m) ^ 2 =
          ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, (∑ v ∈ P, g v.1 (τ.1 v)) ^ 2 -
            2 * m * ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ}, (∑ v ∈ P, g v.1 (τ.1 v)) +
            m ^ 2 * Z := by
        have ht : ∀ τ : {τ : V → Fin q // IsProperOn T L univ τ},
            ((∑ v ∈ P, g v.1 (τ.1 v)) - m) ^ 2 =
              (∑ v ∈ P, g v.1 (τ.1 v)) ^ 2 - 2 * m * (∑ v ∈ P, g v.1 (τ.1 v)) + m ^ 2 :=
          fun _ => by ring
        simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
          nsmul_eq_mul, hcard_eq]
        ring
      rw [hexp, hm_eq]
      field_simp [hz_pos.ne']; ring
    have hg_cent0 : ∀ v : V, nuExp T L (fun τ => g_cent v (τ v)) = 0 := fun v => by
      dsimp only [g_cent, nuExp]
      have hz_pos : (0 : ℝ) < zTot T L univ := by exact_mod_cast zTot_pos_of_univ T L hfeas_T univ
      have hcard_eq : (Fintype.card {τ : V → Fin q // IsProperOn T L univ τ} : ℝ) = (zTot T L univ : ℝ) := by
        rw [zTot, Nat.card_eq_fintype_card]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hcard_eq]
      field_simp [hz_pos.ne']; ring
    have hcov_pair : ∀ u v : V, u ∈ P → v ∈ P → u ≠ v →
        nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) ≤
          x_vec u * x_vec v * walkTheta M (treePath T hT u v) := by
      intro u v huP hvP _
      have h1 := nuExp_path_cov T hT L hfeas_T M hM_nn hM_bd (treePath T hT u v)
        (treePath_isPath T hT u v) (g_cent u) (g_cent v) (hg_cent0 u) (hg_cent0 v)
      have h2 := le_trans (le_abs_self _) h1
      dsimp only [x_vec]; rw [if_pos huP, if_pos hvP]
      linarith
    have hsum_port_vars : ∑ ρ ∈ ports G B,
          variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
            (fun σ => g ρ (σ ρ)) = ∑ v : V, x_vec v ^ 2 := by
      have h1 : (∑ ρ ∈ ports G B, variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
            (fun σ => g ρ (σ ρ))) =
          ∑ v ∈ P, variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
            (fun σ => g v.1 (σ v.1)) := by
        symm
        refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (mem_filter.mp hv).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun ρ hρ => ?_) (fun _ _ => rfl)
        exact ⟨⟨ρ, (mem_filter.mp hρ).1⟩, mem_filter.mpr ⟨mem_univ _, hρ⟩, rfl⟩
      rw [h1]
      have h2 : ∑ v ∈ P, variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
            (fun σ => g v.1 (σ v.1)) = ∑ v ∈ P, x_vec v ^ 2 := by
        refine sum_congr rfl fun v hv => ?_
        rw [hvar_port v]
        dsimp only [x_vec]; rw [if_pos hv, Real.sq_sqrt (nuExp_nonneg T L fun _ => sq_nonneg _)]
      have hrest : ∑ v ∈ univ.filter (fun v : V => ¬ v.1 ∈ ports G B), x_vec v ^ 2 = 0 :=
        sum_eq_zero fun v hv => by
          have hvP : v ∉ P := fun h => (mem_filter.mp hv).2 (mem_filter.mp h).2
          dsimp only [x_vec]; rw [if_neg hvP, zero_pow two_ne_zero]
      have hsplit := sum_filter_add_sum_filter_not univ (fun v : V => v.1 ∈ ports G B) (fun v => x_vec v ^ 2)
      have hsplit' : ∑ v ∈ P, x_vec v ^ 2 +
            ∑ v ∈ univ.filter (fun v : V => ¬ v.1 ∈ ports G B), x_vec v ^ 2 =
          ∑ v : V, x_vec v ^ 2 := hsplit
      rw [h2]
      rw [hrest, add_zero] at hsplit'
      exact hsplit'
    have hexpand_sq : nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) ≤
        ∑ v : V, x_vec v ^ 2 +
        ∑ u : V, ∑ v : V, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
      have hsq : ∀ τ : V → Fin q, (∑ v ∈ P, g_cent v (τ v)) ^ 2 =
          ∑ u ∈ P, ∑ v ∈ P, g_cent u (τ u) * g_cent v (τ v) := fun τ => by
        rw [sq, sum_mul]; refine sum_congr rfl fun u _ => mul_sum ..
      have hnu_eq : nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2) =
          ∑ u ∈ P, ∑ v ∈ P, nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) := by
        dsimp only [nuExp]
        simp_rw [hsq]
        rw [sum_comm]
        have hswap2 : (∑ u ∈ P, ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ},
              ∑ v ∈ P, g_cent u (τ.1 u) * g_cent v (τ.1 v)) =
            ∑ u ∈ P, ∑ v ∈ P, ∑ τ : {τ : V → Fin q // IsProperOn T L univ τ},
              g_cent u (τ.1 u) * g_cent v (τ.1 v) :=
          sum_congr rfl fun u _ => sum_comm
        rw [hswap2, sum_div]
        refine sum_congr rfl fun u _ => sum_div ..
      have hsplit_P : ∀ u ∈ P, ∑ v ∈ P, nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) =
          nuExp T L (fun τ => g_cent u (τ u) ^ 2) +
          ∑ v ∈ P, if u ≠ v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0 := by
        intro u hu
        have hd : nuExp T L (fun τ => g_cent u (τ u) ^ 2) =
            ∑ v ∈ P, if u = v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0 := by
          symm
          refine (Finset.sum_eq_single u (fun v _ hne => if_neg hne.symm) (fun hn => False.elim (hn hu))).trans ?_
          rw [if_pos rfl]
          dsimp only [nuExp]; congr 1; refine sum_congr rfl fun τ _ => by ring
        rw [hd, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        by_cases huv : u = v <;> simp [huv]
      have hdiag_eq : ∑ u ∈ P, nuExp T L (fun τ => g_cent u (τ u) ^ 2) = ∑ v : V, x_vec v ^ 2 := by
        rw [← hsum_port_vars]
        have h1 : (∑ u ∈ P, nuExp T L (fun τ => g_cent u (τ u) ^ 2)) =
            ∑ u ∈ P, variance (SpinGirth5.pin (MarkovMixing.properColoringDist G q) (univ \ B) x)
              (fun σ => g u.1 (σ u.1)) := sum_congr rfl fun u _ => (hvar_port u).symm
        rw [h1]
        refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (mem_filter.mp hv).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun ρ hρ => ?_) (fun _ _ => rfl)
        exact ⟨⟨ρ, (mem_filter.mp hρ).1⟩, mem_filter.mpr ⟨mem_univ _, hρ⟩, rfl⟩
      have hoff_le : ∑ u ∈ P, ∑ v ∈ P, (if u ≠ v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0) ≤
          ∑ u : V, ∑ v : V, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
        have h1 : ∑ u ∈ P, ∑ v ∈ P, (if u ≠ v then nuExp T L (fun τ => g_cent u (τ u) * g_cent v (τ v)) else 0) ≤
            ∑ u ∈ P, ∑ v ∈ P, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
          refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
          split_ifs with huv
          · exact hcov_pair u v hu hv huv
          · exact le_rfl
        have h2 : ∑ u ∈ P, ∑ v ∈ P, (if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0) ≤
            ∑ u : V, ∑ v : V, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun u _ _ =>
            sum_nonneg fun v _ => by split_ifs; exact mul_nonneg (mul_nonneg (hx_nn u) (hx_nn v)) (walkTheta_nonneg M _); rfl)
            |> le_trans (sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg (subset_univ P)
              (fun v _ _ => by split_ifs; exact mul_nonneg (mul_nonneg (hx_nn u) (hx_nn v)) (walkTheta_nonneg M _); rfl))
        exact le_trans h1 h2
      rw [hnu_eq, sum_congr rfl hsplit_P, sum_add_distrib, hdiag_eq]
      exact add_le_add le_rfl hoff_le
    have hlca := tree_lca_quadratic_bound T hT M r P x_vec hx_nn hx_supp lam hlam_ge hlam_port
      hΘ_nn hΘ_le hlam_step
    have h4Θ : 4 * Θ + 4 * Θ ^ 2 ≤ δ := by
      have hΘ_bd : Θ ≤ δ' / 8 := by
        dsimp only [Θ]
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have hsq : 92 * d ^ (-γ) ≤ δ' ^ 2 / 64 := by
          have := hΘ_sq_le
          dsimp only [Θ] at this
          rwa [Real.sq_sqrt (by positivity)] at this
        nlinarith only [hsq]
      have hΘ2_bd : 4 * Θ ^ 2 ≤ δ' / 16 := by
        have hsq1 : δ' ^ 2 ≤ δ' := by rw [sq]; exact mul_le_of_le_one_left hδ'_pos.le hδ'_le1
        linarith only [hΘ_sq_le, hsq1]
      linarith only [hΘ_bd, hΘ2_bd, hδ'_le, hδ'_pos]
    rw [hvar_sum, hsum_port_vars]
    have hsum_nn : 0 ≤ ∑ v : V, x_vec v ^ 2 := sum_nonneg fun v _ => sq_nonneg _
    calc nuExp T L (fun τ => (∑ v ∈ P, g_cent v (τ v)) ^ 2)
        ≤ ∑ v : V, x_vec v ^ 2 +
            ∑ u : V, ∑ v : V, if u ≠ v then x_vec u * x_vec v * walkTheta M (treePath T hT u v) else 0 :=
            hexpand_sq
      _ ≤ ∑ v : V, x_vec v ^ 2 + (4 * Θ + 4 * Θ ^ 2) * ∑ v : V, x_vec v ^ 2 :=
            add_le_add le_rfl hlca
      _ = (1 + (4 * Θ + 4 * Θ ^ 2)) * ∑ v : V, x_vec v ^ 2 := by ring
      _ ≤ (1 + δ) * ∑ v : V, x_vec v ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [h4Θ]) hsum_nn
  · -- ports G B = ∅
    have hP0 : ports G B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPB_empty
    simp [hP0, variance, expect]

end GnpColoring

theorem solution :
    ∀ ε η : ℝ, 0 < η → η < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ →
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ C : ℝ, 0 < C →
    ∃ d₀ : ℝ, ∀ d : ℝ, d₀ ≤ d → ∀ q : ℕ, d + d ^ ((1 : ℝ) / 2 + ε) ≤ (q : ℝ) →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (D : ℝ) (S : Finset (Fin n)),
      GnpColoring.IsValidPartition G d η A C D S →
      ∀ B ∈ GnpColoring.blocks G S, GnpColoring.IsTreeBlock G B →
      ∀ x : Fin n → Fin q, GnpColoring.IsFeasible G q B x → GnpColoring.PortCovBound G q B x (1 + δ) :=
  GnpColoring.lemma_3_18
