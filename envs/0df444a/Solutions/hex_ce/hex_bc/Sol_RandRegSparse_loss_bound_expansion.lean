-- Prove2me | solution 1 for RandRegSparse.loss_bound_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:27.760591+00:00
-- url     : https://prove2.me/submissions/c3aea875-a8e3-4292-a789-08ab642831e2

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
import Theorems.hex_47.hex_18.Thm_BergeMatching_exists_tutte_berge
import Definitions.hex_f9.hex_4b.Def_SparseMatchingDesign_survivalWeight

-- ===== Cher43 =====

namespace RandRegSparse.R43

open Finset Real

lemma sw_nonneg (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ SparseMatchingDesign.survivalWeight n p S := by
  unfold SparseMatchingDesign.survivalWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

lemma sw_mgf (n : ℕ) (p x : ℝ) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S * x ^ S.card =
      (p * x + (1 - p)) ^ n := by
  unfold SparseMatchingDesign.survivalWeight
  have h := Finset.sum_pow_mul_eq_add_pow (p * x) (1 - p) (univ : Finset (Fin n))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h
  rw [← h]
  refine sum_congr rfl fun S _ => ?_
  rw [card_compl, Fintype.card_fin, mul_pow]; ring

lemma sw_sum (n : ℕ) (p : ℝ) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S = 1 := by
  have := sw_mgf n p 1
  simp only [one_pow, mul_one] at this
  rw [this]; simp

end RandRegSparse.R43


-- ===== Det43 =====

namespace RandRegSparse.T43

open Finset
open scoped Classical

variable {n d : ℕ}

/-- No-big-cut failure: two disjoint sets of size `≥ K` with no configuration edge between them. -/
def CutE (M : AFIsingKS.Matching n d) (K : ℕ) : Prop :=
  ∃ X Y : Finset (Fin n), Disjoint X Y ∧ K ≤ X.card ∧ K ≤ Y.card ∧ cmEdgeCount M X Y = 0

/-- Congestion failure (cf. (4.8)). -/
def CongE (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : Prop :=
  ∃ U T : Finset (Fin n), U ⊆ S ∧ T ⊆ S ∧ Disjoint U T ∧ U.card + 1 ≤ T.card ∧ T.card ≤ K ∧
    cmEdgeCount M (S \ T) T = cmEdgeCount M U T ∧ U.card + 1 ≤ cmEdgeCount M U T

/-- Small-component failure (cf. (4.9)): a set `C ⊆ S`, `2 ≤ |C| ≤ K`, closed inside `S`, with an
internal pair. -/
def CompE (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) : Prop :=
  ∃ C ⊆ S, 2 ≤ C.card ∧ C.card ≤ K ∧
    (∀ x : Fin n × Fin d, x.1 ∈ C → (M.1 x).1 ∈ C ∨ (M.1 x).1 ∉ S) ∧
    ∃ x : Fin n × Fin d, x.1 ∈ C ∧ (M.1 x).1 ∈ C

lemma toGraph_adj (M : AFIsingKS.Matching n d) (u v : Fin n) :
    (AFIsingKS.toGraph M).Adj u v ↔ u ≠ v ∧ ∃ x : Fin n × Fin d, x.1 = u ∧ (M.1 x).1 = v := by
  unfold AFIsingKS.toGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩⟩
    · exact ⟨huv, x, hx1, hx2⟩
    · refine ⟨huv, M.1 x, hx2, ?_⟩
      rw [OAI.MatchingSmoothing.Pairing.partner_partner]; exact hx1
  · rintro ⟨huv, x, hx1, hx2⟩; exact ⟨huv, Or.inl ⟨x, hx1, hx2⟩⟩

lemma greedy {ι : Type*} (f : ι → ℕ) (K : ℕ) (hK : 0 < K) (hf : ∀ c, f c < K) :
    ∀ s : Finset ι, K ≤ ∑ c ∈ s, f c → ∃ t ⊆ s, K ≤ ∑ c ∈ t, f c ∧ ∑ c ∈ t, f c < 2 * K := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; simp at h; omega
  | insert a s ha ih =>
    intro h
    by_cases hs : K ≤ ∑ c ∈ s, f c
    · obtain ⟨t, hts, ht⟩ := ih hs
      exact ⟨t, hts.trans (subset_insert _ _), ht⟩
    · refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [sum_insert ha]; have := hf a; omega


lemma edgeCount_zero (M : AFIsingKS.Matching n d) (W X Y : Finset (Fin n)) (hY : Y ⊆ W)
    (hXY : Disjoint X Y)
    (hcl : ∀ v ∈ X, ∀ w ∈ W, (AFIsingKS.toGraph M).Adj v w → w ∈ X) :
    cmEdgeCount M X Y = 0 := by
  unfold cmEdgeCount
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro x - ⟨hx1, hx2⟩
  have hne : x.1 ≠ (M.1 x).1 := fun h => disjoint_left.1 hXY hx1 (h ▸ hx2)
  have hadj : (AFIsingKS.toGraph M).Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne, x, rfl, rfl⟩
  exact disjoint_left.1 hXY (hcl _ hx1 _ (hY hx2) hadj) hx2

/-- **Deterministic core of Proposition 4.4.** If the components (classes) of `G[S] − U` are given,
then, unless one of the three bad events occurs, their number is at most `|U| + |I| + 1`. -/
theorem core (M : AFIsingKS.Matching n d) {ι : Type*} [Fintype ι] (S U : Finset (Fin n))
    (hU : U ⊆ S) (K : ℕ) (hK : 2 ≤ K) (hS : 5 * K ≤ S.card)
    (cls : ι → Finset (Fin n)) (hne : ∀ c, (cls c).Nonempty)
    (hdisj : ∀ c c', c ≠ c' → Disjoint (cls c) (cls c'))
    (hsub : ∀ c, cls c ⊆ S \ U) (hcov : ∀ w ∈ S \ U, ∃ c, w ∈ cls c)
    (hclosed : ∀ c, ∀ v ∈ cls c, ∀ w ∈ S \ U, (AFIsingKS.toGraph M).Adj v w → w ∈ cls c)
    (hconn : ∀ c, 2 ≤ (cls c).card → ∃ v ∈ cls c, ∃ w ∈ cls c, (AFIsingKS.toGraph M).Adj v w)
    (hcut : ¬ CutE M K) (hcong : ¬ CongE M S K) (hcomp : ¬ CompE M S K) :
    Fintype.card ι ≤ U.card + (isolatedSet (AFIsingKS.toGraph M) S).card + 1 := by
  set G := AFIsingKS.toGraph M with hG
  set I := isolatedSet G S with hI
  set W := S \ U with hW
  have huniq : ∀ c c' w, w ∈ cls c → w ∈ cls c' → c = c' := by
    intro c c' w h h'; by_contra hcc; exact disjoint_left.1 (hdisj c c' hcc) h h'
  have hWcard : W.card = S.card - U.card := card_sdiff_of_subset hU
  have hUS : U.card ≤ S.card := card_le_card hU
  -- sum of class sizes over a family = size of the union
  have hunion : ∀ t : Finset ι, (t.biUnion cls).card = ∑ c ∈ t, (cls c).card := by
    intro t; rw [card_biUnion]
    intro c _ c' _ h; exact hdisj c c' h
  have hunionW : ∀ t : Finset ι, t.biUnion cls ⊆ W := fun t =>
    biUnion_subset.2 (fun c _ => hsub c)
  have hclosedU : ∀ t : Finset ι, ∀ v ∈ t.biUnion cls, ∀ w ∈ W, G.Adj v w → w ∈ t.biUnion cls := by
    intro t v hv w hw hadj
    obtain ⟨c, hc, hvc⟩ := mem_biUnion.1 hv
    exact mem_biUnion.2 ⟨c, hc, hclosed c v hvc w hw hadj⟩
  have hallW : (univ : Finset ι).biUnion cls = W := by
    apply Subset.antisymm (hunionW _)
    intro w hw; obtain ⟨c, hc⟩ := hcov w hw; exact mem_biUnion.2 ⟨c, mem_univ _, hc⟩
  -- real classes
  set R := (univ : Finset ι).filter (fun c => ¬ ∃ v ∈ I, cls c = {v}) with hR
  have hRc : ((univ : Finset ι).filter (fun c => ∃ v ∈ I, cls c = {v})).card ≤ I.card := by
    apply card_le_card_of_injOn (fun c => (cls c).min' (hne c))
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
      obtain ⟨v, hv, hcv⟩ := hc
      have : (cls c).min' (hne c) = v := by
        have h0 := (cls c).min'_mem (hne c)
        have h1 : (cls c).min' (hne c) ∈ ({v} : Finset (Fin n)) := hcv ▸ h0
        exact mem_singleton.1 h1
      simp only [coe_filter]; rw [this]; exact hv
    · intro c _ c' _ h
      have h' : (cls c).min' (hne c) = (cls c').min' (hne c') := h
      exact huniq c c' _ ((cls c).min'_mem (hne c)) (h' ▸ (cls c').min'_mem (hne c'))
  have hcardι : Fintype.card ι ≤ R.card + I.card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun c => ∃ v ∈ I, cls c = {v})
    rw [card_univ] at this; rw [hR]; omega
  by_contra hcon
  have hRU : U.card + 2 ≤ R.card := by omega
  have hRle : R.card ≤ Fintype.card ι := by rw [← card_univ]; exact card_le_card (filter_subset _ _)
  -- Step 1: fewer than 2K classes
  have hι : Fintype.card ι < 2 * K := by
    by_contra h1; push_neg at h1
    set rep : ι → Fin n := fun c => (cls c).min' (hne c)
    have hrep : ∀ c, rep c ∈ cls c := fun c => (cls c).min'_mem (hne c)
    have hrepinj : Function.Injective rep := fun c c' h => huniq c c' _ (hrep c) (h ▸ hrep c')
    set Reps := (univ : Finset ι).image rep
    have hReps : Reps.card = Fintype.card ι := by
      rw [card_image_of_injective _ hrepinj, card_univ]
    obtain ⟨X, hXR, hXc⟩ := exists_subset_card_eq (s := Reps) (n := K) (by omega)
    obtain ⟨Y, hYR, hYc⟩ := exists_subset_card_eq (s := Reps \ X) (n := K)
      (by rw [card_sdiff_of_subset hXR]; omega)
    apply hcut
    refine ⟨X, Y, disjoint_of_subset_right hYR disjoint_sdiff, hXc.ge, hYc.ge, ?_⟩
    unfold cmEdgeCount
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hx1, hx2⟩
    obtain ⟨c, -, hc⟩ := mem_image.1 (hXR hx1)
    have hx2' := (mem_sdiff.1 (hYR hx2))
    obtain ⟨c', -, hc'⟩ := mem_image.1 hx2'.1
    have hne' : x.1 ≠ (M.1 x).1 := fun h => hx2'.2 (h ▸ hx1)
    have hadj : G.Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne', x, rfl, rfl⟩
    have h1 : x.1 ∈ cls c := hc ▸ hrep c
    have h2 : (M.1 x).1 ∈ cls c' := hc' ▸ hrep c'
    have h3 := hclosed c _ h1 _ (hsub c' h2) hadj
    have := huniq c c' _ h3 h2
    subst this; exact hne' (hc.symm.trans hc')
  have hWbig : 3 * K + 2 ≤ W.card := by omega
  -- Step 2: a big class
  have hbig : ∃ c₀, K ≤ (cls c₀).card := by
    by_contra h2; push_neg at h2
    have htot : K ≤ ∑ c ∈ (univ : Finset ι), (cls c).card := by
      rw [← hunion, hallW]; omega
    obtain ⟨t, -, ht1, ht2⟩ := greedy (fun c => (cls c).card) K (by omega) h2 univ htot
    apply hcut
    refine ⟨t.biUnion cls, W \ t.biUnion cls, disjoint_sdiff, by rw [hunion]; exact ht1, ?_, ?_⟩
    · rw [card_sdiff_of_subset (hunionW t), hunion]; omega
    · exact edgeCount_zero M W _ _ sdiff_subset disjoint_sdiff (hclosedU t)
  obtain ⟨c₀, hc₀⟩ := hbig
  -- Step 3: the rest is small
  set Y := W \ cls c₀ with hYdef
  have hYsmall : Y.card < K := by
    by_contra h3; push_neg at h3
    apply hcut
    refine ⟨cls c₀, Y, disjoint_sdiff, hc₀, h3, ?_⟩
    exact edgeCount_zero M W _ _ sdiff_subset disjoint_sdiff (hclosed c₀)
  -- Step 4: T
  set R' := R.erase c₀ with hR'
  have hR'card : U.card + 1 ≤ R'.card := by
    have := pred_card_le_card_erase (s := R) (a := c₀); rw [← hR'] at this; omega
  set T := R'.biUnion cls with hT
  have hTY : T ⊆ Y := by
    intro w hw
    obtain ⟨c, hc, hwc⟩ := mem_biUnion.1 hw
    have hcc : c ≠ c₀ := ne_of_mem_erase hc
    exact mem_sdiff.2 ⟨hsub c hwc, fun h => hcc (huniq c c₀ w hwc h)⟩
  have hTW : T ⊆ W := hTY.trans sdiff_subset
  have hTS : T ⊆ S := hTW.trans sdiff_subset
  have hTK : T.card ≤ K := (card_le_card hTY).trans hYsmall.le
  have hTge : R'.card ≤ T.card := by
    rw [hT, hunion]
    calc R'.card = ∑ c ∈ R', 1 := by simp
      _ ≤ ∑ c ∈ R', (cls c).card := sum_le_sum (fun c _ => (hne c).card_pos)
  -- Step 5: each real class other than c₀ has an edge to U
  have hedge : ∀ c ∈ R', ∃ x : Fin n × Fin d, x.1 ∈ U ∧ (M.1 x).1 ∈ cls c := by
    intro c hc
    by_contra hno; push_neg at hno
    have hcR : c ∈ R := mem_of_mem_erase hc
    have hcT : cls c ⊆ T := fun w hw => mem_biUnion.2 ⟨c, hc, hw⟩
    have hclo : ∀ x : Fin n × Fin d, x.1 ∈ cls c → (M.1 x).1 ∈ cls c ∨ (M.1 x).1 ∉ S := by
      intro x hx
      by_cases hwS : (M.1 x).1 ∈ S
      · left
        by_contra hwc
        have hne' : x.1 ≠ (M.1 x).1 := fun h => hwc (h ▸ hx)
        have hadj : G.Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne', x, rfl, rfl⟩
        by_cases hwU : (M.1 x).1 ∈ U
        · apply hno (M.1 x) hwU
          rw [OAI.MatchingSmoothing.Pairing.partner_partner]; exact hx
        · exact hwc (hclosed c _ hx _ (mem_sdiff.2 ⟨hwS, hwU⟩) hadj)
      · right; exact hwS
    have hc2 : 2 ≤ (cls c).card := by
      by_contra h2; push_neg at h2
      obtain ⟨v, hv⟩ := card_eq_one.1 (le_antisymm (by omega) (hne c).card_pos)
      have hvS : v ∈ S := (mem_sdiff.1 (hsub c (hv ▸ mem_singleton_self v))).1
      have hvI : v ∉ I := fun h => (mem_filter.1 hcR).2 ⟨v, h, hv⟩
      simp only [hI, isolatedSet, mem_filter, not_and, not_forall, not_not] at hvI
      obtain ⟨w, hwS, hadj⟩ := hvI hvS
      obtain ⟨hvw, x, hx1, hx2⟩ := (toGraph_adj M _ _).1 hadj
      rcases hclo x (by rw [hx1, hv]; exact mem_singleton_self v) with h | h
      · rw [hv, hx2] at h; exact hvw (mem_singleton.1 h).symm
      · rw [hx2] at h; exact h hwS
    obtain ⟨v, hv, w, hw, hadj⟩ := hconn c hc2
    obtain ⟨-, x, hx1, hx2⟩ := (toGraph_adj M _ _).1 hadj
    apply hcomp
    exact ⟨cls c, (hsub c).trans sdiff_subset, hc2, (card_le_card hcT).trans hTK, hclo,
      x, hx1 ▸ hv, hx2 ▸ hw⟩
  -- Step 6: e(U,T) ≥ |R'|
  have heUT : R'.card ≤ cmEdgeCount M U T := by
    by_cases hR'e : R' = ∅
    · rw [hR'e]; simp
    obtain ⟨c1, hc1⟩ := nonempty_iff_ne_empty.2 hR'e
    haveI : Nonempty (Fin n × Fin d) := ⟨(hedge c1 hc1).choose⟩
    choose! f hf using hedge
    unfold cmEdgeCount
    apply card_le_card_of_injOn f
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨(hf c hc).1, mem_biUnion.2 ⟨c, hc, (hf c hc).2⟩⟩
    · intro c hc c' hc' h
      exact huniq c c' _ (hf c hc).2 (h ▸ (hf c' hc').2)
  -- Step 7: e(S \ T, T) = e(U, T)
  have heq : cmEdgeCount M (S \ T) T = cmEdgeCount M U T := by
    unfold cmEdgeCount
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨⟨hxS, hxT⟩, hxT'⟩
      refine ⟨?_, hxT'⟩
      by_contra hxU
      obtain ⟨c₁, hc₁⟩ := hcov x.1 (mem_sdiff.2 ⟨hxS, hxU⟩)
      obtain ⟨c₂, hc₂R, hc₂⟩ := mem_biUnion.1 hxT'
      have hne' : x.1 ≠ (M.1 x).1 := fun h => hxT (h ▸ hxT')
      have hadj : G.Adj x.1 (M.1 x).1 := (toGraph_adj M _ _).2 ⟨hne', x, rfl, rfl⟩
      have h1 := hclosed c₁ _ hc₁ _ (hTW hxT') hadj
      have := huniq c₁ c₂ _ h1 hc₂
      subst this
      exact hxT (mem_biUnion.2 ⟨c₁, hc₂R, hc₁⟩)
    · rintro ⟨hxU, hxT'⟩
      exact ⟨⟨hU hxU, fun h => (mem_sdiff.1 (hTW h)).2 hxU⟩, hxT'⟩
  apply hcong
  exact ⟨U, T, hU, hTS, disjoint_left.2 (fun u hu hT' => (mem_sdiff.1 (hTW hT')).2 hu),
    by omega, hTK, heq, by omega⟩


lemma le_matchingNumber {V : Type*} [Fintype V] (H : SimpleGraph V) (Mt : H.Subgraph)
    (hMt : Mt.IsMatching) : Mt.edgeSet.ncard ≤ TuranMatching.Clique.matchingNumber H := by
  unfold TuranMatching.Clique.matchingNumber
  apply le_csSup
  · refine ⟨H.edgeSet.ncard, ?_⟩
    rintro m ⟨M', -, rfl⟩
    exact Set.ncard_le_ncard (SimpleGraph.Subgraph.edgeSet_subset M') (Set.toFinite _)
  · exact ⟨Mt, hMt, rfl⟩

/-- **Deterministic matching bound.** Unless a bad event occurs, `G[S]` has a matching missing at
most `|I| + 1` vertices of `S`. -/
theorem det_match (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K : ℕ) (hK : 2 ≤ K)
    (hS : 5 * K ≤ S.card) (hcut : ¬ CutE M K) (hcong : ¬ CongE M S K) (hcomp : ¬ CompE M S K) :
    S.card ≤ 2 * TuranMatching.Clique.matchingNumber
        ((AFIsingKS.toGraph M).induce (S : Set (Fin n))) +
      (isolatedSet (AFIsingKS.toGraph M) S).card + 1 := by
  set G := AFIsingKS.toGraph M with hG
  set H := G.induce (S : Set (Fin n)) with hH
  obtain ⟨Mt, U', hMt, hTB⟩ := BergeMatching.exists_tutte_berge H
  set K' := ((⊤ : H.Subgraph).deleteVerts U').coe with hK'
  have hverts : ∀ s : (S : Set (Fin n)), s ∈ ((⊤ : H.Subgraph).deleteVerts U').verts ↔ s ∉ U' := by
    intro s; simp [SimpleGraph.Subgraph.deleteVerts_verts]
  have hadj : ∀ a b : ((⊤ : H.Subgraph).deleteVerts U').verts, K'.Adj a b ↔ G.Adj a.1.1 b.1.1 := by
    intro a b
    have ha := (hverts a.1).1 a.2
    have hb := (hverts b.1).1 b.2
    simp [hK', SimpleGraph.Subgraph.deleteVerts_adj, ha, hb, hH]
  haveI : Fintype K'.ConnectedComponent := Fintype.ofFinite _
  set U : Finset (Fin n) := univ.filter (fun v => v ∈ Subtype.val '' U') with hUdef
  have hUcoe : (U : Set (Fin n)) = Subtype.val '' U' := by ext v; simp [hUdef]
  have hUcard : U.card = U'.ncard := by
    rw [← Set.ncard_coe_finset, hUcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hUS : U ⊆ S := by
    intro v hv
    have : v ∈ Subtype.val '' U' := (mem_filter.1 hv).2
    obtain ⟨s, -, rfl⟩ := this; exact s.2
  have hmemU : ∀ s : (S : Set (Fin n)), s.1 ∈ U ↔ s ∈ U' := by
    intro s; simp only [hUdef, mem_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨t, ht, hts⟩; rwa [Subtype.ext hts] at ht
    · intro h; exact ⟨s, h, rfl⟩
  set cls : K'.ConnectedComponent → Finset (Fin n) := fun c =>
    univ.filter (fun v => ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts,
      a.1.1 = v ∧ K'.connectedComponentMk a = c) with hcls
  have hmemcls : ∀ c v, v ∈ cls c ↔ ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts,
      a.1.1 = v ∧ K'.connectedComponentMk a = c := by
    intro c v; simp [hcls]
  have hvx : ∀ a b : ((⊤ : H.Subgraph).deleteVerts U').verts, a.1.1 = b.1.1 → a = b := by
    intro a b h; exact Subtype.ext (Subtype.ext h)
  have hmk : ∀ w ∈ S \ U, ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts, a.1.1 = w := by
    intro w hw
    obtain ⟨hwS, hwU⟩ := mem_sdiff.1 hw
    have hs : (⟨w, hwS⟩ : (S : Set (Fin n))) ∉ U' := fun h => hwU ((hmemU ⟨w, hwS⟩).2 h)
    exact ⟨⟨⟨w, hwS⟩, (hverts _).2 hs⟩, rfl⟩
  have hcore := core M S U hUS K hK hS cls
    (by
      intro c
      obtain ⟨a, rfl⟩ := c.exists_rep
      exact ⟨a.1.1, (hmemcls _ _).2 ⟨a, rfl, rfl⟩⟩)
    (by
      intro c c' hcc
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨a, ha, rfl⟩ := (hmemcls _ _).1 hv
      obtain ⟨b, hb, rfl⟩ := (hmemcls _ _).1 hv'
      exact hcc (by rw [hvx a b (ha.trans hb.symm)]))
    (by
      intro c v hv
      obtain ⟨a, rfl, -⟩ := (hmemcls _ _).1 hv
      refine mem_sdiff.2 ⟨a.1.2, fun h => ?_⟩
      exact (hverts a.1).1 a.2 ((hmemU a.1).1 h))
    (by
      intro w hw
      obtain ⟨a, rfl⟩ := hmk w hw
      exact ⟨K'.connectedComponentMk a, (hmemcls _ _).2 ⟨a, rfl, rfl⟩⟩)
    (by
      intro c v hv w hw hvw
      obtain ⟨a, rfl, rfl⟩ := (hmemcls _ _).1 hv
      obtain ⟨b, rfl⟩ := hmk w hw
      refine (hmemcls _ _).2 ⟨b, rfl, ?_⟩
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ((hadj a b).2 hvw)).symm)
    (by
      intro c hc
      obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.1 (by omega : 1 < (cls c).card)
      obtain ⟨a, rfl, hac⟩ := (hmemcls _ _).1 hv
      obtain ⟨b, rfl, hbc⟩ := (hmemcls _ _).1 hw
      have hab : a ≠ b := fun h => hvw (by rw [h])
      have hr : K'.Reachable a b := SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact absurd rfl hab
      | cons h q =>
        rename_i a'
        refine ⟨a.1.1, hv, a'.1.1, (hmemcls _ _).2 ⟨a', rfl, ?_⟩, (hadj _ _).1 h⟩
        rw [← hac]; exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h).symm)
    hcut hcong hcomp
  have hodd : BergeMatching.oddCount H U' ≤ Fintype.card K'.ConnectedComponent := by
    unfold BergeMatching.oddCount
    rw [← hK', ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hcardS : Nat.card (S : Set (Fin n)) = S.card := by simp
  have hν := le_matchingNumber H Mt hMt
  rw [hcardS] at hTB
  have hcore' : Fintype.card K'.ConnectedComponent ≤ U.card + (isolatedSet G S).card + 1 := hcore
  omega


lemma two_mul_ncard_le {V : Type*} [Fintype V] {G : SimpleGraph V} (Mt : G.Subgraph)
    (h : Mt.IsMatching) : 2 * Mt.edgeSet.ncard ≤ Fintype.card V := by
  have hfib : ∀ e : Mt.edgeSet, (h.toEdge ⁻¹' {e}).ncard = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      rw [h.toEdge_preimage_singleton he]
      apply Set.ncard_pair
      intro huv
      have : u = v := congrArg Subtype.val huv
      exact (Mt.adj_sub he).ne this
  have h1 : Fintype.card Mt.verts = ∑ e : Mt.edgeSet,
      ((univ : Finset Mt.verts).filter (fun v => h.toEdge v = e)).card :=
    card_eq_sum_card_fiberwise (fun v _ => mem_univ _)
  have h2 : ∀ e : Mt.edgeSet,
      ((univ : Finset Mt.verts).filter (fun v => h.toEdge v = e)).card = 2 := by
    intro e
    rw [← hfib e, ← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [sum_congr rfl (fun e _ => h2 e), sum_const, card_univ, smul_eq_mul] at h1
  have h3 : Mt.edgeSet.ncard = Fintype.card Mt.edgeSet := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h4 : Fintype.card Mt.verts ≤ Fintype.card V := Fintype.card_subtype_le _
  rw [h3]; omega

lemma two_mul_matchingNumber_le {V : Type*} [Fintype V] (H : SimpleGraph V) :
    2 * TuranMatching.Clique.matchingNumber H ≤ Fintype.card V := by
  unfold TuranMatching.Clique.matchingNumber
  have hne : ({m | ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} : Set ℕ).Nonempty :=
    ⟨_, ⊥, fun v hv => by simp at hv, rfl⟩
  have : sSup {m | ∃ M : H.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m} ≤
      Fintype.card V / 2 := by
    apply csSup_le hne
    rintro m ⟨M', hM', rfl⟩
    have := two_mul_ncard_le M' hM'; omega
  omega

/-- On the good event the realized loss is at most `2|I|`. -/
lemma matchLoss_le (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : S.card ≤ 2 * TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) +
      (isolatedSet G S).card + 1) :
    matchLoss G S ≤ 2 * ((isolatedSet G S).card : ℝ) := by
  unfold matchLoss
  have hK := two_mul_matchingNumber_le ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n)))
  have hc : Fintype.card (S : Set (Fin n)) = S.card := by simp
  rw [hc] at hK
  have : TuranMatching.Clique.matchingNumber ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) ≤
      TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) + (isolatedSet G S).card := by
    omega
  have : (TuranMatching.Clique.matchingNumber
      ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) : ℝ) ≤
      TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) +
        ((isolatedSet G S).card : ℝ) := by exact_mod_cast this
  linarith

lemma matchLoss_le_card (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    matchLoss G S ≤ S.card := by
  unfold matchLoss
  have hK := two_mul_matchingNumber_le ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n)))
  have hc : Fintype.card (S : Set (Fin n)) = S.card := by simp
  rw [hc] at hK
  have : (2 * TuranMatching.Clique.matchingNumber
      ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) : ℝ) ≤ S.card := by exact_mod_cast hK
  have : (0 : ℝ) ≤ TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) :=
    Nat.cast_nonneg _
  linarith

end RandRegSparse.T43


-- ===== SProd =====

namespace RandRegSparse.SP

open Finset Real
open scoped Classical

variable {n : ℕ}

/-- Product formula: the survival law is a product measure. -/
lemma sw_prod (p : ℝ) (a b : Fin n → ℝ) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        ((∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i) =
      ∏ i, (p * a i + (1 - p) * b i) := by
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  unfold SparseMatchingDesign.survivalWeight
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, compl_eq_univ_sdiff]
  ring

lemma sw_event (p : ℝ) (A B : Finset (Fin n)) (hAB : Disjoint A B) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (if A ⊆ S ∧ Disjoint B S then 1 else 0) = p ^ A.card * (1 - p) ^ B.card := by
  have h := sw_prod p (fun i => if i ∈ B then 0 else 1) (fun i => if i ∈ A then 0 else 1)
  have e1 : ∀ S : Finset (Fin n), ((∏ i ∈ S, (if i ∈ B then (0 : ℝ) else 1)) *
      ∏ i ∈ Sᶜ, (if i ∈ A then (0 : ℝ) else 1)) = if A ⊆ S ∧ Disjoint B S then 1 else 0 := by
    intro S
    by_cases hc : A ⊆ S ∧ Disjoint B S
    · rw [if_pos hc]
      rw [prod_eq_one, prod_eq_one, mul_one]
      · intro i hi; rw [if_neg]; exact fun hiA => (mem_compl.1 hi) (hc.1 hiA)
      · intro i hi; rw [if_neg]; exact fun hiB => disjoint_left.1 hc.2 hiB hi
    · rw [if_neg hc]
      rcases not_and_or.1 hc with h1 | h2
      · rcases not_subset.1 h1 with ⟨i, hiA, hiS⟩
        rw [prod_eq_zero (i := i) (mem_compl.2 hiS) (by rw [if_pos hiA]), mul_zero]
      · rcases not_disjoint_iff.1 h2 with ⟨i, hiB, hiS⟩
        rw [prod_eq_zero (i := i) hiS (by rw [if_pos hiB]), zero_mul]
  simp_rw [e1] at h
  rw [h]
  have e2 : ∀ i, p * (if i ∈ B then (0 : ℝ) else 1) + (1 - p) * (if i ∈ A then 0 else 1) =
      (if i ∈ A then p else 1) * (if i ∈ B then 1 - p else 1) := by
    intro i
    by_cases hA : i ∈ A
    · have hB : i ∉ B := disjoint_left.1 hAB hA
      simp [hA, hB]
    · by_cases hB : i ∈ B <;> simp [hA, hB]
  simp_rw [e2]
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem]
  simp

/-- Exponential moment of `|S ∩ T|`. -/
lemma sw_mgf_sub (p x : ℝ) (T : Finset (Fin n)) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S * x ^ (S ∩ T).card =
      (p * x + (1 - p)) ^ T.card := by
  have h := sw_prod p (fun i => if i ∈ T then x else 1) (fun _ => 1)
  have e1 : ∀ S : Finset (Fin n), ((∏ i ∈ S, (if i ∈ T then x else 1)) *
      ∏ i ∈ Sᶜ, (fun _ => (1 : ℝ)) i) = x ^ (S ∩ T).card := by
    intro S
    simp only [prod_const_one, mul_one]
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter]
  simp_rw [e1] at h
  rw [h]
  have e2 : ∀ i, p * (if i ∈ T then x else 1) + (1 - p) * 1 =
      if i ∈ T then p * x + (1 - p) else 1 := by
    intro i; split_ifs <;> ring
  simp_rw [e2]
  rw [prod_ite_mem, univ_inter, prod_const]

lemma sw_nonneg' (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    0 ≤ SparseMatchingDesign.survivalWeight n p S := by
  unfold SparseMatchingDesign.survivalWeight
  have : 0 ≤ 1 - p := by linarith
  positivity

/-- Lower-tail Chernoff bound for `|S ∩ T|`. -/
lemma chernoff_sub (p η : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (T : Finset (Fin n)) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => ((S ∩ T).card : ℝ) < (1 - η) * p * T.card),
      SparseMatchingDesign.survivalWeight n p S ≤ exp (-(p * T.card * η ^ 2 / 4)) := by
  set lam := η / 2 with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam ≤ 1 / 2 := by linarith
  set a := (1 - η) * p * T.card
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => ((S ∩ T).card : ℝ) < a),
      SparseMatchingDesign.survivalWeight n p S ≤
      ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (exp (lam * a) * exp (-lam) ^ (S ∩ T).card) := by
    rw [sum_filter]
    refine sum_le_sum fun S _ => ?_
    have hw := sw_nonneg' p hp0.le hp1 S
    split_ifs with h
    · rw [← exp_nat_mul, ← exp_add]
      have : 1 ≤ exp (lam * a + (S ∩ T).card * -lam) := one_le_exp (by nlinarith)
      nlinarith
    · positivity
  have h2 : ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (exp (lam * a) * exp (-lam) ^ (S ∩ T).card) =
      exp (lam * a) * (p * exp (-lam) + (1 - p)) ^ T.card := by
    rw [← sw_mgf_sub, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    ring
  have h3 : p * exp (-lam) + (1 - p) ≤ exp (-(p * (lam - lam ^ 2))) := by
    have hb := abs_exp_sub_one_sub_id_le (x := -lam) (by rw [abs_neg, abs_of_pos hl0]; linarith)
    have hb' : exp (-lam) ≤ 1 - lam + lam ^ 2 := by
      have := (abs_le.1 hb).2; nlinarith
    have := add_one_le_exp (-(p * (lam - lam ^ 2)))
    nlinarith
  have h4 : (p * exp (-lam) + (1 - p)) ^ T.card ≤ exp (-(p * (lam - lam ^ 2))) ^ T.card :=
    pow_le_pow_left₀ (by have := exp_pos (-lam); nlinarith) h3 _
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ exp (lam * a) * exp (-(p * (lam - lam ^ 2))) ^ T.card :=
        mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    _ = exp (lam * a - T.card * (p * (lam - lam ^ 2))) := by
        rw [← exp_nat_mul, ← exp_add]; ring_nf
    _ = exp (-(p * T.card * η ^ 2 / 4)) := by
        congr 1; rw [hlam]; simp only [a]; ring

end RandRegSparse.SP


-- ===== ConnCount =====

namespace RandRegSparse.SP

open Finset Real
open scoped Classical

variable {n : ℕ}

/-- `X` is connected in `G`: it has no split into two nonempty parts without edges between them. -/
def Conn (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ A ⊆ X, A.Nonempty → (X \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ X \ A, G.Adj a b

/-- The outer vertex boundary of `X`. -/
noncomputable def bd (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun w => w ∉ X ∧ ∃ x ∈ X, G.Adj x w)

lemma disjoint_bd (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Disjoint X (bd G X) := by
  rw [disjoint_left]; intro w hw hb; exact (mem_filter.1 hb).2.1 hw

lemma conn_sub (G : SimpleGraph (Fin n)) {X X' S : Finset (Fin n)} (hX' : Conn G X') {v : Fin n}
    (hv : v ∈ X) (hv' : v ∈ X') (hX'S : X' ⊆ S) (hbd : Disjoint (bd G X) S) : X' ⊆ X := by
  by_contra hne
  have h1 : (X' ∩ X).Nonempty := ⟨v, mem_inter.2 ⟨hv', hv⟩⟩
  have h2 : (X' \ (X' ∩ X)).Nonempty := by
    rcases not_subset.1 hne with ⟨w, hw, hwX⟩
    exact ⟨w, mem_sdiff.2 ⟨hw, fun h => hwX (mem_inter.1 h).2⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hX' _ inter_subset_left h1 h2
  have hbX : b ∉ X := fun h => (mem_sdiff.1 hb).2 (mem_inter.2 ⟨(mem_sdiff.1 hb).1, h⟩)
  have hbbd : b ∈ bd G X := mem_filter.2 ⟨mem_univ _, hbX, a, (mem_inter.1 ha).2, hab⟩
  exact disjoint_left.1 hbd hbbd (hX'S (mem_sdiff.1 hb).1)

/-- Weighted count of connected sets containing a vertex. -/
lemma conn_weight_le_one (G : SimpleGraph (Fin n)) (v : Fin n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => Conn G X ∧ v ∈ X),
      t ^ X.card * (1 - t) ^ (bd G X).card ≤ 1 := by
  have hw := sw_nonneg' (n := n) t ht0 ht1
  have hterm : ∀ X : Finset (Fin n), t ^ X.card * (1 - t) ^ (bd G X).card =
      ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n t S *
        (if X ⊆ S ∧ Disjoint (bd G X) S then 1 else 0) := fun X =>
    (sw_event t X (bd G X) (disjoint_bd G X)).symm
  simp_rw [hterm]
  rw [sum_comm]
  have hsum1 : ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n t S = 1 := by
    have h := sw_prod (n := n) t (fun _ => 1) (fun _ => 1)
    simp only [prod_const_one, mul_one] at h
    rw [h]; simp
  calc ∑ S : Finset (Fin n), ∑ X ∈ univ.filter (fun X : Finset (Fin n) => Conn G X ∧ v ∈ X),
        SparseMatchingDesign.survivalWeight n t S *
          (if X ⊆ S ∧ Disjoint (bd G X) S then (1 : ℝ) else 0)
      ≤ ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n t S * 1 := by
        refine sum_le_sum fun S _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hw S)
        rw [sum_boole]
        have : ((univ.filter (fun X : Finset (Fin n) => Conn G X ∧ v ∈ X)).filter
            (fun X => X ⊆ S ∧ Disjoint (bd G X) S)).card ≤ 1 := by
          rw [card_le_one]
          intro X hX X' hX'
          simp only [mem_filter, mem_univ, true_and] at hX hX'
          exact Subset.antisymm (conn_sub G hX.1.1 hX'.1.2 hX.1.2 hX.2.1 hX'.2.2)
            (conn_sub G hX'.1.1 hX.1.2 hX'.1.2 hX'.2.1 hX.2.2)
        exact_mod_cast this
    _ = 1 := by simp only [mul_one]; exact hsum1

lemma bd_card_le (G : SimpleGraph (Fin n)) (d : ℕ) (hdeg : ∀ v, (G.neighborFinset v).card ≤ d)
    (X : Finset (Fin n)) : (bd G X).card ≤ d * X.card := by
  have : bd G X ⊆ X.biUnion (fun x => G.neighborFinset x) := by
    intro w hw
    obtain ⟨-, -, x, hx, hxw⟩ := mem_filter.1 hw
    exact mem_biUnion.2 ⟨x, hx, (G.mem_neighborFinset x w).2 hxw⟩
  calc (bd G X).card ≤ (X.biUnion (fun x => G.neighborFinset x)).card := card_le_card this
    _ ≤ ∑ x ∈ X, (G.neighborFinset x).card := card_biUnion_le
    _ ≤ ∑ x ∈ X, d := sum_le_sum fun x _ => hdeg x
    _ = d * X.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Number of connected sets: `∑_{X ∋ v connected} c^|X| ≤ 1` with `c = t (1-t)^d`. -/
lemma conn_count (G : SimpleGraph (Fin n)) (d : ℕ) (hdeg : ∀ v, (G.neighborFinset v).card ≤ d)
    (v : Fin n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ X ∈ univ.filter (fun X : Finset (Fin n) => Conn G X ∧ v ∈ X),
      (t * (1 - t) ^ d) ^ X.card ≤ 1 := by
  refine le_trans (sum_le_sum fun X _ => ?_) (conn_weight_le_one G v t ht0 ht1)
  rw [mul_pow, ← pow_mul]
  have h1 : 0 ≤ 1 - t := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 _)
  exact pow_le_pow_of_le_one h1 (by linarith) (bd_card_le G d hdeg X)

end RandRegSparse.SP


-- ===== Det4a =====

namespace RandRegSparse.T4a

open Finset RandRegSparse.T43
open scoped Classical

variable {n d : ℕ}

/-- Number of small sets with at least as many (multi)edges as vertices. -/
noncomputable def cycCnt (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K₀ : ℕ) : ℕ :=
  (S.powerset.filter (fun C => 3 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C)).card

lemma wit_count {ι : Type*} (G : SimpleGraph (Fin n)) (S U : Finset (Fin n))
    (cls : ι → Finset (Fin n)) (W : Finset ι)
    (hdisj : ∀ c ∈ W, ∀ c' ∈ W, c ≠ c' → Disjoint (cls c) (cls c'))
    (hsub : ∀ c ∈ W, cls c ⊆ S \ U)
    (hclosed : ∀ c ∈ W, ∀ v ∈ cls c, ∀ w ∈ S \ U, G.Adj v w → w ∈ cls c)
    (Jw Ow : ι → Finset (Fin n)) (hJ : ∀ c ∈ W, Jw c ⊆ cls c)
    (hO : ∀ c ∈ W, (Ow c).card + 1 ≤ (Jw c).card)
    (hnb : ∀ c ∈ W, ∀ v ∈ Jw c, ∀ w ∈ cls c, G.Adj v w → w ∈ Ow c) :
    (S.filter (fun w => ∃ v ∈ W.biUnion Jw, G.Adj v w)).card + W.card ≤
      U.card + (W.biUnion Jw).card := by
  have h1 : S.filter (fun w => ∃ v ∈ W.biUnion Jw, G.Adj v w) ⊆ U ∪ W.biUnion Ow := by
    intro w hw
    obtain ⟨hwS, v, hv, hvw⟩ := mem_filter.1 hw
    obtain ⟨c, hc, hvc⟩ := mem_biUnion.1 hv
    by_cases hwU : w ∈ U
    · exact mem_union_left _ hwU
    · refine mem_union_right _ (mem_biUnion.2 ⟨c, hc, ?_⟩)
      have hw' : w ∈ S \ U := mem_sdiff.2 ⟨hwS, hwU⟩
      exact hnb c hc v hvc w (hclosed c hc v (hJ c hc hvc) w hw' hvw) hvw
  have h2 : (W.biUnion Jw).card = ∑ c ∈ W, (Jw c).card := by
    rw [card_biUnion]
    intro c hc c' hc' hcc
    exact disjoint_of_subset_left (hJ c hc) (disjoint_of_subset_right (hJ c' hc') (hdisj c hc c' hc' hcc))
  have h3 : (U ∪ W.biUnion Ow).card ≤ U.card + ∑ c ∈ W, (Ow c).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  have h4 : ∑ c ∈ W, ((Ow c).card + 1) ≤ ∑ c ∈ W, (Jw c).card := sum_le_sum hO
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h4
  have := card_le_card h1
  omega

/-- Degree sum inside a set is bounded by the internal socket count. -/
lemma deg_sum_le (M : AFIsingKS.Matching n d) (C : Finset (Fin n)) :
    ∑ v ∈ C, (C.filter (fun w => (AFIsingKS.toGraph M).Adj v w)).card ≤ cmEdgeCount M C C := by
  unfold cmEdgeCount
  rw [card_eq_sum_card_fiberwise (f := fun x : Fin n × Fin d => x.1) (t := C)
    (fun x hx => (mem_filter.1 hx).2.1)]
  refine sum_le_sum fun v hv => ?_
  -- choose a socket for each neighbour
  have hch : ∀ w ∈ C.filter (fun w => (AFIsingKS.toGraph M).Adj v w),
      ∃ x : Fin n × Fin d, x.1 = v ∧ (M.1 x).1 = w := by
    intro w hw
    exact ((toGraph_adj M v w).1 (mem_filter.1 hw).2).2
  rcases (C.filter (fun w => (AFIsingKS.toGraph M).Adj v w)).eq_empty_or_nonempty with he | ⟨w0, hw0⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  haveI : Nonempty (Fin n × Fin d) := ⟨(hch w0 hw0).choose⟩
  choose! f hf using hch
  refine card_le_card_of_injOn f ?_ ?_
  · intro w hw
    have := hf w hw
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, this.1⟩
    · rw [this.1]; exact hv
    · rw [this.2]; exact (mem_filter.1 hw).1
  · intro w hw w' hw' h
    have h1 := (hf w hw).2
    have h2 := (hf w' hw').2
    rw [← h1, ← h2, h]

/-- **Deterministic bound for constant degree.** The deficiency of `G[S]` is at most the number of
isolated vertices, plus the surplus of an independent set `J` of non-isolated vertices, plus the
number of small cyclic sets, plus `|S|/K₀`. -/
theorem det_a (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    ∃ J : Finset (Fin n), J ⊆ S ∧ (∀ v ∈ J, ∀ w ∈ J, ¬ (AFIsingKS.toGraph M).Adj v w) ∧
      (∀ v ∈ J, ∃ w ∈ S, (AFIsingKS.toGraph M).Adj v w) ∧
      S.card + (S.filter (fun w => ∃ v ∈ J, (AFIsingKS.toGraph M).Adj v w)).card ≤
        2 * TuranMatching.Clique.matchingNumber
            ((AFIsingKS.toGraph M).induce (S : Set (Fin n))) +
          (isolatedSet (AFIsingKS.toGraph M) S).card + J.card + cycCnt M S K₀ + S.card / K₀ := by
  set G := AFIsingKS.toGraph M with hG
  set H := G.induce (S : Set (Fin n)) with hH
  obtain ⟨Mt, U', hMt, hTB⟩ := BergeMatching.exists_tutte_berge H
  set K' := ((⊤ : H.Subgraph).deleteVerts U').coe with hK'
  have hverts : ∀ s : (S : Set (Fin n)), s ∈ ((⊤ : H.Subgraph).deleteVerts U').verts ↔ s ∉ U' := by
    intro s; simp [SimpleGraph.Subgraph.deleteVerts_verts]
  have hadj : ∀ a b : ((⊤ : H.Subgraph).deleteVerts U').verts, K'.Adj a b ↔ G.Adj a.1.1 b.1.1 := by
    intro a b
    have ha := (hverts a.1).1 a.2
    have hb := (hverts b.1).1 b.2
    simp [hK', SimpleGraph.Subgraph.deleteVerts_adj, ha, hb, hH]
  haveI : Fintype K'.ConnectedComponent := Fintype.ofFinite _
  set U : Finset (Fin n) := univ.filter (fun v => v ∈ Subtype.val '' U') with hUdef
  have hUcoe : (U : Set (Fin n)) = Subtype.val '' U' := by ext v; simp [hUdef]
  have hUcard : U.card = U'.ncard := by
    rw [← Set.ncard_coe_finset, hUcoe, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hmemU : ∀ s : (S : Set (Fin n)), s.1 ∈ U ↔ s ∈ U' := by
    intro s; simp only [hUdef, mem_filter, mem_univ, true_and, Set.mem_image]
    constructor
    · rintro ⟨t, ht, hts⟩; rwa [Subtype.ext hts] at ht
    · intro h; exact ⟨s, h, rfl⟩
  set cls : K'.ConnectedComponent → Finset (Fin n) := fun c =>
    (univ.filter (fun a => K'.connectedComponentMk a = c)).image (fun a => a.1.1) with hcls
  have hmemcls : ∀ c v, v ∈ cls c ↔ ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts,
      K'.connectedComponentMk a = c ∧ a.1.1 = v := by
    intro c v; simp [hcls]
  have hvx : ∀ a b : ((⊤ : H.Subgraph).deleteVerts U').verts, a.1.1 = b.1.1 → a = b := by
    intro a b h; exact Subtype.ext (Subtype.ext h)
  have hinj : Function.Injective
      (fun a : ((⊤ : H.Subgraph).deleteVerts U').verts => a.1.1) := fun a b h => hvx a b h
  have hmk : ∀ w ∈ S \ U, ∃ a : ((⊤ : H.Subgraph).deleteVerts U').verts, a.1.1 = w := by
    intro w hw
    obtain ⟨hwS, hwU⟩ := mem_sdiff.1 hw
    have hs : (⟨w, hwS⟩ : (S : Set (Fin n))) ∉ U' := fun h => hwU ((hmemU ⟨w, hwS⟩).2 h)
    exact ⟨⟨⟨w, hwS⟩, (hverts _).2 hs⟩, rfl⟩
  have hdisj : ∀ c c', c ≠ c' → Disjoint (cls c) (cls c') := by
    intro c c' hcc
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := (hmemcls _ _).1 hv
    obtain ⟨b, hb, hab⟩ := (hmemcls _ _).1 hv'
    exact hcc (by rw [← ha, ← hb, hvx b a hab])
  have hsub : ∀ c, cls c ⊆ S \ U := by
    intro c v hv
    obtain ⟨a, -, rfl⟩ := (hmemcls _ _).1 hv
    refine mem_sdiff.2 ⟨a.1.2, fun h => ?_⟩
    exact (hverts a.1).1 a.2 ((hmemU a.1).1 h)
  have hclosed : ∀ c, ∀ v ∈ cls c, ∀ w ∈ S \ U, G.Adj v w → w ∈ cls c := by
    intro c v hv w hw hvw
    obtain ⟨a, rfl, rfl⟩ := (hmemcls _ _).1 hv
    obtain ⟨b, rfl⟩ := hmk w hw
    refine (hmemcls _ _).2 ⟨b, ?_, rfl⟩
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ((hadj a b).2 hvw)).symm
  have hcardcls : ∀ c, (cls c).card = Nat.card c := by
    intro c
    rw [hcls, card_image_of_injective _ hinj, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  -- every vertex of a class with at least two vertices has a neighbour in `S`
  have hnbr : ∀ c, 2 ≤ (cls c).card → ∀ v ∈ cls c, ∃ w ∈ S, G.Adj v w := by
    intro c hc v hv
    obtain ⟨a, hac, rfl⟩ := (hmemcls _ _).1 hv
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < (cls c).card) a.1.1
    obtain ⟨b, hbc, rfl⟩ := (hmemcls _ _).1 hw
    have hab : a ≠ b := fun h => hwv (by rw [h])
    have hr : K'.Reachable a b := SimpleGraph.ConnectedComponent.exact (hac.trans hbc.symm)
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact absurd rfl hab
    | cons h q =>
      rename_i a'
      exact ⟨a'.1.1, a'.1.2, (hadj _ _).1 h⟩
  -- vertices of a component as elements of the component's type
  have hto : ∀ (c : K'.ConnectedComponent) v, v ∈ cls c → ∃ a : c, a.1.1.1 = v := by
    intro c v hv
    obtain ⟨a, hac, rfl⟩ := (hmemcls _ _).1 hv
    exact ⟨⟨a, hac⟩, rfl⟩
  have hfrom : ∀ (c : K'.ConnectedComponent) (a : c), a.1.1.1 ∈ cls c := by
    intro c a
    exact (hmemcls _ _).2 ⟨a.1, a.2, rfl⟩
  have hvx' : ∀ (c : K'.ConnectedComponent) (a b : c), a.1.1.1 = b.1.1.1 → a = b := by
    intro c a b h; exact Subtype.ext (hvx a.1 b.1 h)
  -- tree witnesses
  have htreew : ∀ c : K'.ConnectedComponent, Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c → Odd (cls c).card →
      ∃ Jc Oc : Finset (Fin n), Jc ⊆ cls c ∧ Oc.card + 1 ≤ Jc.card ∧
        (∀ v ∈ Jc, ∀ w ∈ cls c, G.Adj v w → w ∈ Oc) ∧ (∀ v ∈ Jc, ∀ w ∈ Jc, ¬ G.Adj v w) := by
    intro c ht hodd
    have hT : c.toSimpleGraph.IsTree :=
      (SimpleGraph.isTree_iff_connected_and_card).2 ⟨c.connected_toSimpleGraph, ht⟩
    obtain ⟨χ⟩ := hT.colorable_two
    set A : Fin 2 → Finset (Fin n) := fun i =>
      (univ.filter (fun a : c => χ a = i)).image (fun a => a.1.1.1) with hAdef
    have hA : ∀ i v, v ∈ A i ↔ ∃ a : c, χ a = i ∧ a.1.1.1 = v := by
      intro i v; simp [hAdef]
    have hAsub : ∀ i, A i ⊆ cls c := by
      intro i v hv
      obtain ⟨a, -, rfl⟩ := (hA i v).1 hv
      exact hfrom c a
    have hadjc : ∀ a b : c, G.Adj a.1.1.1 b.1.1.1 → c.toSimpleGraph.Adj a b := by
      intro a b h
      exact (hadj a.1 b.1).2 h
    have hcol : ∀ a b : c, G.Adj a.1.1.1 b.1.1.1 → χ a ≠ χ b := fun a b h => χ.valid (hadjc a b h)
    have hind : ∀ i, ∀ v ∈ A i, ∀ w ∈ A i, ¬ G.Adj v w := by
      intro i v hv w hw hvw
      obtain ⟨a, ha, rfl⟩ := (hA i _).1 hv
      obtain ⟨b, hb, rfl⟩ := (hA i _).1 hw
      exact hcol a b hvw (ha.trans hb.symm)
    have hother : ∀ i j : Fin 2, i ≠ j → ∀ v ∈ A i, ∀ w ∈ cls c, G.Adj v w → w ∈ A j := by
      intro i j hij v hv w hw hvw
      obtain ⟨a, ha, rfl⟩ := (hA i _).1 hv
      obtain ⟨b, rfl⟩ := hto c w hw
      refine (hA j _).2 ⟨b, ?_, rfl⟩
      have h1 := hcol a b hvw
      rw [ha] at h1
      have key : ∀ x i j : Fin 2, i ≠ x → i ≠ j → x = j := by decide
      exact key _ _ _ h1 hij
    have hunion : cls c = A 0 ∪ A 1 := by
      ext v
      constructor
      · intro hv
        obtain ⟨a, rfl⟩ := hto c v hv
        have : χ a = 0 ∨ χ a = 1 := by
          have key : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
          exact key _
        rcases this with h | h
        · exact mem_union_left _ ((hA 0 _).2 ⟨a, h, rfl⟩)
        · exact mem_union_right _ ((hA 1 _).2 ⟨a, h, rfl⟩)
      · intro hv
        rcases mem_union.1 hv with h | h
        · exact hAsub 0 h
        · exact hAsub 1 h
    have hAdisj : Disjoint (A 0) (A 1) := by
      rw [disjoint_left]
      intro v h0 h1
      obtain ⟨a, ha, rfl⟩ := (hA 0 _).1 h0
      obtain ⟨b, hb, hab⟩ := (hA 1 _).1 h1
      have := hvx' c b a hab
      rw [this, ha] at hb
      exact absurd hb (by decide)
    have hsum : (A 0).card + (A 1).card = (cls c).card := by
      rw [hunion, card_union_of_disjoint hAdisj]
    have hne : (A 0).card ≠ (A 1).card := by
      intro h
      rw [← hsum, h] at hodd
      exact (Nat.not_odd_iff_even.2 ⟨_, rfl⟩) hodd
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨A 1, A 0, hAsub 1, by omega, hother 1 0 (by decide), hind 1⟩
    · exact ⟨A 0, A 1, hAsub 0, by omega, hother 0 1 (by decide), hind 0⟩
  -- cyclic components have many internal sockets
  have hcycw : ∀ c : K'.ConnectedComponent, ¬ (Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c) →
      2 * (cls c).card ≤ cmEdgeCount M (cls c) (cls c) := by
    intro c hnt
    have h1 := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    have h2 : Nat.card c ≤ Nat.card c.toSimpleGraph.edgeSet := by omega
    have h3 : ∑ a : c, c.toSimpleGraph.degree a = 2 * c.toSimpleGraph.edgeFinset.card :=
      c.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have h4 : c.toSimpleGraph.edgeFinset.card = Nat.card c.toSimpleGraph.edgeSet := by
      rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    have h5 : ∀ a : c, c.toSimpleGraph.degree a ≤
        ((cls c).filter (fun w => G.Adj a.1.1.1 w)).card := by
      intro a
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine card_le_card_of_injOn (fun b => b.1.1.1) ?_ ?_
      · intro b hb
        simp only [coe_filter, Set.mem_setOf_eq]
        rw [mem_coe, SimpleGraph.mem_neighborFinset] at hb
        exact ⟨hfrom c b, (hadj a.1 b.1).1 hb⟩
      · intro b _ b' _ h; exact hvx' c b b' h
    have h6 : ∑ a : c, ((cls c).filter (fun w => G.Adj a.1.1.1 w)).card =
        ∑ v ∈ cls c, ((cls c).filter (fun w => G.Adj v w)).card := by
      have him : cls c = (univ : Finset c).image (fun a => a.1.1.1) := by
        ext v; constructor
        · intro hv; obtain ⟨a, rfl⟩ := hto c v hv; exact mem_image.2 ⟨a, mem_univ _, rfl⟩
        · intro hv; obtain ⟨a, -, rfl⟩ := mem_image.1 hv; exact hfrom c a
      set f : Fin n → ℕ := fun v => ((cls c).filter (fun w => G.Adj v w)).card with hf
      have := sum_image (f := f) (s := (univ : Finset c)) (g := fun a => a.1.1.1)
        (fun a _ b _ h => hvx' c a b h)
      rw [← him] at this
      exact this.symm
    have h7 : ∑ v ∈ cls c, ((cls c).filter (fun w => G.Adj v w)).card ≤
        cmEdgeCount M (cls c) (cls c) := deg_sum_le M (cls c)
    have h8 : ∑ a : c, c.toSimpleGraph.degree a ≤
        ∑ a : c, ((cls c).filter (fun w => G.Adj a.1.1.1 w)).card := sum_le_sum fun a _ => h5 a
    rw [hcardcls c]
    omega
  have hcardS : Nat.card (S : Set (Fin n)) = S.card := by simp
  rw [hcardS] at hTB
  have hν := le_matchingNumber H Mt hMt
  set I := isolatedSet G S with hI
  set O := (univ : Finset K'.ConnectedComponent).filter (fun c => Odd (cls c).card) with hO
  have hodd : BergeMatching.oddCount H U' = O.card := by
    unfold BergeMatching.oddCount
    rw [← hK', ← Set.ncard_coe_finset]
    congr 1
    ext c
    simp only [SimpleGraph.oddComponents, Set.mem_setOf_eq, hO, coe_filter,
      mem_univ, true_and]
    rw [hcardcls c]
    rfl
  have hpos : ∀ c ∈ O, 1 ≤ (cls c).card := fun c hc => (mem_filter.1 hc).2.pos
  -- generic: number of classes in a subfamily times a lower bound ≤ size of the union
  have hfam : ∀ (T : Finset K'.ConnectedComponent) (X : Finset (Fin n)) (k : ℕ),
      (∀ c ∈ T, cls c ⊆ X) → (∀ c ∈ T, k ≤ (cls c).card) → T.card * k ≤ X.card := by
    intro T X k hX hk
    have h1 : (T.biUnion cls).card = ∑ c ∈ T, (cls c).card := by
      rw [card_biUnion]; intro c _ c' _ hcc; exact hdisj c c' hcc
    have h2 : (T.biUnion cls).card ≤ X.card := card_le_card (biUnion_subset.2 hX)
    have h3 : ∑ c ∈ T, k ≤ ∑ c ∈ T, (cls c).card := sum_le_sum hk
    rw [sum_const, smul_eq_mul] at h3
    omega
  set R1 := O.filter (fun c => ¬ cls c ⊆ I) with hR1
  set Siso := O.filter (fun c => cls c ⊆ I) with hSiso
  set Sbig := R1.filter (fun c => K₀ < (cls c).card) with hSbig
  set R2 := R1.filter (fun c => ¬ K₀ < (cls c).card) with hR2
  set Satt := R2.filter (fun c => (cls c).card = 1) with hSatt
  set R3 := R2.filter (fun c => ¬ (cls c).card = 1) with hR3
  set Stree := R3.filter (fun (c : K'.ConnectedComponent) => Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c) with hStree
  set Scyc := R3.filter (fun (c : K'.ConnectedComponent) => ¬ (Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c)) with hScyc
  have e1 := card_filter_add_card_filter_not (s := O) (fun c => cls c ⊆ I)
  have e2 := card_filter_add_card_filter_not (s := R1) (fun c => K₀ < (cls c).card)
  have e3 := card_filter_add_card_filter_not (s := R2) (fun c => (cls c).card = 1)
  have e4 := card_filter_add_card_filter_not (s := R3)
    (fun (c : K'.ConnectedComponent) => Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c)
  rw [← hSiso, ← hR1] at e1
  rw [← hSbig, ← hR2] at e2
  rw [← hSatt, ← hR3] at e3
  rw [← hStree, ← hScyc] at e4
  have mR1 : ∀ c ∈ R1, c ∈ O ∧ ¬ cls c ⊆ I := fun c hc => mem_filter.1 hc
  have mR2 : ∀ c ∈ R2, c ∈ R1 ∧ (cls c).card ≤ K₀ := fun c hc =>
    ⟨(mem_filter.1 hc).1, Nat.le_of_not_lt (mem_filter.1 hc).2⟩
  have mR3 : ∀ c ∈ R3, c ∈ R2 ∧ (cls c).card ≠ 1 := fun c hc => mem_filter.1 hc
  -- bounds
  have bIso : Siso.card ≤ I.card := by
    have := hfam Siso I 1 (fun c hc => (mem_filter.1 hc).2)
      (fun c hc => hpos c (mem_filter.1 hc).1)
    omega
  have bBig : Sbig.card ≤ S.card / K₀ := by
    have := hfam Sbig S (K₀ + 1) (fun c _ => (hsub c).trans sdiff_subset)
      (fun c hc => (mem_filter.1 hc).2)
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have bCyc : Scyc.card ≤ cycCnt M S K₀ := by
    unfold cycCnt
    have hinjOn : Set.InjOn cls Scyc := by
      intro c hc c' hc' h
      by_contra hne
      have hd := hdisj c c' hne
      rw [h, disjoint_self_iff_empty] at hd
      have := hpos c' (mR1 _ (mR2 _ (mR3 _ (mem_filter.1 hc').1).1).1).1
      rw [hd, card_empty] at this
      omega
    rw [← card_image_of_injOn hinjOn]
    refine card_le_card ?_
    intro C hC
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hC
    obtain ⟨hc3, hnt⟩ := mem_filter.1 hc
    obtain ⟨hc2, hne1⟩ := mR3 c hc3
    obtain ⟨hc1, hle⟩ := mR2 c hc2
    obtain ⟨hcO, -⟩ := mR1 c hc1
    have hoddc : Odd (cls c).card := (mem_filter.1 hcO).2
    refine mem_filter.2 ⟨mem_powerset.2 ((hsub c).trans sdiff_subset), ?_, hle, hcycw c hnt⟩
    obtain ⟨k, hk⟩ := hoddc
    omega
  -- witnesses
  set W := Satt ∪ Stree with hW
  have hWdisj : Disjoint Satt Stree := by
    rw [disjoint_left]
    intro c h1 h2
    exact (mR3 c (mem_filter.1 h2).1).2 (mem_filter.1 h1).2
  have hWcard : W.card = Satt.card + Stree.card := card_union_of_disjoint hWdisj
  have hWR1 : ∀ c ∈ W, c ∈ R1 := by
    intro c hc
    rcases mem_union.1 hc with h | h
    · exact (mR2 c (mem_filter.1 h).1).1
    · exact (mR2 c (mR3 c (mem_filter.1 h).1).1).1
  have hwit : ∀ c ∈ W, ∃ Jc Oc : Finset (Fin n), Jc ⊆ cls c ∧ Oc.card + 1 ≤ Jc.card ∧
      (∀ v ∈ Jc, ∀ w ∈ cls c, G.Adj v w → w ∈ Oc) ∧ (∀ v ∈ Jc, ∀ w ∈ Jc, ¬ G.Adj v w) := by
    intro c hc
    rcases mem_union.1 hc with h | h
    · have h1 : (cls c).card = 1 := (mem_filter.1 h).2
      obtain ⟨v, hv⟩ := card_eq_one.1 h1
      refine ⟨cls c, ∅, subset_rfl, by rw [h1]; simp, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [hv, mem_singleton] at hx hy
        subst hx hy; exact absurd hxy (G.irrefl)
      · intro x hx y hy hxy
        rw [hv, mem_singleton] at hx hy
        subst hx hy; exact G.irrefl hxy
    · obtain ⟨hc3, htr⟩ := mem_filter.1 h
      have hcO := (mR1 c (mR2 c (mR3 c hc3).1).1).1
      exact htreew c htr (mem_filter.1 hcO).2
  choose! Jw Ow hJw using hwit
  set J := W.biUnion Jw with hJ
  have hJcls : ∀ v ∈ J, ∃ c ∈ W, v ∈ Jw c ∧ v ∈ cls c := by
    intro v hv
    obtain ⟨c, hc, hvc⟩ := mem_biUnion.1 hv
    exact ⟨c, hc, hvc, (hJw c hc).1 hvc⟩
  have hwc := wit_count G S U cls W (fun c _ c' _ h => hdisj c c' h) (fun c _ => hsub c)
    (fun c _ => hclosed c) Jw Ow (fun c hc => (hJw c hc).1) (fun c hc => (hJw c hc).2.1)
    (fun c hc => (hJw c hc).2.2.1)
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, -, -, hvc⟩ := hJcls v hv
    exact (mem_sdiff.1 (hsub c hvc)).1
  · intro v hv w hw hvw
    obtain ⟨c, hc, hvJ, hvc⟩ := hJcls v hv
    obtain ⟨c', hc', hwJ, hwc'⟩ := hJcls w hw
    by_cases hcc : c = c'
    · subst hcc; exact (hJw c hc).2.2.2 v hvJ w hwJ hvw
    · have := hclosed c v hvc w (hsub c' hwc') hvw
      exact disjoint_left.1 (hdisj c c' hcc) this hwc'
  · intro v hv
    obtain ⟨c, hc, -, hvc⟩ := hJcls v hv
    obtain ⟨-, hnI⟩ := mR1 c (hWR1 c hc)
    by_cases h2 : 2 ≤ (cls c).card
    · exact hnbr c h2 v hvc
    · have h1 : (cls c).card = 1 := by
        have := card_pos.2 ⟨v, hvc⟩; omega
      obtain ⟨u, hu⟩ := card_eq_one.1 h1
      rw [hu, mem_singleton] at hvc
      subst hvc
      have hvI : v ∉ I := fun h => hnI (by rw [hu]; exact singleton_subset_iff.2 h)
      have hvS : v ∈ S := (mem_sdiff.1 (hsub c (by rw [hu]; exact mem_singleton_self _))).1
      simp only [hI, isolatedSet, mem_filter, not_and, not_forall, not_not] at hvI
      obtain ⟨w, hw, hvw⟩ := hvI hvS
      exact ⟨w, hw, hvw⟩
  · rw [hodd] at hTB
    rw [hUcard, ← hJ] at hwc
    omega

end RandRegSparse.T4a


-- ===== Conf4a =====

namespace RandRegSparse.T4a

open Finset RandRegSparse.T43 RandRegSparse.SP
open scoped Classical

variable {n d : ℕ}

/-- Neighbourhood of a vertex set. -/
noncomputable def NG (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun w => ∃ v ∈ J, G.Adj v w)

/-- Independence. -/
def Indep (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) : Prop :=
  ∀ v ∈ J, ∀ w ∈ J, ¬ G.Adj v w

/-- A *configuration* for the active set `S`: a nonempty connected deficient independent set. -/
def Config (G : SimpleGraph (Fin n)) (S B J : Finset (Fin n)) : Prop :=
  J ⊆ S ∧ Disjoint J B ∧ Indep G J ∧ (∀ v ∈ J, ∃ w ∈ S, G.Adj v w) ∧
    Conn G (J ∪ (S ∩ NG G J)) ∧ (S ∩ NG G J).card < J.card

lemma mem_NG {G : SimpleGraph (Fin n)} {J : Finset (Fin n)} {w : Fin n} :
    w ∈ NG G J ↔ ∃ v ∈ J, G.Adj v w := by
  simp [NG]

lemma NG_mono {G : SimpleGraph (Fin n)} {J J' : Finset (Fin n)} (h : J ⊆ J') : NG G J ⊆ NG G J' := by
  intro w hw
  obtain ⟨v, hv, hvw⟩ := mem_NG.1 hw
  exact mem_NG.2 ⟨v, h hv, hvw⟩

lemma NG_union (G : SimpleGraph (Fin n)) (J₁ J₂ : Finset (Fin n)) :
    NG G (J₁ ∪ J₂) = NG G J₁ ∪ NG G J₂ := by
  ext w
  rw [mem_union, mem_NG, mem_NG, mem_NG]
  constructor
  · rintro ⟨v, hv, hvw⟩
    rcases mem_union.1 hv with h | h
    · exact Or.inl ⟨v, h, hvw⟩
    · exact Or.inr ⟨v, h, hvw⟩
  · rintro (⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩)
    · exact ⟨v, mem_union_left _ hv, hvw⟩
    · exact ⟨v, mem_union_right _ hv, hvw⟩

/-- **Decomposition into configurations.** -/
lemma decomp (G : SimpleGraph (Fin n)) (S B : Finset (Fin n)) :
    ∀ k, ∀ J : Finset (Fin n), J.card = k → J ⊆ S → Disjoint J B → Indep G J →
      (∀ v ∈ J, ∃ w ∈ S, G.Adj v w) →
      ∃ F : Finset (Finset (Fin n)), (∀ J' ∈ F, Config G S B J' ∧ J' ⊆ J) ∧
        (J.card : ℤ) ≤ (S ∩ NG G J).card + ∑ J' ∈ F, (J'.card : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hk hJS hJB hind hnis
  by_cases hconn : Conn G (J ∪ (S ∩ NG G J))
  · by_cases hdef : (S ∩ NG G J).card < J.card
    · refine ⟨{J}, ?_, ?_⟩
      · intro J' hJ'
        rw [mem_singleton] at hJ'; subst hJ'
        exact ⟨⟨hJS, hJB, hind, hnis, hconn, hdef⟩, subset_rfl⟩
      · simp
    · refine ⟨∅, by simp, ?_⟩
      simp only [sum_empty, add_zero]
      exact_mod_cast Nat.le_of_not_lt hdef
  · -- split
    unfold Conn at hconn
    push_neg at hconn
    obtain ⟨A, hAY, hAne, hYAne, hno⟩ := hconn
    set Y := J ∪ (S ∩ NG G J) with hY
    set J₁ := J ∩ A with hJ₁
    set J₂ := J \ A with hJ₂
    have hN1 : S ∩ NG G J₁ ⊆ A := by
      intro w hw
      obtain ⟨hwS, hwN⟩ := mem_inter.1 hw
      obtain ⟨v, hv, hvw⟩ := mem_NG.1 hwN
      obtain ⟨hvJ, hvA⟩ := mem_inter.1 hv
      by_contra hwA
      have hwY : w ∈ Y := mem_union_right _ (mem_inter.2 ⟨hwS, mem_NG.2 ⟨v, hvJ, hvw⟩⟩)
      exact hno v hvA w (mem_sdiff.2 ⟨hwY, hwA⟩) hvw
    have hN2 : S ∩ NG G J₂ ⊆ Y \ A := by
      intro w hw
      obtain ⟨hwS, hwN⟩ := mem_inter.1 hw
      obtain ⟨v, hv, hvw⟩ := mem_NG.1 hwN
      obtain ⟨hvJ, hvA⟩ := mem_sdiff.1 hv
      have hwY : w ∈ Y := mem_union_right _ (mem_inter.2 ⟨hwS, mem_NG.2 ⟨v, hvJ, hvw⟩⟩)
      refine mem_sdiff.2 ⟨hwY, fun hwA => ?_⟩
      exact hno w hwA v (mem_sdiff.2 ⟨mem_union_left _ hvJ, hvA⟩) hvw.symm
    have hJsplit : J = J₁ ∪ J₂ := by
      ext v; simp [hJ₁, hJ₂]; tauto
    have hJdisj : Disjoint J₁ J₂ := by
      rw [disjoint_left]; intro v h1 h2
      exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    have hNsplit : S ∩ NG G J = (S ∩ NG G J₁) ∪ (S ∩ NG G J₂) := by
      conv_lhs => rw [hJsplit]
      rw [NG_union, inter_union_distrib_left]
    have hNdisj : Disjoint (S ∩ NG G J₁) (S ∩ NG G J₂) := by
      rw [disjoint_left]; intro w h1 h2
      exact (mem_sdiff.1 (hN2 h2)).2 (hN1 h1)
    have hJ₁ne : J₁.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨a, ha⟩ := hAne
      have haN : a ∈ S ∩ NG G J := by
        rcases mem_union.1 (hAY ha) with h' | h'
        · have : a ∈ J₁ := mem_inter.2 ⟨h', ha⟩
          rw [h] at this; simp at this
        · exact h'
      obtain ⟨v, hv, hva⟩ := mem_NG.1 (mem_inter.1 haN).2
      have hvA : v ∉ A := fun hvA => by
        have : v ∈ J₁ := mem_inter.2 ⟨hv, hvA⟩
        rw [h] at this; simp at this
      exact hno a ha v (mem_sdiff.2 ⟨mem_union_left _ hv, hvA⟩) hva.symm
    have hJ₂ne : J₂.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      obtain ⟨b, hb⟩ := hYAne
      obtain ⟨hbY, hbA⟩ := mem_sdiff.1 hb
      have hbN : b ∈ S ∩ NG G J := by
        rcases mem_union.1 hbY with h' | h'
        · have : b ∈ J₂ := mem_sdiff.2 ⟨h', hbA⟩
          rw [h] at this; simp at this
        · exact h'
      obtain ⟨v, hv, hvb⟩ := mem_NG.1 (mem_inter.1 hbN).2
      have hvA : v ∈ A := by
        by_contra hvA
        have : v ∈ J₂ := mem_sdiff.2 ⟨hv, hvA⟩
        rw [h] at this; simp at this
      exact hno v hvA b hb hvb
    have hc : J.card = J₁.card + J₂.card := by rw [hJsplit, card_union_of_disjoint hJdisj]
    have hc1 : J₁.card < k := by have := hJ₂ne.card_pos; omega
    have hc2 : J₂.card < k := by have := hJ₁ne.card_pos; omega
    have hsub1 : J₁ ⊆ J := inter_subset_left
    have hsub2 : J₂ ⊆ J := sdiff_subset
    obtain ⟨F₁, hF₁, hb₁⟩ := ih _ hc1 J₁ rfl (hsub1.trans hJS) (disjoint_of_subset_left hsub1 hJB)
      (fun v hv w hw => hind v (hsub1 hv) w (hsub1 hw)) (fun v hv => hnis v (hsub1 hv))
    obtain ⟨F₂, hF₂, hb₂⟩ := ih _ hc2 J₂ rfl (hsub2.trans hJS) (disjoint_of_subset_left hsub2 hJB)
      (fun v hv w hw => hind v (hsub2 hv) w (hsub2 hw)) (fun v hv => hnis v (hsub2 hv))
    have hFdisj : Disjoint F₁ F₂ := by
      rw [disjoint_left]; intro J' h1 h2
      obtain ⟨hc1', hs1⟩ := hF₁ J' h1
      obtain ⟨-, hs2⟩ := hF₂ J' h2
      have : J' = ∅ := by
        rw [← subset_empty]; intro v hv
        exact (disjoint_left.1 hJdisj (hs1 hv) (hs2 hv)).elim
      have := hc1'.2.2.2.2.2
      subst ‹J' = ∅›; simp at this
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro J' hJ'
      rcases mem_union.1 hJ' with h | h
      · exact ⟨(hF₁ J' h).1, (hF₁ J' h).2.trans hsub1⟩
      · exact ⟨(hF₂ J' h).1, (hF₂ J' h).2.trans hsub2⟩
    · rw [sum_union hFdisj, hNsplit, card_union_of_disjoint hNdisj, hc]
      push_cast
      linarith

/-- Sum form of the decomposition. -/
lemma decomp_sum (G : SimpleGraph (Fin n)) (S B J : Finset (Fin n)) (hJS : J ⊆ S)
    (hJB : Disjoint J B) (hind : Indep G J) (hnis : ∀ v ∈ J, ∃ w ∈ S, G.Adj v w) :
    (J.card : ℤ) ≤ (S ∩ NG G J).card +
      ∑ J' ∈ univ.filter (fun J' : Finset (Fin n) => Config G S B J'), (J'.card : ℤ) := by
  obtain ⟨F, hF, hb⟩ := decomp G S B _ J rfl hJS hJB hind hnis
  refine hb.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) _)
  intro J' hJ'; exact mem_filter.2 ⟨mem_univ _, (hF J' hJ').1⟩

/-! ### Sockets -/

/-- Vertices with fewer than `d` distinct neighbours. -/
noncomputable def Mult (M : AFIsingKS.Matching n d) : Finset (Fin n) :=
  univ.filter (fun v => ((AFIsingKS.toGraph M).neighborFinset v).card < d)

lemma nbr_card_le (M : AFIsingKS.Matching n d) (v : Fin n) :
    ((AFIsingKS.toGraph M).neighborFinset v).card ≤ d := by
  have hsub : (AFIsingKS.toGraph M).neighborFinset v ⊆
      ((univ : Finset (Fin d)).image (fun i => (M.1 (v, i)).1)) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, toGraph_adj] at hw
    obtain ⟨-, x, hx1, hx2⟩ := hw
    refine mem_image.2 ⟨x.2, mem_univ _, ?_⟩
    rw [← hx2, ← hx1]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

lemma not_mult_sock (M : AFIsingKS.Matching n d) (v : Fin n) (hv : v ∉ Mult M)
    (x : Fin n × Fin d) (hx : x.1 = v) : (AFIsingKS.toGraph M).Adj v (M.1 x).1 := by
  rw [toGraph_adj]
  refine ⟨fun h => ?_, x, hx, rfl⟩
  -- a loop: the neighbourhood is covered by the other `d - 1` sockets
  apply hv
  simp only [Mult, mem_filter, mem_univ, true_and]
  have hsub : (AFIsingKS.toGraph M).neighborFinset v ⊆
      (((univ : Finset (Fin d)).erase x.2).image (fun i => (M.1 (v, i)).1)) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, toGraph_adj] at hw
    obtain ⟨hvw, y, hy1, hy2⟩ := hw
    refine mem_image.2 ⟨y.2, mem_erase.2 ⟨fun he => ?_, mem_univ _⟩, ?_⟩
    · apply hvw
      have : y = x := Prod.ext (hy1.trans hx.symm) he
      rw [← hy2, this, h]
    · rw [← hy2, ← hy1]
  have hd : 0 < d := x.2.pos
  refine lt_of_le_of_lt ((card_le_card hsub).trans card_image_le) ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

/-- An independent set avoiding `Mult` has `2d|J|` sockets inside `J ∪ N(J)`. -/
lemma sock2 (M : AFIsingKS.Matching n d) (J : Finset (Fin n))
    (hind : Indep (AFIsingKS.toGraph M) J) (hJB : Disjoint J (Mult M)) :
    2 * d * J.card ≤ cmEdgeCount M (J ∪ NG (AFIsingKS.toGraph M) J)
      (J ∪ NG (AFIsingKS.toGraph M) J) := by
  set G := AFIsingKS.toGraph M
  set Z := J ∪ NG G J
  set A : Finset (Fin n × Fin d) := J ×ˢ univ with hA
  have hadjA : ∀ x ∈ A, G.Adj x.1 (M.1 x).1 := by
    intro x hx
    have hxJ : x.1 ∈ J := (mem_product.1 hx).1
    exact not_mult_sock M x.1 (disjoint_left.1 hJB hxJ) x rfl
  have hAcard : A.card = J.card * d := by simp [hA]
  have hBcard : (A.image M.1).card = J.card * d := by
    rw [card_image_of_injective _ (fun a b h => by
      have := congrArg M.1 h; simpa using this), hAcard]
  have hdisj : Disjoint A (A.image M.1) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact hind y.1 (mem_product.1 hy).1 _ (mem_product.1 hx).1 (hadjA y hy)
  have hsub : A ∪ A.image M.1 ⊆
      univ.filter (fun x : Fin n × Fin d => x.1 ∈ Z ∧ (M.1 x).1 ∈ Z) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_union.1 hx with h | h
    · have hxJ : x.1 ∈ J := (mem_product.1 h).1
      exact ⟨mem_union_left _ hxJ, mem_union_right _ (mem_NG.2 ⟨x.1, hxJ, hadjA x h⟩)⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      have hyJ : y.1 ∈ J := (mem_product.1 hy).1
      refine ⟨mem_union_right _ (mem_NG.2 ⟨y.1, hyJ, hadjA y hy⟩), ?_⟩
      rw [OAI.MatchingSmoothing.Pairing.partner_partner]
      exact mem_union_left _ hyJ
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hAcard, hBcard] at this
  unfold cmEdgeCount
  linarith

lemma NG_card_le (M : AFIsingKS.Matching n d) (J : Finset (Fin n)) :
    (NG (AFIsingKS.toGraph M) J).card ≤ d * J.card := by
  have : NG (AFIsingKS.toGraph M) J ⊆ J.biUnion (fun v => (AFIsingKS.toGraph M).neighborFinset v) := by
    intro w hw
    obtain ⟨v, hv, hvw⟩ := mem_NG.1 hw
    exact mem_biUnion.2 ⟨v, hv, (SimpleGraph.mem_neighborFinset _ _ _).2 hvw⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  rw [mul_comm]
  exact (sum_le_sum fun v _ => nbr_card_le M v).trans (by simp)

/-- No big cut forces independent sets to be small. -/
lemma indep_lt (M : AFIsingKS.Matching n d) (K : ℕ) (hcut : ¬ CutE M K) (J : Finset (Fin n))
    (hind : Indep (AFIsingKS.toGraph M) J) : J.card < 2 * K := by
  by_contra h
  push_neg at h
  obtain ⟨X, hXJ, hX⟩ := exists_subset_card_eq (show K ≤ J.card by omega)
  apply hcut
  refine ⟨X, J \ X, disjoint_sdiff, hX.ge, ?_, ?_⟩
  · rw [card_sdiff_of_subset hXJ]; omega
  · unfold cmEdgeCount
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨hx1, hx2⟩
    have hne : x.1 ≠ (M.1 x).1 := by
      intro he
      exact (mem_sdiff.1 hx2).2 (he ▸ hx1)
    exact hind x.1 (hXJ hx1) _ (mem_sdiff.1 hx2).1 ((toGraph_adj M _ _).2 ⟨hne, x, rfl, rfl⟩)

end RandRegSparse.T4a


-- ===== Sum4a =====

namespace RandRegSparse.T4a

open Finset RandRegSparse.T43 RandRegSparse.SP
open scoped Classical

variable {n d : ℕ}

/-! ### Two regimes (pure arithmetic) -/

lemma regime_small (q r w : ℝ) (d j s a N : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : q = r ^ 3)
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hbase : (2 / w) ^ 2 * r ^ (2 * d - 6) ≤ 1) (hd : 3 ≤ d)
    (hj : 2 ≤ j) (hs : s < j) (haN : N ≤ a + s) (hE : 2 * d * j ≤ 3 * (j + N) + 1) :
    q ^ a * (2 / w) ^ (j + s) ≤ (2 / w) ^ 3 * r ^ (4 * d - 12) := by
  have h2w : 1 ≤ 2 / w := by rw [le_div_iff₀ hw0]; linarith
  have h1 : q ^ a ≤ r ^ ((2 * d - 6) * j) := by
    rw [hq, ← pow_mul]
    apply pow_le_pow_of_le_one hr0 hr1
    have : (2 * d - 6) * j + 6 * j = 2 * d * j := by
      rw [← add_mul]; congr 1; omega
    omega
  have h2 : (2 / w) ^ (j + s) ≤ (2 / w) ^ (2 * (j - 2) + 3) :=
    pow_le_pow_right₀ h2w (by omega)
  have h3 : (2 / w) ^ (2 * (j - 2) + 3) * r ^ ((2 * d - 6) * j) =
      (2 / w) ^ 3 * r ^ (4 * d - 12) * ((2 / w) ^ 2 * r ^ (2 * d - 6)) ^ (j - 2) := by
    have e : (2 * d - 6) * j = (2 * d - 6) * (j - 2) + (4 * d - 12) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [mul_add]; congr 1; omega
    rw [e, pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
    ring
  have h4 : ((2 / w) ^ 2 * r ^ (2 * d - 6)) ^ (j - 2) ≤ 1 :=
    pow_le_one₀ (by positivity) hbase
  have hC : 0 ≤ (2 / w) ^ 3 * r ^ (4 * d - 12) := by positivity
  calc q ^ a * (2 / w) ^ (j + s) ≤ r ^ ((2 * d - 6) * j) * (2 / w) ^ (2 * (j - 2) + 3) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 / w) ^ 3 * r ^ (4 * d - 12) * ((2 / w) ^ 2 * r ^ (2 * d - 6)) ^ (j - 2) := by
        rw [mul_comm]; exact h3
    _ ≤ (2 / w) ^ 3 * r ^ (4 * d - 12) * 1 := mul_le_mul_of_nonneg_left h4 hC
    _ = _ := mul_one _

lemma regime_large (q w : ℝ) (β j j₀ s a N : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hbase : (2 / w) ^ 2 * q ^ (β - 1) ≤ 1 / 2) (hβ : 1 ≤ β)
    (hs : s < j) (haN : N ≤ a + s) (hE : β * j ≤ N) (hj : j₀ ≤ j) :
    q ^ a * (2 / w) ^ (j + s) ≤ (1 / 2) ^ j₀ := by
  have h2w : 1 ≤ 2 / w := by rw [le_div_iff₀ hw0]; linarith
  have h1 : q ^ a ≤ q ^ ((β - 1) * j) := by
    apply pow_le_pow_of_le_one hq0 hq1
    have : (β - 1) * j + j = β * j := by
      have : β = (β - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    omega
  have h2 : (2 / w) ^ (j + s) ≤ (2 / w) ^ (2 * j) := pow_le_pow_right₀ h2w (by omega)
  calc q ^ a * (2 / w) ^ (j + s) ≤ q ^ ((β - 1) * j) * (2 / w) ^ (2 * j) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((2 / w) ^ 2 * q ^ (β - 1)) ^ j := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (by positivity) hbase j
    _ ≤ (1 / 2) ^ j₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

/-! ### The probability of a configuration -/

/-- Candidate vertex sets `Y = J ∪ N` of a configuration with core `J`. -/
noncomputable def Ys (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter (fun Y => J ⊆ Y ∧ Y \ J ⊆ NG G J ∧ Conn G Y ∧ (Y \ J).card < J.card ∧
    (Y \ J).Nonempty)

lemma prob_config (G : SimpleGraph (Fin n)) (B J : Finset (Fin n)) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hind : Indep G J) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (if Config G S B J then 1 else 0) ≤
      ∑ Y ∈ Ys G J, (1 - p) ^ (NG G J \ Y).card := by
  have hpt : ∀ S : Finset (Fin n), (if Config G S B J then (1 : ℝ) else 0) ≤
      ∑ Y ∈ Ys G J, (if Y ⊆ S ∧ Disjoint (NG G J \ Y) S then 1 else 0) := by
    intro S
    split_ifs with hc
    · obtain ⟨hJS, hJB, -, hnis, hconn, hdef⟩ := hc
      set Y₀ := J ∪ (S ∩ NG G J)
      have hJne : J.Nonempty := by
        rw [← card_pos]; omega
      have hY₀ : Y₀ ∈ Ys G J := by
        simp only [Ys, mem_filter, mem_univ, true_and]
        have hsd : Y₀ \ J ⊆ S ∩ NG G J := by
          intro x hx
          rcases mem_union.1 (mem_sdiff.1 hx).1 with h | h
          · exact absurd h (mem_sdiff.1 hx).2
          · exact h
        refine ⟨subset_union_left, hsd.trans inter_subset_right, hconn,
          lt_of_le_of_lt (card_le_card hsd) hdef, ?_⟩
        obtain ⟨v, hv⟩ := hJne
        obtain ⟨w, hwS, hvw⟩ := hnis v hv
        refine ⟨w, mem_sdiff.2 ⟨mem_union_right _ (mem_inter.2 ⟨hwS, mem_NG.2 ⟨v, hv, hvw⟩⟩),
          fun hwJ => hind v hv w hwJ hvw⟩⟩
      have hone : (if Y₀ ⊆ S ∧ Disjoint (NG G J \ Y₀) S then (1 : ℝ) else 0) = 1 := by
        rw [if_pos]
        refine ⟨union_subset hJS inter_subset_left, ?_⟩
        rw [disjoint_left]
        intro x hx hxS
        exact (mem_sdiff.1 hx).2 (mem_union_right _ (mem_inter.2 ⟨hxS, (mem_sdiff.1 hx).1⟩))
      refine le_trans (le_of_eq hone.symm) ?_
      exact single_le_sum (f := fun Y => if Y ⊆ S ∧ Disjoint (NG G J \ Y) S then (1 : ℝ) else 0)
        (fun Y _ => by positivity) hY₀
    · exact sum_nonneg fun Y _ => by positivity
  calc ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (if Config G S B J then 1 else 0)
      ≤ ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        ∑ Y ∈ Ys G J, (if Y ⊆ S ∧ Disjoint (NG G J \ Y) S then 1 else 0) :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hpt S) (sw_nonneg' p hp0 hp1 S)
    _ = ∑ Y ∈ Ys G J, ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (if Y ⊆ S ∧ Disjoint (NG G J \ Y) S then 1 else 0) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ = ∑ Y ∈ Ys G J, p ^ Y.card * (1 - p) ^ (NG G J \ Y).card := by
        refine sum_congr rfl fun Y _ => ?_
        exact sw_event p Y (NG G J \ Y) (disjoint_sdiff)
    _ ≤ ∑ Y ∈ Ys G J, (1 - p) ^ (NG G J \ Y).card := by
        refine sum_le_sum fun Y _ => ?_
        have : p ^ Y.card ≤ 1 := pow_le_one₀ hp0 hp1
        have : 0 ≤ (1 - p) ^ (NG G J \ Y).card := pow_nonneg (by linarith) _
        nlinarith

/-- **Expected configuration mass.** -/
lemma sum_configs (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (p t E : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hE : 0 ≤ E)
    (hdeg : ∀ v, (G.neighborFinset v).card ≤ d)
    (hf : ∀ J Y, Indep G J → Disjoint J B → Y ∈ Ys G J →
      (1 - p) ^ (NG G J \ Y).card * (2 / (t * (1 - t) ^ d)) ^ Y.card ≤ E)
    (hw : 0 < t * (1 - t) ^ d) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config G S B J), (J.card : ℝ) ≤ n * E := by
  set w := t * (1 - t) ^ d with hwdef
  set V := univ.filter (fun J : Finset (Fin n) => Indep G J ∧ Disjoint J B)
  have hq0 : 0 ≤ 1 - p := by linarith
  -- step 1: swap
  have e1 : ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config G S B J), (J.card : ℝ) =
      ∑ J ∈ V, (J.card : ℝ) * ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (if Config G S B J then 1 else 0) := by
    have hpt : ∀ S : Finset (Fin n),
        ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config G S B J), (J.card : ℝ) =
        ∑ J ∈ V, (J.card : ℝ) * (if Config G S B J then 1 else 0) := by
      intro S
      have hsub : univ.filter (fun J : Finset (Fin n) => Config G S B J) =
          V.filter (fun J => Config G S B J) := by
        ext J
        simp only [V, mem_filter, mem_univ, true_and]
        constructor
        · intro hc; exact ⟨⟨hc.2.2.1, hc.2.1⟩, hc⟩
        · intro h; exact h.2
      rw [hsub, sum_filter]
      refine sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    calc ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
          ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config G S B J), (J.card : ℝ)
        = ∑ S : Finset (Fin n), ∑ J ∈ V, (J.card : ℝ) *
          (SparseMatchingDesign.survivalWeight n p S * (if Config G S B J then 1 else 0)) := by
          refine sum_congr rfl fun S _ => ?_
          rw [hpt S, mul_sum]
          refine sum_congr rfl fun J _ => ?_
          ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun J _ => ?_
          rw [mul_sum]
  rw [e1]
  -- step 2: per-core bound
  have e2 : ∀ J ∈ V, (J.card : ℝ) * ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        (if Config G S B J then 1 else 0) ≤
      ∑ Y ∈ Ys G J, (Y.card : ℝ) * (E * (w / 2) ^ Y.card) := by
    intro J hJ
    obtain ⟨hind, hJB⟩ := (mem_filter.1 hJ).2
    refine (mul_le_mul_of_nonneg_left (prob_config G B J p hp0 hp1 hind) (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun Y hY => ?_
    have hJY : J ⊆ Y := (mem_filter.1 hY).2.1
    have hc : (J.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hJY
    have hb := hf J Y hind hJB hY
    have hpos : 0 < (2 / w) ^ Y.card := by positivity
    have hb' : (1 - p) ^ (NG G J \ Y).card ≤ E * (w / 2) ^ Y.card := by
      have : (w / 2) ^ Y.card * (2 / w) ^ Y.card = 1 := by
        rw [← mul_pow]; rw [div_mul_div_comm, mul_comm w 2, div_self (by positivity), one_pow]
      calc (1 - p) ^ (NG G J \ Y).card
          = (1 - p) ^ (NG G J \ Y).card * (2 / w) ^ Y.card * (w / 2) ^ Y.card := by
            rw [mul_assoc, mul_comm ((2 / w) ^ Y.card), this, mul_one]
        _ ≤ E * (w / 2) ^ Y.card := mul_le_mul_of_nonneg_right hb (by positivity)
    exact mul_le_mul hc hb' (by positivity) (by positivity)
  refine (sum_le_sum e2).trans ?_
  -- step 3: extend to all pairs and swap
  set h : Finset (Fin n) → ℝ := fun Y => (Y.card : ℝ) * (E * (w / 2) ^ Y.card)
  have hh : ∀ Y, 0 ≤ h Y := fun Y => by positivity
  have e3 : ∑ J ∈ V, ∑ Y ∈ Ys G J, h Y ≤
      ∑ J : Finset (Fin n), ∑ Y : Finset (Fin n), (if J ⊆ Y ∧ Conn G Y then h Y else 0) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ V) fun J _ _ =>
      sum_nonneg fun Y _ => hh Y).trans (sum_le_sum fun J _ => ?_)
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun Y _ _ => hh Y
    intro Y hY
    obtain ⟨-, hJY, -, hconn, -⟩ := mem_filter.1 hY
    exact mem_filter.2 ⟨mem_univ _, hJY, hconn⟩
  refine e3.trans ?_
  rw [sum_comm]
  have e4 : ∀ Y : Finset (Fin n), ∑ J : Finset (Fin n), (if J ⊆ Y ∧ Conn G Y then h Y else 0) =
      if Conn G Y then (2 : ℝ) ^ Y.card * h Y else 0 := by
    intro Y
    split_ifs with hc
    · simp only [hc, and_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : univ.filter (fun J : Finset (Fin n) => J ⊆ Y) = Y.powerset := by
        ext J; simp
      rw [this, card_powerset]; push_cast; ring
    · simp [hc]
  simp_rw [e4]
  -- step 4: `2^|Y| h(Y) = E |Y| w^|Y|`, then count connected sets through each vertex
  have e5 : ∀ Y : Finset (Fin n), (2 : ℝ) ^ Y.card * h Y = E * ∑ v ∈ Y, w ^ Y.card := by
    intro Y
    simp only [h, sum_const, nsmul_eq_mul, div_pow]
    field_simp
  simp_rw [e5]
  rw [← sum_filter, ← mul_sum]
  have e6 : ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Conn G Y), ∑ v ∈ Y, w ^ Y.card =
      ∑ v : Fin n, ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Conn G Y ∧ v ∈ Y), w ^ Y.card := by
    rw [sum_comm' (t' := univ) (s' := fun v => univ.filter (fun Y : Finset (Fin n) => Conn G Y ∧ v ∈ Y))]
    intro Y v
    simp
  rw [e6]
  have e7 : ∑ v : Fin n, ∑ Y ∈ univ.filter (fun Y : Finset (Fin n) => Conn G Y ∧ v ∈ Y), w ^ Y.card
      ≤ ∑ v : Fin n, (1 : ℝ) := sum_le_sum fun v _ => conn_count G d hdeg v t ht0 ht1
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at e7
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right e7 hE

end RandRegSparse.T4a


-- ===== Main43b =====

namespace RandRegSparse.T43

open Finset Real RandRegSparse.R43 Filter
open scoped Classical

variable {n d : ℕ}

lemma cmE_sum (w : Finset (Fin n) → ℝ) (X : AFIsingKS.Matching n d → Finset (Fin n) → ℝ) :
    AFIsingKS.cmE (K := ℝ) (fun M => ∑ S, w S * X M S) =
      ∑ S, w S * AFIsingKS.cmE (K := ℝ) (fun M => X M S) := by
  unfold AFIsingKS.cmE
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum, mul_div_assoc]

lemma cmE_mono {X Y : AFIsingKS.Matching n d → ℝ} (h : ∀ M, X M ≤ Y M) :
    AFIsingKS.cmE (K := ℝ) X ≤ AFIsingKS.cmE (K := ℝ) Y := by
  unfold AFIsingKS.cmE
  exact div_le_div_of_nonneg_right (sum_le_sum fun M _ => h M) (Nat.cast_nonneg _)

lemma matchingLoss_eq (p : ℝ) (G : SimpleGraph (Fin n)) :
    SparseMatchingDesign.matchingLoss p ⊤ G =
      ∑ S, SparseMatchingDesign.survivalWeight n p S * matchLoss G S := by
  unfold SparseMatchingDesign.matchingLoss SparseMatchingDesign.expectedMatchingSize
    SparseMatchingDesign.expectation matchLoss
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  ring

end RandRegSparse.T43


-- ===== Exp4a =====

namespace RandRegSparse.T4a

open Finset RandRegSparse.T43 RandRegSparse.SP
open scoped Classical

variable {n d : ℕ}

/-! ### The per-pair bound from expansion -/

lemma hf_M (M : AFIsingKS.Matching n d) (p r w : ℝ) (K z₁ z₂ lam β : ℕ)
    (hcut : ¬ CutE M K)
    (hden1 : ∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1)
    (hden2 : ∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ → cmEdgeCount M Z Z < 2 * lam * Z.card)
    (hz : (β + 1) * (2 * K) ≤ z₂) (hlam : lam * (β + 1) ≤ d) (hβd : 3 * (β + 1) ≤ 2 * d)
    (hβ : 1 ≤ β) (hd : 3 ≤ d)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 - p = r ^ 3)
    (hw0 : 0 < w) (hw2 : w ≤ 2) (hb1 : (2 / w) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / w) ^ 2 * (1 - p) ^ (β - 1) ≤ 1 / 2) :
    ∀ J Y, Indep (AFIsingKS.toGraph M) J → Disjoint J (Mult M) → Y ∈ Ys (AFIsingKS.toGraph M) J →
      (1 - p) ^ (NG (AFIsingKS.toGraph M) J \ Y).card * (2 / w) ^ Y.card ≤
        (2 / w) ^ 3 * r ^ (4 * d - 12) + (1 / 2) ^ (z₁ / (d + 1)) := by
  intro J Y hind hJB hY
  set G := AFIsingKS.toGraph M
  obtain ⟨-, hJY, hYN, -, hs, hsne⟩ := mem_filter.1 hY
  set j := J.card
  set s := (Y \ J).card
  set a := (NG G J \ Y).card
  set N := (NG G J).card
  have hYc : Y.card = j + s := by
    have := card_sdiff_add_card_eq_card hJY; simp only [j, s]; omega
  have hs1 : 1 ≤ s := card_pos.2 hsne
  have hj2 : 2 ≤ j := by omega
  have haN : N ≤ a + s := by
    have hsub : NG G J ⊆ (NG G J \ Y) ∪ (Y \ J) := by
      intro x hx
      by_cases hxY : x ∈ Y
      · refine mem_union_right _ (mem_sdiff.2 ⟨hxY, fun hxJ => ?_⟩)
        obtain ⟨v, hv, hvx⟩ := mem_NG.1 hx
        exact hind v hv x hxJ hvx
      · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxY⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsock := sock2 M J hind hJB
  have hZle : (J ∪ NG G J).card ≤ j + N := card_union_le _ _
  have hNle : N ≤ d * j := NG_card_le M J
  have hq0 : 0 ≤ 1 - p := by linarith
  have hC : 0 ≤ (2 / w) ^ 3 * r ^ (4 * d - 12) := by positivity
  have hD : (0 : ℝ) ≤ (1 / 2) ^ (z₁ / (d + 1)) := by positivity
  rw [hYc]
  by_cases hsmall : (d + 1) * j ≤ z₁
  · have hZ : (J ∪ NG G J).card ≤ z₁ := by
      have : (d + 1) * j = d * j + j := by ring
      linarith
    have h1 := hden1 _ hZ
    have hE : 2 * d * j ≤ 3 * (j + N) + 1 := by linarith
    have := regime_small (1 - p) r w d j s a N hr0 hr1 hq hw0 hw2 hb1 hd hj2 hs haN hE
    linarith
  · push_neg at hsmall
    have hj0 : z₁ / (d + 1) ≤ j := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      nlinarith
    have hjK := indep_lt M K hcut J hind
    have hexp : β * j ≤ N := by
      by_contra hlt
      push_neg at hlt
      have hZlt : (J ∪ NG G J).card + 1 ≤ (β + 1) * j := by
        have : (β + 1) * j = β * j + j := by ring
        linarith
      have hZ2 : (J ∪ NG G J).card ≤ z₂ := by
        have : (β + 1) * j ≤ (β + 1) * (2 * K) := Nat.mul_le_mul_left _ (by omega)
        omega
      by_cases hZ1 : (J ∪ NG G J).card ≤ z₁
      · have h1 := hden1 _ hZ1
        have : 3 * (β + 1) * j ≤ 2 * d * j := Nat.mul_le_mul_right _ hβd
        have e : 3 * ((β + 1) * j) = 3 * (β + 1) * j := by ring
        linarith
      · push_neg at hZ1
        have h2 := hden2 _ hZ1 hZ2
        have e1 : lam * (J ∪ NG G J).card ≤ lam * ((β + 1) * j) := Nat.mul_le_mul_left _ (by omega)
        have e2 : lam * (β + 1) * j ≤ d * j := Nat.mul_le_mul_right _ hlam
        have e3 : lam * ((β + 1) * j) = lam * (β + 1) * j := by ring
        have e4 : 2 * lam * (J ∪ NG G J).card = 2 * (lam * (J ∪ NG G J).card) := by ring
        have e5 : 2 * d * j = 2 * (d * j) := by ring
        linarith
    have := regime_large (1 - p) w β j (z₁ / (d + 1)) s a N hq0 (by linarith) hw0 hw2 hb2 hβ hs
      haN hexp hj0
    linarith

/-! ### Deterministic bound for a fixed active set -/

lemma det_S (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    matchLoss (AFIsingKS.toGraph M) S ≤
      ((isolatedSet (AFIsingKS.toGraph M) S).card : ℝ) + (Mult M).card +
        ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config (AFIsingKS.toGraph M) S (Mult M) J),
          (J.card : ℝ) + (cycCnt M S K₀ : ℝ) + ((S.card / K₀ : ℕ) : ℝ) := by
  set G := AFIsingKS.toGraph M
  obtain ⟨J, hJS, hind, hnis, hmain⟩ := det_a M S K₀ hK₀
  set J₀ := J \ Mult M
  have hJ₀ := decomp_sum G S (Mult M) J₀ (sdiff_subset.trans hJS) sdiff_disjoint
    (fun v hv w hw => hind v (mem_sdiff.1 hv).1 w (mem_sdiff.1 hw).1)
    (fun v hv => hnis v (mem_sdiff.1 hv).1)
  have h3 : J.card ≤ J₀.card + (Mult M).card := by
    have : J ⊆ J₀ ∪ Mult M := by
      intro v hv; by_cases h : v ∈ Mult M
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.2 ⟨hv, h⟩)
    exact (card_le_card this).trans (card_union_le _ _)
  have h5 : (S ∩ NG G J₀).card ≤ (S.filter (fun w => ∃ v ∈ J, G.Adj v w)).card := by
    apply card_le_card
    intro w hw
    obtain ⟨hwS, hwN⟩ := mem_inter.1 hw
    obtain ⟨v, hv, hvw⟩ := mem_NG.1 hwN
    exact mem_filter.2 ⟨hwS, v, (mem_sdiff.1 hv).1, hvw⟩
  have h1 : matchLoss G S ≤ (S.card : ℝ) -
      2 * (TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) : ℝ) := by
    unfold matchLoss
    have hK := two_mul_matchingNumber_le ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n)))
    have hc : Fintype.card (S : Set (Fin n)) = S.card := by simp
    rw [hc] at hK
    have : (2 * TuranMatching.Clique.matchingNumber
        ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) : ℝ) ≤ S.card := by exact_mod_cast hK
    linarith
  have hJ₀r : (J₀.card : ℝ) ≤ (S ∩ NG G J₀).card +
      ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config G S (Mult M) J), (J.card : ℝ) := by
    exact_mod_cast hJ₀
  have hmainr : (S.card : ℝ) + (S.filter (fun w => ∃ v ∈ J, G.Adj v w)).card ≤
      2 * (TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) : ℝ) +
        (isolatedSet G S).card + J.card + cycCnt M S K₀ + ((S.card / K₀ : ℕ) : ℝ) := by
    exact_mod_cast hmain
  have h3r : (J.card : ℝ) ≤ J₀.card + (Mult M).card := by exact_mod_cast h3
  have h5r : ((S ∩ NG G J₀).card : ℝ) ≤ (S.filter (fun w => ∃ v ∈ J, G.Adj v w)).card := by
    exact_mod_cast h5
  linarith

/-! ### Isolated vertices in expectation -/

lemma E_iso (M : AFIsingKS.Matching n d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
        ((isolatedSet (AFIsingKS.toGraph M) S).card : ℝ) ≤
      n * (p * (1 - p) ^ d) + (Mult M).card := by
  set G := AFIsingKS.toGraph M
  have hcard : ∀ S : Finset (Fin n), ((isolatedSet G S).card : ℝ) =
      ∑ v : Fin n, (if ({v} : Finset (Fin n)) ⊆ S ∧ Disjoint (G.neighborFinset v) S then 1 else 0) := by
    intro S
    rw [sum_boole]
    congr 2
    ext v
    simp only [isolatedSet, mem_filter, mem_univ, true_and, singleton_subset_iff]
    constructor
    · rintro ⟨hvS, hno⟩
      refine ⟨hvS, disjoint_left.2 fun w hw hwS => hno w hwS ((G.mem_neighborFinset v w).1 hw)⟩
    · rintro ⟨hvS, hdis⟩
      exact ⟨hvS, fun w hwS hvw => disjoint_left.1 hdis ((G.mem_neighborFinset v w).2 hvw) hwS⟩
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  have hv : ∀ v : Fin n, ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
      (if ({v} : Finset (Fin n)) ⊆ S ∧ Disjoint (G.neighborFinset v) S then 1 else 0) ≤
      p * (1 - p) ^ d + (if v ∈ Mult M then 1 else 0) := by
    intro v
    rw [sw_event p {v} (G.neighborFinset v) (by simp)]
    rw [card_singleton, pow_one]
    have hq0 : 0 ≤ 1 - p := by linarith
    by_cases hm : v ∈ Mult M
    · rw [if_pos hm]
      have : p * (1 - p) ^ (G.neighborFinset v).card ≤ 1 :=
        mul_le_one₀ hp1 (pow_nonneg hq0 _) (pow_le_one₀ hq0 (by linarith))
      have : 0 ≤ p * (1 - p) ^ d := by positivity
      linarith
    · rw [if_neg hm, add_zero]
      have : (G.neighborFinset v).card = d := by
        have h1 : (G.neighborFinset v).card ≤ d := nbr_card_le M v
        have h2 : ¬ (G.neighborFinset v).card < d := by
          intro h; apply hm; simp only [Mult, mem_filter, mem_univ, true_and]; exact h
        omega
      rw [this]
  refine (sum_le_sum fun v _ => hv v).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_boole]
  congr 3
  ext v; simp

end RandRegSparse.T4a


-- ===== Lb4a =====

namespace RandRegSparse.T4a

open Finset RandRegSparse.T43 RandRegSparse.SP
open scoped Classical

variable {n d : ℕ}

/-- Small sets with at least as many (multi)edges as vertices (all sizes `1..K₀`). -/
noncomputable def cyc' (M : AFIsingKS.Matching n d) (K₀ : ℕ) : ℕ :=
  (univ.filter (fun C : Finset (Fin n) =>
    1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C)).card

lemma cycCnt_le (M : AFIsingKS.Matching n d) (S : Finset (Fin n)) (K₀ : ℕ) :
    cycCnt M S K₀ ≤ cyc' M K₀ := by
  unfold cycCnt cyc'
  apply card_le_card
  intro C hC
  obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 hC
  exact mem_filter.2 ⟨mem_univ _, by omega, h4, h5⟩

lemma mult_witness (M : AFIsingKS.Matching n d) (v : Fin n) (hv : v ∈ Mult M) :
    ∃ C : Finset (Fin n), v ∈ C ∧ 1 ≤ C.card ∧ C.card ≤ 2 ∧ 2 * C.card ≤ cmEdgeCount M C C := by
  by_cases hloop : ∃ x : Fin n × Fin d, x.1 = v ∧ (M.1 x).1 = v
  · obtain ⟨x, hx1, hx2⟩ := hloop
    refine ⟨{v}, mem_singleton_self _, by simp, by simp, ?_⟩
    unfold cmEdgeCount
    have hsub : ({x, M.1 x} : Finset (Fin n × Fin d)) ⊆
        univ.filter (fun y : Fin n × Fin d => y.1 ∈ ({v} : Finset (Fin n)) ∧
          (M.1 y).1 ∈ ({v} : Finset (Fin n))) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rcases hy with rfl | rfl
      · exact ⟨hx1, hx2⟩
      · rw [OAI.MatchingSmoothing.Pairing.partner_partner]; exact ⟨hx2, hx1⟩
    have := card_le_card hsub
    rw [card_pair (OAI.MatchingSmoothing.Pairing.partner_ne M x).symm] at this
    simpa using this
  · push_neg at hloop
    have hmaps : ∀ i ∈ (univ : Finset (Fin d)),
        (M.1 (v, i)).1 ∈ (AFIsingKS.toGraph M).neighborFinset v := by
      intro i _
      rw [SimpleGraph.mem_neighborFinset, toGraph_adj]
      exact ⟨(hloop (v, i) rfl).symm, (v, i), rfl, rfl⟩
    have hlt : ((AFIsingKS.toGraph M).neighborFinset v).card < (univ : Finset (Fin d)).card := by
      have := (mem_filter.1 hv).2
      simpa using this
    obtain ⟨i, -, i', -, hii', heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    set w := (M.1 (v, i)).1
    have hvw : v ≠ w := (hloop (v, i) rfl).symm
    refine ⟨{v, w}, mem_insert_self _ _, by rw [card_pair hvw]; norm_num,
      by rw [card_pair hvw], ?_⟩
    rw [card_pair hvw]
    set x : Fin n × Fin d := (v, i)
    set x' : Fin n × Fin d := (v, i')
    have hxx' : x ≠ x' := by
      intro h; apply hii'; exact congrArg Prod.snd h
    have hMxx' : M.1 x ≠ M.1 x' := by
      intro h; apply hxx'
      have := congrArg M.1 h
      simpa using this
    have hA : ({x, x'} : Finset (Fin n × Fin d)).card = 2 := card_pair hxx'
    have hB : ({M.1 x, M.1 x'} : Finset (Fin n × Fin d)).card = 2 := card_pair hMxx'
    have hdisj : Disjoint ({x, x'} : Finset (Fin n × Fin d)) {M.1 x, M.1 x'} := by
      rw [disjoint_left]
      intro y hy hy'
      simp only [mem_insert, mem_singleton] at hy hy'
      have h1 : y.1 = v := by rcases hy with rfl | rfl <;> rfl
      have h2 : y.1 = w := by
        rcases hy' with rfl | rfl
        · rfl
        · exact heq.symm
      exact hvw (h1.symm.trans h2)
    have hsub : ({x, x'} ∪ {M.1 x, M.1 x'} : Finset (Fin n × Fin d)) ⊆
        univ.filter (fun y : Fin n × Fin d => y.1 ∈ ({v, w} : Finset (Fin n)) ∧
          (M.1 y).1 ∈ ({v, w} : Finset (Fin n))) := by
      intro y hy
      simp only [mem_union, mem_insert, mem_singleton] at hy
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        OAI.MatchingSmoothing.Pairing.partner_partner]
      rcases hy with (rfl | rfl) | (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inl rfl, Or.inr heq.symm⟩
      · exact ⟨Or.inr rfl, Or.inl (by rw [OAI.MatchingSmoothing.Pairing.partner_partner])⟩
      · exact ⟨Or.inr heq.symm, Or.inl (by rw [OAI.MatchingSmoothing.Pairing.partner_partner])⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hA, hB] at this
    unfold cmEdgeCount
    omega

lemma mult_le (M : AFIsingKS.Matching n d) (K₀ : ℕ) (hK₀ : 2 ≤ K₀) :
    (Mult M).card ≤ 2 * cyc' M K₀ := by
  set fam := univ.filter (fun C : Finset (Fin n) =>
    1 ≤ C.card ∧ C.card ≤ 2 ∧ 2 * C.card ≤ cmEdgeCount M C C)
  have h1 : Mult M ⊆ fam.biUnion id := by
    intro v hv
    obtain ⟨C, hvC, h1, h2, h3⟩ := mult_witness M v hv
    exact mem_biUnion.2 ⟨C, mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩, hvC⟩
  have h2 : (fam.biUnion id).card ≤ 2 * fam.card := by
    refine card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun C hC => (mem_filter.1 hC).2.2.1
  have h3 : fam.card ≤ cyc' M K₀ := by
    unfold cyc'
    apply card_le_card
    intro C hC
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hC
    exact mem_filter.2 ⟨mem_univ _, h1, by omega, h3⟩
  have := card_le_card h1
  omega

/-- **Loss bound for a fixed graph.** -/
theorem L_bound (M : AFIsingKS.Matching n d) (p r : ℝ) (K z₁ z₂ lam β K₀ : ℕ)
    (hcut : ¬ CutE M K)
    (hden1 : ∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1)
    (hden2 : ∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ → cmEdgeCount M Z Z < 2 * lam * Z.card)
    (hz : (β + 1) * (2 * K) ≤ z₂) (hlam : lam * (β + 1) ≤ d) (hβd : 3 * (β + 1) ≤ 2 * d)
    (hβ : 1 ≤ β) (hd : 3 ≤ d) (hK₀ : 2 ≤ K₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 - p = r ^ 3)
    (hb1 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * (1 - p) ^ (β - 1) ≤ 1 / 2) :
    SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤
      n * (p * (1 - p) ^ d) + 5 * (cyc' M K₀ : ℝ) +
        n * ((2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) +
          (1 / 2) ^ (z₁ / (d + 1))) + ((n / K₀ : ℕ) : ℝ) := by
  set G := AFIsingKS.toGraph M
  set t : ℝ := 1 / (d + 1 : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    simp only [t]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have ht1' : t < 1 := by
    simp only [t]; rw [div_lt_one (by positivity)]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set w := t * (1 - t) ^ d
  have hw0 : 0 < w := by
    have : 0 < t := by positivity
    have : 0 < 1 - t := by linarith
    positivity
  have hw2 : w ≤ 2 := by
    have : (1 - t) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have : w ≤ 1 := by
      simp only [w]; nlinarith
    linarith
  set E := (2 / w) ^ 3 * r ^ (4 * d - 12) + (1 / 2) ^ (z₁ / (d + 1))
  have hE : 0 ≤ E := by positivity
  have hconf := sum_configs G (Mult M) p t E hp0 hp1 ht0 ht1 hE (nbr_card_le M)
    (hf_M M p r w K z₁ z₂ lam β hcut hden1 hden2 hz hlam hβd hβ hd hp0 hp1 hr0 hr1 hq hw0 hw2 hb1 hb2)
    hw0
  have hiso := E_iso M p hp0 hp1
  have hmult := mult_le M K₀ hK₀
  have hmultr : ((Mult M).card : ℝ) ≤ 2 * (cyc' M K₀ : ℝ) := by exact_mod_cast hmult
  have hsw := RandRegSparse.R43.sw_sum n p
  rw [matchingLoss_eq]
  have hpt : ∀ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S * matchLoss G S ≤
      SparseMatchingDesign.survivalWeight n p S * ((isolatedSet G S).card : ℝ) +
      SparseMatchingDesign.survivalWeight n p S *
        ∑ J ∈ univ.filter (fun J : Finset (Fin n) => Config G S (Mult M) J), (J.card : ℝ) +
      SparseMatchingDesign.survivalWeight n p S *
        (((Mult M).card : ℝ) + (cyc' M K₀ : ℝ) + ((n / K₀ : ℕ) : ℝ)) := by
    intro S
    have hS := det_S M S (2 * 1) (by norm_num)
    have hS' := det_S M S K₀ (by omega)
    have hc : (cycCnt M S K₀ : ℝ) ≤ cyc' M K₀ := by exact_mod_cast cycCnt_le M S K₀
    have hk : ((S.card / K₀ : ℕ) : ℝ) ≤ ((n / K₀ : ℕ) : ℝ) := by
      have : S.card ≤ n := by simpa using card_le_univ S
      exact_mod_cast Nat.div_le_div_right this
    have hw := sw_nonneg' p hp0 hp1 S
    have := mul_le_mul_of_nonneg_left hS' hw
    nlinarith
  refine (sum_le_sum fun S _ => hpt S).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hsw, one_mul]
  have hiso' : ∑ S : Finset (Fin n), SparseMatchingDesign.survivalWeight n p S *
      ((isolatedSet G S).card : ℝ) ≤ n * (p * (1 - p) ^ d) + (Mult M).card := hiso
  linarith

end RandRegSparse.T4a


open RandRegSparse in
theorem solution {n d : ℕ} (M : AFIsingKS.Matching n d) (p r : ℝ)
    (K z₁ z₂ lam β K₀ : ℕ)
    (hcut : ∀ X Y : Finset (Fin n), Disjoint X Y → K ≤ X.card → K ≤ Y.card →
      cmEdgeCount M X Y ≠ 0)
    (hden1 : ∀ Z : Finset (Fin n), Z.card ≤ z₁ → cmEdgeCount M Z Z ≤ 3 * Z.card + 1)
    (hden2 : ∀ Z : Finset (Fin n), z₁ < Z.card → Z.card ≤ z₂ →
      cmEdgeCount M Z Z < 2 * lam * Z.card)
    (hz : (β + 1) * (2 * K) ≤ z₂) (hlam : lam * (β + 1) ≤ d) (hβd : 3 * (β + 1) ≤ 2 * d)
    (hβ : 1 ≤ β) (hd : 3 ≤ d) (hK₀ : 2 ≤ K₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 1 - p = r ^ 3)
    (hb1 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * r ^ (2 * d - 6) ≤ 1)
    (hb2 : (2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 2 * (1 - p) ^ (β - 1) ≤
      1 / 2) :
    SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤
      n * (p * (1 - p) ^ d) +
        5 * ((Finset.univ.filter (fun C : Finset (Fin n) =>
          1 ≤ C.card ∧ C.card ≤ K₀ ∧ 2 * C.card ≤ cmEdgeCount M C C)).card : ℝ) +
        n * ((2 / ((1 / (d + 1 : ℝ)) * (1 - 1 / (d + 1 : ℝ)) ^ d)) ^ 3 * r ^ (4 * d - 12) +
          (1 / 2) ^ (z₁ / (d + 1))) + ((n / K₀ : ℕ) : ℝ) := by
  have hcut' : ¬ RandRegSparse.T43.CutE M K := by
    rintro ⟨X, Y, hXY, hX, hY, h0⟩
    exact hcut X Y hXY hX hY h0
  have h := RandRegSparse.T4a.L_bound M p r K z₁ z₂ lam β K₀ hcut' hden1 hden2 hz hlam hβd hβ hd
    hK₀ hp0 hp1 hr0 hr1 hq hb1 hb2
  convert h using 4
  unfold RandRegSparse.T4a.cyc'
  congr 3
