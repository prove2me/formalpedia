-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.gridcase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:45.484622+00:00
-- url     : https://prove2.me/submissions/ececffec-d526-4b42-8f7c-ece1dd2b7919

import Mathlib
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs
import Theorems.hex_62.hex_7d.Thm_Menger_menger_set
import Theorems.hex_12.hex_58.Thm_RobertsonSeymour1986_GM5_ExGrid_trim_linkage
import Theorems.hex_a7.hex_0c.Thm_RobertsonSeymour1986_GM5_ExGrid_sep_meets_chain
import Theorems.hex_82.hex_4e.Thm_RobertsonSeymour1986_GM5_isMinor_trans
import Theorems.hex_80.hex_3a.Thm_RobertsonSeymour1986_GM5_ExGrid_grill_of_rows_cols
import Theorems.hex_87.hex_22.Thm_RobertsonSeymour1986_GM5_ExGrid_grid_of_grill

open RobertsonSeymour1986.GM5 RobertsonSeymour1986.GM5.ExGrid

set_option linter.unusedSectionVars false
namespace ExGrid_gridcase_aux

variable {V : Type} [DecidableEq V]

theorem reach_seg (H : SimpleGraph V) (A : Set V) (l : List V) (i j : ℕ) (hij : i ≤ j)
    (hj : j < l.length)
    (hadj : ∀ k (hk : k + 1 < l.length), i ≤ k → k < j → H.Adj l[k] l[k+1])
    (hA : ∀ k (hk : k < l.length), i ≤ k → k ≤ j → l[k] ∈ A) :
    (H.induce A).Reachable ⟨l[i], hA i (by omega) le_rfl hij⟩ ⟨l[j], hA j hj hij le_rfl⟩ := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 := ih (by omega) (fun k hk h1 h2 => hadj k hk h1 (by omega))
      (fun k hk h1 h2 => hA k hk h1 (by omega))
    refine h1.trans ?_
    exact SimpleGraph.Adj.reachable (hadj j (by omega) hij (by omega))

theorem reach_seg' (H : SimpleGraph V) (A : Set V) (l : List V) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length)
    (hadj : ∀ k (hk : k + 1 < l.length), H.Adj l[k] l[k+1])
    (hA : ∀ k (hk : k < l.length), min i j ≤ k → k ≤ max i j → l[k] ∈ A)
    (hai : l[i] ∈ A) (haj : l[j] ∈ A) :
    (H.induce A).Reachable ⟨l[i], hai⟩ ⟨l[j], haj⟩ := by
  rcases le_total i j with h | h
  · exact reach_seg H A l i j h hj (fun k hk _ _ => hadj k hk)
      (fun k hk h1 h2 => hA k hk (by omega) (by omega))
  · exact (reach_seg H A l j i h hi (fun k hk _ _ => hadj k hk)
      (fun k hk h1 h2 => hA k hk (by omega) (by omega))).symm

theorem sep_reach (H : SimpleGraph V) (U S T W : Finset V) (hW : Menger.IsABSep H U S T W)
    {a b : V} (ha : a ∈ ((U : Set V) \ (W : Set V))) (hb : b ∈ ((U : Set V) \ (W : Set V)))
    (haS : a ∈ S) (hbT : b ∈ T)
    (hr : (H.induce ((U : Set V) \ (W : Set V))).Reachable ⟨a, ha⟩ ⟨b, hb⟩) : False := by
  obtain ⟨w⟩ := hr
  let w' : H.Walk a b := w.map (SimpleGraph.Embedding.induce _).toHom
  have hsupp : ∀ v ∈ w'.support, v ∈ ((U : Set V) \ (W : Set V)) := by
    intro v hv
    have hv' : v ∈ (w.map (SimpleGraph.Embedding.induce _).toHom).support := hv
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv'
    obtain ⟨x, _, rfl⟩ := hv'
    exact x.2
  have hne : w'.support ≠ [] := by simp
  obtain ⟨x, hxW, hx⟩ := sep_meets_chain H U S T W hW w'.support hne w'.isChain_adj_support
    (fun v hv => (hsupp v hv).1)
    ⟨a, by rw [← SimpleGraph.Walk.cons_tail_support]; rfl, haS⟩
    ⟨b, by rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support], hbT⟩
  exact (hsupp x hx).2 hxW

theorem exists_sep (K : SimpleGraph V) (C S' T' : Finset V) (b : ℕ)
    (hno : ¬ ∃ L : List (List V), L.length = b ∧ IsLinkage K C S' T' L) :
    ∃ X : Finset V, X ⊆ C ∪ S' ∪ T' ∧ X.card < b ∧ Menger.IsABSep K (C ∪ S' ∪ T') S' T' X := by
  by_contra hcon
  apply hno
  apply trim_linkage K C S' T' b
  apply Menger.menger_set K (C ∪ S' ∪ T') S' T' (by intro x hx; simp [hx])
    (by intro x hx; simp [hx]) b
  intro X hX hsep
  by_contra h
  exact hcon ⟨X, hX, by omega, hsep⟩

theorem disj_of_mem {L : List (List V)} (h : L.Pairwise (fun p q => ∀ v ∈ p, v ∉ q)) {p q : List V}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : ∀ v ∈ p, v ∉ q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact List.pairwise_iff_getElem.1 h i j hi hj hij
  · exact absurd rfl hpq
  · intro v hv hv'; exact List.pairwise_iff_getElem.1 h j i hj hi hij v hv' hv

theorem nodup_of_disj {L : List (List V)} (h : L.Pairwise (fun p q => ∀ v ∈ p, v ∉ q))
    (hne : ∀ p ∈ L, p ≠ []) : L.Nodup := by
  refine h.imp_of_mem ?_
  intro p q hp _ hpq heq
  subst heq
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil p (hne p hp)
  exact hpq v hv hv

theorem count_exact (Q : List (List V)) (hQd : Q.Pairwise (fun p q => ∀ v ∈ p, v ∉ q))
    (hne : ∀ p ∈ Q, p ≠ []) (Q0 : List V) (hQ0 : Q0 ∈ Q) (X : Finset V)
    (hX : X.card < Q.length)
    (hmeet : ∀ R ∈ Q, R ≠ Q0 → ∃ x ∈ X, x ∈ R) :
    (∀ R ∈ Q, R ≠ Q0 → ∀ x ∈ X, ∀ y ∈ X, x ∈ R → y ∈ R → x = y) ∧ ∀ x ∈ X, x ∉ Q0 := by
  have hnd := nodup_of_disj hQd hne
  set F := Q.toFinset.erase Q0 with hF
  have hFc : F.card = Q.length - 1 := by
    rw [hF, Finset.card_erase_of_mem (List.mem_toFinset.2 hQ0), List.toFinset_card_of_nodup hnd]
  let t : List V → Finset V := fun R => X.filter (· ∈ R)
  have hdisj : (F : Set (List V)).PairwiseDisjoint t := by
    intro R hR R' hR' hRR'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [t, Finset.mem_filter] at hx hx'
    have hR1 : R ∈ Q := List.mem_toFinset.1 (Finset.mem_of_mem_erase hR)
    have hR2 : R' ∈ Q := List.mem_toFinset.1 (Finset.mem_of_mem_erase hR')
    exact disj_of_mem hQd hR1 hR2 hRR' x hx.2 hx'.2
  have hsub : F.biUnion t ⊆ X := by
    intro x hx; simp only [Finset.mem_biUnion, t, Finset.mem_filter] at hx
    obtain ⟨_, _, h⟩ := hx; exact h.1
  have hcard := Finset.card_biUnion hdisj
  have hge : ∀ R ∈ F, 1 ≤ (t R).card := by
    intro R hR
    have hR1 : R ∈ Q := List.mem_toFinset.1 (Finset.mem_of_mem_erase hR)
    obtain ⟨x, hxX, hxR⟩ := hmeet R hR1 (Finset.ne_of_mem_erase hR)
    exact Finset.card_pos.2 ⟨x, by simp [t, hxX, hxR]⟩
  have hsum1 : ∑ R ∈ F, 1 ≤ ∑ R ∈ F, (t R).card := Finset.sum_le_sum hge
  have hle := Finset.card_le_card hsub
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
  have heq : ∑ R ∈ F, (t R).card = ∑ R ∈ F, 1 := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]; omega
  have hone := (Finset.sum_eq_sum_iff_of_le hge).1 heq.symm
  have hbu : F.biUnion t = X := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, ?_⟩
  · intro R hR hRQ x hx y hy hxR hyR
    have hRF : R ∈ F := Finset.mem_erase.2 ⟨hRQ, List.mem_toFinset.2 hR⟩
    have h1 := (hone R hRF).symm
    exact Finset.card_le_one.1 (le_of_eq h1) x (by simp [t, hx, hxR]) y (by simp [t, hy, hyR])
  · intro x hx hxQ
    rw [← hbu] at hx
    simp only [Finset.mem_biUnion, t, Finset.mem_filter] at hx
    obtain ⟨R, hR, _, hxR⟩ := hx
    have hR1 : R ∈ Q := List.mem_toFinset.1 (Finset.mem_of_mem_erase hR)
    exact disj_of_mem hQd hR1 hQ0 (Finset.ne_of_mem_erase hR) x hxR hxQ

/-- membership of consecutive pair in edgesL -/
theorem mem_edgesL_idx (L : List (List V)) (p : List V) (hp : p ∈ L) (i : ℕ)
    (hi : i + 1 < p.length) : s(p[i], p[i+1]) ∈ edgesL L := by
  refine ⟨p, hp, ?_⟩
  rw [List.mem_map]
  refine ⟨(p[i], p[i+1]), ?_, rfl⟩
  rw [List.mem_iff_getElem]
  refine ⟨i, by simp; omega, ?_⟩
  simp [List.getElem_zip, List.getElem_tail]

theorem pathsGraph_adj_idx (L : List (List V)) (p : List V) (hp : p ∈ L) (hnd : p.Nodup) (i : ℕ)
    (hi : i + 1 < p.length) : (pathsGraph L).Adj p[i] p[i+1] := by
  rw [pathsGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨mem_edgesL_idx L p hp i hi, ?_⟩
  intro h
  have := (List.Nodup.getElem_inj_iff hnd).1 h
  omega

theorem edgesL_mem_same (L : List (List V)) (x y : V) (h : s(x, y) ∈ edgesL L) :
    ∃ p ∈ L, x ∈ p ∧ y ∈ p := by
  obtain ⟨p, hp, he⟩ := h
  rw [List.mem_map] at he
  obtain ⟨⟨a, c⟩, hac, he⟩ := he
  have ha : a ∈ p := (List.of_mem_zip hac).1
  have hc : c ∈ p := List.mem_of_mem_tail (List.of_mem_zip hac).2
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨p, hp, h1 ▸ ha, h2 ▸ hc⟩
  · exact ⟨p, hp, h2 ▸ hc, h1 ▸ ha⟩

theorem edge_ne_idx (p : List V) (hnd : p.Nodup) (k a : ℕ) (hk : k + 1 < p.length)
    (ha : a + 1 < p.length) (hka : k ≠ a) : s(p[k], p[k+1]) ≠ s(p[a], p[a+1]) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hka ((List.Nodup.getElem_inj_iff hnd).1 h1)
  · have e1 := (List.Nodup.getElem_inj_iff hnd).1 h1
    have e2 := (List.Nodup.getElem_inj_iff hnd).1 h2
    omega

theorem mem_inner_idx (p : List V) (k : ℕ) (hk0 : 0 < k) (hk : k + 1 < p.length) :
    p[k] ∈ ExGrid.inner p := by
  rw [ExGrid.inner, List.mem_iff_getElem]
  refine ⟨k - 1, by simp; omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  congr 1; omega

theorem cpath_mem (G : SimpleGraph V) (C S T : Finset V) (p : List V) (hp : IsCPath G C S T p)
    (v : V) (hv : v ∈ p) : v ∈ C ∪ S ∪ T := by
  obtain ⟨⟨hne, _, _⟩, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
  by_cases h0 : k = 0
  · subst h0
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at ha
    cases ha; simp [haS]
  by_cases hl : k + 1 = p.length
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
    cases hb
    have : p[k] = p[p.length - 1] := by congr 1; omega
    rw [this]; simp [hbT]
  · have := hin _ (mem_inner_idx p k (by omega) (by omega))
    simp [this]

theorem cpath_mem_between (G : SimpleGraph V) (C S T : Finset V) (U : Set V)
    (hCU : ∀ v ∈ C, v ∈ U) (p : List V) (hp : IsCPath G C S T p) (lo hi k : ℕ)
    (hlo : lo < p.length) (hhi : hi < p.length) (hk : k < p.length)
    (h1 : lo ≤ k) (h2 : k ≤ hi) (hulo : p[lo] ∈ U) (huhi : p[hi] ∈ U) : p[k] ∈ U := by
  by_cases e1 : k = lo
  · subst e1; exact hulo
  by_cases e2 : k = hi
  · subst e2; exact huhi
  exact hCU _ (hp.2.2.2 _ (mem_inner_idx p k (by omega) (by omega)))

theorem reach_piece (L : List (List V)) (e : Sym2 V) (A : Set V) (p : List V) (hpL : p ∈ L)
    (hnd : p.Nodup) (i j : ℕ) (hi : i < p.length) (hj : j < p.length) (x y : V)
    (hx : p[i] = x) (hy : p[j] = y)
    (hne : ∀ k (hk : k + 1 < p.length), min i j ≤ k → k < max i j → s(p[k], p[k+1]) ≠ e)
    (hA : ∀ k (hk : k < p.length), min i j ≤ k → k ≤ max i j → p[k] ∈ A)
    (hxA : x ∈ A) (hyA : y ∈ A) :
    (((pathsGraph L).deleteEdges {e}).induce A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩ := by
  subst hx hy
  rcases le_total i j with h | h
  · exact reach_seg _ A p i j h hj
      (fun k hk h1 h2 => by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨pathsGraph_adj_idx L p hpL hnd k hk, by
          simpa using hne k hk (by omega) (by omega)⟩)
      (fun k hk h1 h2 => hA k hk (by omega) (by omega))
  · exact (reach_seg _ A p j i h hi
      (fun k hk h1 h2 => by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨pathsGraph_adj_idx L p hpL hnd k hk, by
          simpa using hne k hk (by omega) (by omega)⟩)
      (fun k hk h1 h2 => hA k hk (by omega) (by omega))).symm

theorem cpath_head (G : SimpleGraph V) (C S T : Finset V) (p : List V) (hp : IsCPath G C S T p)
    (h0 : 0 < p.length) : p[0] ∈ S := by
  obtain ⟨a, ha, haS⟩ := hp.2.1
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0] at ha
  cases ha; exact haS

theorem cpath_last (G : SimpleGraph V) (C S T : Finset V) (p : List V) (hp : IsCPath G C S T p)
    (h0 : p.length - 1 < p.length) : p[p.length - 1] ∈ T := by
  obtain ⟨a, ha, haS⟩ := hp.2.2.1
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h0] at ha
  cases ha; exact haS

/-- Labels: sort the paths of `Vs` by their last meeting position with `Q0`. -/
theorem labels (Q0 : List V) (Vs : List (List V))
    (hVd : Vs.Pairwise (fun p q => ∀ v ∈ p, v ∉ q)) (hVne : ∀ p ∈ Vs, p ≠ [])
    (hmeet : ∀ v ∈ Vs, ∃ x, x ∈ v ∧ x ∈ Q0) :
    ∃ (σ : ℕ → ℕ) (Vk : ℕ → List V),
      (∀ k < Vs.length, Vk k ∈ Vs) ∧
      (∀ k < Vs.length, ∃ h : σ k < Q0.length, Q0[σ k] ∈ Vk k) ∧
      (∀ k < Vs.length, ∀ j (hj : j < Q0.length), σ k < j → Q0[j] ∉ Vk k) ∧
      (∀ k k', k' < Vs.length → k < k' → σ k < σ k') := by
  classical
  have hnd := nodup_of_disj hVd hVne
  let lam : List V → ℕ := fun W =>
    ((Finset.range Q0.length).filter (fun i => ∃ h : i < Q0.length, Q0[i] ∈ W)).sup id
  have hlam : ∀ W ∈ Vs, ∃ h : lam W < Q0.length, Q0[lam W] ∈ W := by
    intro W hW
    obtain ⟨x, hxW, hxQ⟩ := hmeet W hW
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxQ
    have hne : ((Finset.range Q0.length).filter (fun i => ∃ h : i < Q0.length, Q0[i] ∈ W)).Nonempty :=
      ⟨i, by simp [hi, hxW]⟩
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup _ hne id
    have : lam W = j := hjeq
    rw [Finset.mem_filter] at hj
    obtain ⟨_, hj1, hj2⟩ := hj
    rw [this]; exact ⟨hj1, hj2⟩
  have hlast : ∀ W, ∀ j (hj : j < Q0.length), Q0[j] ∈ W → j ≤ lam W := by
    intro W j hj hjW
    exact Finset.le_sup (f := id) (by simp [hj, hjW])
  have hinj : Set.InjOn lam (Vs.toFinset : Set (List V)) := by
    intro W hW W' hW' heq
    simp only [Finset.mem_coe, List.mem_toFinset] at hW hW'
    by_contra hne
    obtain ⟨h1, h2⟩ := hlam W hW
    obtain ⟨h1', h2'⟩ := hlam W' hW'
    have : Q0[lam W] ∈ W' := by
      have e : Q0[lam W] = Q0[lam W'] := by simp [heq]
      rw [e]; exact h2'
    exact disj_of_mem hVd hW hW' hne _ h2 this
  let Λ := Vs.toFinset.image lam
  have hΛ : Λ.card = Vs.length := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]
  let emb := Λ.orderEmbOfFin hΛ
  let σ : ℕ → ℕ := fun k => if h : k < Vs.length then emb ⟨k, h⟩ else 0
  have hσmem : ∀ k (h : k < Vs.length), ∃ W ∈ Vs, lam W = σ k := by
    intro k h
    have := Λ.orderEmbOfFin_mem hΛ ⟨k, h⟩
    simp only [Λ, Finset.mem_image, List.mem_toFinset] at this
    obtain ⟨W, hW, hWe⟩ := this
    exact ⟨W, hW, by
      show lam W = (if h : k < Vs.length then emb ⟨k, h⟩ else 0)
      rw [dif_pos h]; exact hWe⟩
  let Vk : ℕ → List V := fun k => if h : k < Vs.length then Classical.choose (hσmem k h) else []
  have hVk : ∀ k (h : k < Vs.length), Vk k ∈ Vs ∧ lam (Vk k) = σ k := by
    intro k h
    simp only [Vk, h, dite_true]
    exact Classical.choose_spec (hσmem k h)
  refine ⟨σ, Vk, fun k hk => (hVk k hk).1, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := hlam (Vk k) (hVk k hk).1
    rw [(hVk k hk).2] at h1
    refine ⟨h1, ?_⟩
    have e : Q0[σ k] = Q0[lam (Vk k)] := by simp [(hVk k hk).2]
    rw [e]; exact h2
  · intro k hk j hj hlt hmem
    have := hlast (Vk k) j hj hmem
    rw [(hVk k hk).2] at this
    omega
  · intro k k' hk' hkk'
    have hk : k < Vs.length := by omega
    simp only [σ, hk, hk', dite_true]
    exact emb.strictMono (show (⟨k, hk⟩ : Fin Vs.length) < ⟨k', hk'⟩ from hkk')

theorem flatten_segs (R : List V) (d : ℕ) (q : ℕ → ℕ) (h0 : q 0 = 0) (hd : q d = R.length)
    (hmono : ∀ n, n < d → q n ≤ q (n+1)) :
    (List.ofFn (fun n : Fin d => (R.take (q (n.val+1))).drop (q n.val))).flatten = R := by
  have key : ∀ k, k ≤ d →
      (List.ofFn (fun n : Fin k => (R.take (q (n.val+1))).drop (q n.val))).flatten = R.take (q k) := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
      simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [ih (by omega)]
      have hm := hmono k (by omega)
      conv_lhs => rw [show List.take (q k) R = List.take (q k) (List.take (q (k+1)) R) by
        rw [List.take_take, min_eq_left hm]]
      exact List.take_append_drop _ _
  rw [key d le_rfl, hd, List.take_length]

theorem mem_seg_iff (R : List V) (a c : ℕ) (v : V) :
    v ∈ (R.take c).drop a ↔ ∃ i, ∃ h : i < R.length, a ≤ i ∧ i < c ∧ R[i] = v := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
    simp only [List.length_drop, List.length_take] at hj
    refine ⟨a + j, by omega, by omega, by omega, ?_⟩
    simp [List.getElem_drop, List.getElem_take]
  · rintro ⟨i, hi, h1, h2, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i - a, by simp; omega, ?_⟩
    simp only [List.getElem_drop, List.getElem_take]
    congr 1; omega

theorem edge_ne_idx2 (p : List V) (hnd : p.Nodup) (k a c : ℕ) (hk : k + 1 < p.length)
    (ha : a < p.length) (hc : c < p.length) (hac : c = a + 1) (hka : k ≠ a) :
    s(p[k], p[k+1]) ≠ s(p[a], p[c]) := by
  subst hac; exact edge_ne_idx p hnd k a hk hc hka

theorem not_mem_edge_of_disj (R Q0 : List V) (hRQ0 : ∀ v ∈ R, v ∉ Q0) (k : ℕ)
    (hk : k + 1 < R.length) (x y : V) (hx : x ∈ Q0) (hy : y ∈ Q0) : s(R[k], R[k+1]) ≠ s(x, y) := by
  intro h
  have hm : R[k] ∈ s(x, y) := h ▸ Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.1 hm with h1 | h1
  · exact hRQ0 _ (List.getElem_mem _) (h1 ▸ hx)
  · exact hRQ0 _ (List.getElem_mem _) (h1 ▸ hy)

/-- Through-`V` reachability helper. -/
theorem reach_via (G : SimpleGraph V) (C S T : Finset V) (P Q : List (List V)) (e : Sym2 V)
    (A : Set V) (U : Set V) (hCU : ∀ v ∈ C, v ∈ U) (_hAU : ∀ v, v ∈ U → v ∉ A → False → False)
    (V0 : List V) (hV : V0 ∈ P) (hVc : IsCPath G C S T V0) (heP : e ∉ edgesL P)
    (hVA : ∀ v ∈ V0, v ∈ U → v ∈ A)
    (x y : V) (hxV : x ∈ V0) (hyV : y ∈ V0) (hxU : x ∈ U) (hyU : y ∈ U) (hxA : x ∈ A) (hyA : y ∈ A) :
    (((pathsGraph (P ++ Q)).deleteEdges {e}).induce A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩ := by
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hxV
  obtain ⟨a', ha', rfl⟩ := List.mem_iff_getElem.1 hyV
  have hnd := hVc.1.2.1
  have hU : ∀ k (hk : k < V0.length), min a a' ≤ k → k ≤ max a a' → V0[k] ∈ U := by
    intro k hk h1 h2
    by_cases e1 : k = a
    · subst e1; exact hxU
    by_cases e2 : k = a'
    · subst e2; exact hyU
    exact hCU _ (hVc.2.2.2 _ (mem_inner_idx V0 k (by omega) (by omega)))
  refine reach_piece (P ++ Q) e A V0 (List.mem_append_left _ hV) hnd a a' ha ha' _ _ rfl rfl ?_ ?_ hxA hyA
  · intro k hk _ _ h
    exact heP (h ▸ mem_edgesL_idx P V0 hV k hk)
  · intro k hk h1 h2
    exact hVA _ (List.getElem_mem _) (hU k hk h1 h2)

theorem keyL (G : SimpleGraph V) (C S T S' T' : Finset V) (P Q : List (List V))
    (hP : IsLinkage G C S T P) (hQ : IsLinkage G C S' T' Q)
    (Q0 R V0 : List V) (hQ0 : Q0 ∈ Q) (hR : R ∈ Q) (hRQ0 : ∀ v ∈ R, v ∉ Q0) (hV : V0 ∈ P)
    (c : ℕ) (hc0 : 0 < c) (hcL : c < Q0.length) (u : ℕ) (hu : u < Q0.length) (hcu : c ≤ u)
    (huV : Q0[u] ∈ V0) (X : Finset V)
    (hsep : Menger.IsABSep ((pathsGraph (P ++ Q)).deleteEdges {s(Q0[c-1], Q0[c])})
      (C ∪ S' ∪ T') S' T' X)
    (hXQ0 : ∀ x ∈ X, x ∉ Q0) (hVX : ∀ v ∈ V0, v ∉ X) (heP : s(Q0[c-1], Q0[c]) ∉ edgesL P)
    (i : ℕ) (hi : i < R.length) (hiV : R[i] ∈ V0) : ∃ j, ∃ _ : j < i, R[j] ∈ X := by
  by_contra hcon
  push Not at hcon
  set U := C ∪ S' ∪ T' with hUdef
  set e := s(Q0[c-1], Q0[c]) with hedef
  set A : Set V := (U : Set V) \ (X : Set V) with hAdef
  have hRc : IsCPath G C S' T' R := hQ.1 R hR
  have hQ0c : IsCPath G C S' T' Q0 := hQ.1 Q0 hQ0
  have hVc : IsCPath G C S T V0 := hP.1 V0 hV
  have hiX : R[i] ∉ X := hVX _ hiV
  have hRU : ∀ v ∈ R, v ∈ (U : Set V) := fun v hv => by
    simpa [U] using cpath_mem G C S' T' R hRc v hv
  have hQ0U : ∀ v ∈ Q0, v ∈ (U : Set V) := fun v hv => by
    simpa [U] using cpath_mem G C S' T' Q0 hQ0c v hv
  have hRA : ∀ k (hk : k < R.length), k ≤ i → R[k] ∈ A := by
    intro k hk hki
    refine ⟨hRU _ (List.getElem_mem _), ?_⟩
    rcases Nat.lt_or_ge k i with h | h
    · exact hcon k h
    · have : k = i := by omega
      subst this; exact hiX
  have hQ0A : ∀ k (hk : k < Q0.length), Q0[k] ∈ A := fun k hk =>
    ⟨hQ0U _ (List.getElem_mem _), fun hx => hXQ0 _ hx (List.getElem_mem _)⟩
  have r1 := reach_piece (P ++ Q) e A R (List.mem_append_right _ hR) hRc.1.2.1 0 i (by omega) hi
    _ _ rfl rfl
    (fun k hk _ _ => not_mem_edge_of_disj R Q0 hRQ0 k hk _ _ (List.getElem_mem _) (List.getElem_mem _))
    (fun k hk _ h2 => hRA k hk (by simpa using h2)) (hRA 0 (by omega) (by omega)) (hRA i hi le_rfl)
  have r2 := reach_via G C S T P Q e A U (fun v hv => by simp [U, hv]) (fun _ _ _ h => h)
    V0 hV hVc heP (fun v hv hvU => ⟨hvU, hVX v hv⟩) R[i] Q0[u] hiV huV
    (hRU _ (List.getElem_mem _)) (hQ0U _ (List.getElem_mem _)) (hRA i hi le_rfl) (hQ0A u hu)
  have r3 := reach_piece (P ++ Q) e A Q0 (List.mem_append_right _ hQ0) hQ0c.1.2.1 u
    (Q0.length - 1) hu (by omega) _ _ rfl rfl
    (fun k hk h1 _ => edge_ne_idx2 Q0 hQ0c.1.2.1 k (c-1) c hk (by omega) hcL (by omega)
      (by rw [min_eq_left (by omega : u ≤ Q0.length - 1)] at h1; omega))
    (fun k hk _ _ => hQ0A k hk) (hQ0A u hu) (hQ0A _ (by omega))
  exact sep_reach _ U S' T' X hsep (hRA 0 (by omega) (by omega)) (hQ0A _ (by omega))
    (cpath_head G C S' T' R hRc (by omega)) (cpath_last G C S' T' Q0 hQ0c (by omega))
    (r1.trans (r2.trans r3))

theorem keyR (G : SimpleGraph V) (C S T S' T' : Finset V) (P Q : List (List V))
    (hP : IsLinkage G C S T P) (hQ : IsLinkage G C S' T' Q)
    (Q0 R V0 : List V) (hQ0 : Q0 ∈ Q) (hR : R ∈ Q) (hRQ0 : ∀ v ∈ R, v ∉ Q0) (hV : V0 ∈ P)
    (c : ℕ) (hc0 : 0 < c) (hcL : c < Q0.length) (u : ℕ) (hu : u < Q0.length) (hcu : u < c)
    (huV : Q0[u] ∈ V0) (X : Finset V)
    (hsep : Menger.IsABSep ((pathsGraph (P ++ Q)).deleteEdges {s(Q0[c-1], Q0[c])})
      (C ∪ S' ∪ T') S' T' X)
    (hXQ0 : ∀ x ∈ X, x ∉ Q0) (hVX : ∀ v ∈ V0, v ∉ X) (heP : s(Q0[c-1], Q0[c]) ∉ edgesL P)
    (i : ℕ) (hi : i < R.length) (hiV : R[i] ∈ V0) :
    ∃ j, ∃ _ : j < R.length, i < j ∧ R[j] ∈ X := by
  by_contra hcon
  push Not at hcon
  set U := C ∪ S' ∪ T' with hUdef
  set e := s(Q0[c-1], Q0[c]) with hedef
  set A : Set V := (U : Set V) \ (X : Set V) with hAdef
  have hRc : IsCPath G C S' T' R := hQ.1 R hR
  have hQ0c : IsCPath G C S' T' Q0 := hQ.1 Q0 hQ0
  have hVc : IsCPath G C S T V0 := hP.1 V0 hV
  have hiX : R[i] ∉ X := hVX _ hiV
  have hRU : ∀ v ∈ R, v ∈ (U : Set V) := fun v hv => by
    simpa [U] using cpath_mem G C S' T' R hRc v hv
  have hQ0U : ∀ v ∈ Q0, v ∈ (U : Set V) := fun v hv => by
    simpa [U] using cpath_mem G C S' T' Q0 hQ0c v hv
  have hRA : ∀ k (hk : k < R.length), i ≤ k → R[k] ∈ A := by
    intro k hk hki
    refine ⟨hRU _ (List.getElem_mem _), ?_⟩
    rcases Nat.lt_or_ge i k with h | h
    · exact hcon k hk h
    · have : k = i := by omega
      subst this; exact hiX
  have hQ0A : ∀ k (hk : k < Q0.length), Q0[k] ∈ A := fun k hk =>
    ⟨hQ0U _ (List.getElem_mem _), fun hx => hXQ0 _ hx (List.getElem_mem _)⟩
  have r1 := reach_piece (P ++ Q) e A Q0 (List.mem_append_right _ hQ0) hQ0c.1.2.1 0 u
    (by omega) hu _ _ rfl rfl
    (fun k hk _ h2 => edge_ne_idx2 Q0 hQ0c.1.2.1 k (c-1) c hk (by omega) hcL (by omega)
      (by have : k < u := by simpa using h2
          omega))
    (fun k hk _ _ => hQ0A k hk) (hQ0A 0 (by omega)) (hQ0A u hu)
  have r2 := reach_via G C S T P Q e A U (fun v hv => by simp [U, hv]) (fun _ _ _ h => h)
    V0 hV hVc heP (fun v hv hvU => ⟨hvU, hVX v hv⟩) Q0[u] R[i] huV hiV
    (hQ0U _ (List.getElem_mem _)) (hRU _ (List.getElem_mem _)) (hQ0A u hu) (hRA i hi le_rfl)
  have r3 := reach_piece (P ++ Q) e A R (List.mem_append_right _ hR) hRc.1.2.1 i (R.length - 1)
    hi (by omega) _ _ rfl rfl
    (fun k hk _ _ => not_mem_edge_of_disj R Q0 hRQ0 k hk _ _ (List.getElem_mem _) (List.getElem_mem _))
    (fun k hk h1 _ => hRA k hk (by
      rcases le_total i (R.length - 1) with h | h
      · rw [min_eq_left h] at h1; exact h1
      · omega)) (hRA i hi le_rfl) (hRA _ (by omega) (by omega))
  exact sep_reach _ U S' T' X hsep (hQ0A 0 (by omega)) (hRA _ (by omega) (by omega))
    (cpath_head G C S' T' Q0 hQ0c (by omega)) (cpath_last G C S' T' R hRc (by omega))
    (r1.trans (r2.trans r3))

end ExGrid_gridcase_aux

namespace ExGrid_gridcase_aux

theorem arith1 (d b : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) : d * ((d - 1) * (b - 1) + 1) ≤ d ^ 2 * b := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_two, mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

theorem getElem_eq_of_idx {α : Type} (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i] = l[j] := by subst h; rfl

end ExGrid_gridcase_aux

open ExGrid_gridcase_aux in
theorem solution (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C S T S' T' : Finset V) (P Q : List (List V)) (hP : IsLinkage G C S T P)
    (hQ : IsLinkage G C S' T' Q)
    (hcrit : ∀ e ∈ edgesL Q, e ∉ edgesL P → ¬ ∃ L : List (List V), L.length = Q.length ∧
      IsLinkage ((pathsGraph (P ++ Q)).deleteEdges {e}) C S' T' L)
    (Vs Hs : List (List V)) (hV : Vs.Sublist P) (hH : Hs.Sublist Q)
    (hmeet : ∀ v ∈ Vs, ∀ q ∈ Hs, ∃ x, x ∈ v ∧ x ∈ q)
    (hHlen : Hs.length = Nrows r + 1) (hVlen : Dcols r ^ 2 * Q.length ≤ Vs.length) :
    IsMinor (grid r) G := by
  classical
  have hPne : ∀ p ∈ P, p ≠ [] := fun p hp => (hP.1 p hp).1.1
  have hQne : ∀ p ∈ Q, p ≠ [] := fun p hp => (hQ.1 p hp).1.1
  have hVsd : Vs.Pairwise (fun p q => ∀ v ∈ p, v ∉ q) := hP.2.sublist hV
  have hHsd : Hs.Pairwise (fun p q => ∀ v ∈ p, v ∉ q) := hQ.2.sublist hH
  obtain ⟨Q0, rows, rfl⟩ : ∃ Q0 rows, Hs = Q0 :: rows := by
    cases Hs with
    | nil => simp at hHlen
    | cons a l => exact ⟨a, l, rfl⟩
  have hrowslen : rows.length = Nrows r := by simpa using hHlen
  have hQ0Q : Q0 ∈ Q := hH.subset (List.mem_cons_self ..)
  have hrowsQ : ∀ R ∈ rows, R ∈ Q := fun R hR => hH.subset (List.mem_cons_of_mem _ hR)
  have hrowsdisjQ0 : ∀ R ∈ rows, ∀ v ∈ R, v ∉ Q0 := by
    intro R hR v hv hv0
    exact (List.pairwise_cons.1 hHsd).1 R hR v hv0 hv
  have hrowsd : rows.Pairwise (fun p q => ∀ v ∈ p, v ∉ q) := (List.pairwise_cons.1 hHsd).2
  have hQ0c := hQ.1 Q0 hQ0Q
  have hQ0nd : Q0.Nodup := hQ0c.1.2.1
  have hb1 : 1 ≤ Q.length := List.length_pos_of_mem hQ0Q
  have hd1 : 1 ≤ Dcols r := by
    unfold Dcols Nrows; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  set b := Q.length with hbdef
  set d := Dcols r with hddef
  set N := Nrows r with hNdef
  set D := (d - 1) * (b - 1) + 1 with hDdef
  have hm : d * D ≤ Vs.length := le_trans (arith1 d b hd1 hb1) hVlen
  obtain ⟨σ, Vk, hVkVs, hσQ, hσlast, hσmono⟩ := labels Q0 Vs hVsd
    (fun p hp => hPne p (hV.subset hp))
    (fun v hv => by
      obtain ⟨x, hx1, hx2⟩ := hmeet v hv Q0 (List.mem_cons_self ..)
      exact ⟨x, hx1, hx2⟩)
  set m := Vs.length with hmdef
  have hVkinj : ∀ k k', k < m → k' < m → Vk k = Vk k' → k = k' := by
    intro k k' hk hk' heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨h1, h2⟩ := hσQ k' hk'
      exact hσlast k hk (σ k') h1 (hσmono k k' hk' h) (heq ▸ h2)
    · obtain ⟨h1, h2⟩ := hσQ k hk
      exact hσlast k' hk' (σ k) h1 (hσmono k' k hk h) (heq ▸ h2)
  have hσle : ∀ k k', k' < m → k ≤ k' → σ k ≤ σ k' := by
    intro k k' hk' h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact le_of_lt (hσmono k k' hk' h)
    · rw [h]
  -- cut positions
  let c : ℕ → ℕ := fun n => σ (n * D - 1) + 1
  have hnD : ∀ n, n < d → n * D + D ≤ m := by
    intro n hn
    calc n * D + D = (n + 1) * D := by ring
      _ ≤ d * D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ m := hm
  have hcL : ∀ n, 1 ≤ n → n < d → c n < Q0.length ∧ 0 < c n := by
    intro n h1 h2
    have hnD1 : 1 ≤ n * D := Nat.one_le_iff_ne_zero.2 (by positivity)
    have := hnD n h2
    have hlt := hσmono (n * D - 1) (n * D) (by omega) (by omega)
    obtain ⟨hq, _⟩ := hσQ (n * D) (by omega)
    exact ⟨by simp only [c]; omega, by simp only [c]; omega⟩
  have heP : ∀ n (h1 : 1 ≤ n) (h2 : n < d),
      s(Q0[c n - 1]'(by have := hcL n h1 h2; omega), Q0[c n]'(hcL n h1 h2).1) ∉ edgesL P := by
    intro n h1 h2 he
    obtain ⟨p, hp, hx, hy⟩ := edgesL_mem_same P _ _ he
    have hnD1 : 1 ≤ n * D := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hk : n * D - 1 < m := by have := hnD n h2; omega
    obtain ⟨hq, hqV⟩ := hσQ (n * D - 1) hk
    have e1 : Q0[c n - 1]'(by have := hcL n h1 h2; omega) = Q0[σ (n * D - 1)] :=
      getElem_eq_of_idx Q0 _ _ _ _ (by simp only [c]; omega)
    rw [e1] at hx
    have hpV : p = Vk (n * D - 1) := by
      by_contra hne
      exact disj_of_mem hP.2 hp (hV.subset (hVkVs _ hk)) hne _ hx hqV
    subst hpV
    exact hσlast (n * D - 1) hk (c n) (hcL n h1 h2).1 (by simp only [c]; omega) hy
  -- separators
  have hsepex : ∀ n, ∃ X : Finset V, ∀ (h1 : 1 ≤ n) (h2 : n < d), X.card < b ∧
      Menger.IsABSep ((pathsGraph (P ++ Q)).deleteEdges
        {s(Q0[c n - 1]'(by have := hcL n h1 h2; omega), Q0[c n]'(hcL n h1 h2).1)})
        (C ∪ S' ∪ T') S' T' X := by
    intro n
    by_cases h : 1 ≤ n ∧ n < d
    · have hmem : s(Q0[c n - 1]'(by have := hcL n h.1 h.2; omega), Q0[c n]'(hcL n h.1 h.2).1)
          ∈ edgesL Q := by
        have := mem_edgesL_idx Q Q0 hQ0Q (c n - 1) (by have := hcL n h.1 h.2; omega)
        rwa [getElem_eq_of_idx Q0 (c n - 1 + 1) (c n) _ (hcL n h.1 h.2).1
          (by have := hcL n h.1 h.2; omega)] at this
      obtain ⟨X, _, hXc, hXs⟩ := exists_sep _ C S' T' b (hcrit _ hmem (heP n h.1 h.2))
      exact ⟨X, fun _ _ => ⟨hXc, hXs⟩⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose X hX using hsepex
  have hmeetX : ∀ n (h1 : 1 ≤ n) (h2 : n < d), ∀ R ∈ Q, R ≠ Q0 → ∃ x ∈ X n, x ∈ R := by
    intro n h1 h2 R hR hRQ0
    have hRc := hQ.1 R hR
    have hdisj := disj_of_mem hQ.2 hR hQ0Q hRQ0
    exact sep_meets_chain _ _ S' T' (X n) (hX n h1 h2).2 R hRc.1.1
      (List.isChain_iff_getElem.2 fun k hk => by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨pathsGraph_adj_idx (P ++ Q) R (List.mem_append_right _ hR) hRc.1.2.1 k hk, ?_⟩
        simpa using not_mem_edge_of_disj R Q0 hdisj k hk _ _ (List.getElem_mem _)
          (List.getElem_mem _))
      (fun v hv => cpath_mem G C S' T' R hRc v hv) hRc.2.1 hRc.2.2.1
  have hexact : ∀ n (h1 : 1 ≤ n) (h2 : n < d),
      (∀ R ∈ Q, R ≠ Q0 → ∀ x ∈ X n, ∀ y ∈ X n, x ∈ R → y ∈ R → x = y) ∧ ∀ x ∈ X n, x ∉ Q0 :=
    fun n h1 h2 => count_exact Q hQ.2 hQne Q0 hQ0Q (X n) (hX n h1 h2).1 (hmeetX n h1 h2)
  -- the union of separators
  set Sall := (Finset.Ico 1 d).biUnion X with hSall
  have hScard : Sall.card ≤ (d - 1) * (b - 1) := by
    refine le_trans Finset.card_biUnion_le ?_
    have := Finset.sum_le_card_nsmul (Finset.Ico 1 d) (fun n => (X n).card) (b - 1)
      (fun n hn => by
        rw [Finset.mem_Ico] at hn
        have := (hX n hn.1 hn.2).1; omega)
    simpa [Nat.card_Ico] using this
  -- selection of columns
  have hsel : ∀ n, ∃ k, n < d → n * D ≤ k ∧ k < n * D + D ∧ ∀ v ∈ Vk k, v ∉ Sall := by
    intro n
    by_cases hn : n < d
    · by_contra hcon
      have hcon' : ∀ k, n * D ≤ k → k < n * D + D → ∃ v ∈ Vk k, v ∈ Sall := by
        intro k h1 h2
        by_contra h
        push Not at h
        exact hcon ⟨k, fun _ => ⟨h1, h2, h⟩⟩
      choose f hf using hcon'
      have hcard : (Finset.Ico (n * D) (n * D + D)).card ≤ Sall.card := by
        refine Finset.card_le_card_of_injOn (fun k => if h : n * D ≤ k ∧ k < n * D + D then
          f k h.1 h.2 else Q0.head (hQne Q0 hQ0Q)) ?_ ?_
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_Ico] at hk
          simp only [hk, and_self, dite_true]
          exact (hf k hk.1 hk.2).2
        · intro k hk k' hk' heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hk hk'
          simp only [hk, hk', and_self, dite_true] at heq
          have hkm : k < m := by have := hnD n hn; omega
          have hkm' : k' < m := by have := hnD n hn; omega
          apply hVkinj k k' hkm hkm'
          by_contra hne
          exact disj_of_mem hVsd (hVkVs k hkm) (hVkVs k' hkm') hne _ (hf k hk.1 hk.2).1
            (heq ▸ (hf k' hk'.1 hk'.2).1)
      simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hcard
      omega
    · exact ⟨0, fun h => absurd h hn⟩
  choose kk hkk using hsel
  have hkkm : ∀ n, n < d → kk n < m := fun n hn => by
    have := hnD n hn; have := (hkk n hn).2.1; omega
  let Vn : ℕ → List V := fun n => Vk (kk n)
  let u : ℕ → ℕ := fun n => σ (kk n)
  have hVnVs : ∀ n, n < d → Vn n ∈ Vs := fun n hn => hVkVs _ (hkkm n hn)
  have hVnP : ∀ n, n < d → Vn n ∈ P := fun n hn => hV.subset (hVnVs n hn)
  have hVnX : ∀ n, n < d → ∀ n', 1 ≤ n' → n' < d → ∀ v ∈ Vn n, v ∉ X n' := by
    intro n hn n' h1 h2 v hv hvX
    exact (hkk n hn).2.2 v hv (Finset.mem_biUnion.2 ⟨n', Finset.mem_Ico.2 ⟨h1, h2⟩, hvX⟩)
  have hcu : ∀ n, 1 ≤ n → n < d → c n ≤ u n := by
    intro n h1 h2
    have hnD1 : 1 ≤ n * D := Nat.one_le_iff_ne_zero.2 (by positivity)
    have := hσmono (n * D - 1) (kk n) (hkkm n h2) (by have := (hkk n h2).1; omega)
    simp only [c, u]; omega
  have huc : ∀ n, n + 1 < d → u n < c (n + 1) := by
    intro n h2
    have := hσle (kk n) ((n + 1) * D - 1) (by have := hnD (n+1) h2; omega)
      (by have := (hkk n (by omega)).2.1; rw [add_mul, one_mul]; omega)
    simp only [c, u]; omega
  -- rows
  let Rf : Fin N → List V := fun s => rows[s.val]'(by rw [hrowslen]; exact s.2)
  have hRfmem : ∀ s, Rf s ∈ rows := fun s => List.getElem_mem _
  have hRfQ : ∀ s, Rf s ∈ Q := fun s => hrowsQ _ (hRfmem s)
  have hRfc : ∀ s, IsCPath G C S' T' (Rf s) := fun s => hQ.1 _ (hRfQ s)
  have hRfne : ∀ s, Rf s ≠ Q0 := by
    intro s h
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hQne _ (hRfQ s))
    exact hrowsdisjQ0 _ (hRfmem s) v hv (h ▸ hv)
  -- key per row
  have hkey : ∀ (s : Fin N) n, n < d → ∀ i (hi : i < (Rf s).length), (Rf s)[i] ∈ Vn n →
      (1 ≤ n → ∃ j, ∃ _ : j < i, (Rf s)[j] ∈ X n) ∧
      (n + 1 < d → ∃ j, ∃ _ : j < (Rf s).length, i < j ∧ (Rf s)[j] ∈ X (n + 1)) := by
    intro s n hn i hi hiV
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · obtain ⟨hu1, hu2⟩ := hσQ (kk n) (hkkm n hn)
      exact keyL G C S T S' T' P Q hP hQ Q0 (Rf s) (Vn n) hQ0Q (hRfQ s)
        (hrowsdisjQ0 _ (hRfmem s)) (hVnP n hn) (c n) (hcL n h1 hn).2 (hcL n h1 hn).1 (u n) hu1
        (hcu n h1 hn) hu2 (X n) (hX n h1 hn).2 (hexact n h1 hn).2 (hVnX n hn n h1 hn)
        (heP n h1 hn) i hi hiV
    · obtain ⟨hu1, hu2⟩ := hσQ (kk n) (hkkm n hn)
      exact keyR G C S T S' T' P Q hP hQ Q0 (Rf s) (Vn n) hQ0Q (hRfQ s)
        (hrowsdisjQ0 _ (hRfmem s)) (hVnP n hn) (c (n+1)) (hcL (n+1) (by omega) h2).2
        (hcL (n+1) (by omega) h2).1 (u n) hu1 (huc n h2) hu2 (X (n+1))
        (hX (n+1) (by omega) h2).2 (hexact (n+1) (by omega) h2).2
        (hVnX n hn (n+1) (by omega) h2) (heP (n+1) (by omega) h2) i hi hiV
  -- positions of separator vertices on rows
  have hposex : ∀ (s : Fin N) (n : ℕ), ∃ j, 1 ≤ n → n < d →
      ∃ h : j < (Rf s).length, (Rf s)[j] ∈ X n := by
    intro s n
    by_cases h : 1 ≤ n ∧ n < d
    · obtain ⟨x, hxX, hxR⟩ := hmeetX n h.1 h.2 (Rf s) (hRfQ s) (hRfne s)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hxR
      exact ⟨j, fun _ _ => ⟨hj, hxX⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose pos hpos using hposex
  have hposU : ∀ (s : Fin N) n (h1 : 1 ≤ n) (h2 : n < d) j (hj : j < (Rf s).length),
      (Rf s)[j] ∈ X n → j = pos s n := by
    intro s n h1 h2 j hj hjX
    obtain ⟨hp, hpX⟩ := hpos s n h1 h2
    have := (hexact n h1 h2).1 (Rf s) (hRfQ s) (hRfne s) _ hjX _ hpX (List.getElem_mem _)
      (List.getElem_mem _)
    exact (List.Nodup.getElem_inj_iff (hRfc s).1.2.1).1 this
  let q : Fin N → ℕ → ℕ := fun s n =>
    if n = 0 then 0 else if n < d then pos s n + 1 else (Rf s).length
  have hkey2 : ∀ (s : Fin N) n, n < d → ∀ i (hi : i < (Rf s).length), (Rf s)[i] ∈ Vn n →
      q s n ≤ i ∧ i < q s (n + 1) := by
    intro s n hn i hi hiV
    obtain ⟨hk1, hk2⟩ := hkey s n hn i hi hiV
    constructor
    · by_cases h0 : n = 0
      · simp [q, h0]
      · obtain ⟨j, hj, hjX⟩ := hk1 (by omega)
        have := hposU s n (by omega) hn j (by omega) hjX
        simp only [q, h0, hn, if_false, if_true]; omega
    · by_cases h2 : n + 1 < d
      · obtain ⟨j, hj, hij, hjX⟩ := hk2 h2
        have := hposU s (n+1) (by omega) h2 j hj hjX
        simp only [q, h2, if_true, Nat.add_one_ne_zero, if_false]; omega
      · simp only [q, h2, if_false, Nat.add_one_ne_zero]; exact hi
  have hexi : ∀ (s : Fin N) n, n < d → ∃ i, ∃ hi : i < (Rf s).length, (Rf s)[i] ∈ Vn n := by
    intro s n hn
    obtain ⟨x, hx1, hx2⟩ := hmeet (Vn n) (hVnVs n hn) (Rf s)
      (List.mem_cons_of_mem _ (hRfmem s))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx2
    exact ⟨i, hi, hx1⟩
  let seg : Fin N → Fin d → List V := fun s n => ((Rf s).take (q s (n.val + 1))).drop (q s n.val)
  have hflat : ∀ s, (List.ofFn (seg s)).flatten = Rf s := by
    intro s
    apply flatten_segs (Rf s) d (q s) (by simp [q])
      (by simp only [q]; rw [if_neg (by omega), if_neg (lt_irrefl _)])
    intro n hn
    obtain ⟨i, hi, hiV⟩ := hexi s n hn
    have := hkey2 s n hn i hi hiV
    omega
  obtain ⟨Γ, hΓ, hΓG⟩ := grill_of_rows_cols G N d (by rw [hNdef]; unfold Nrows; omega) seg
    (fun n => Vn n.val)
    (fun s => by rw [hflat s]; exact (hRfc s).1)
    (fun s n => by
      obtain ⟨i, hi, hiV⟩ := hexi s n.val n.2
      have := hkey2 s n.val n.2 i hi hiV
      intro hnil
      have hmem : (Rf s)[i] ∈ seg s n := (mem_seg_iff _ _ _ _).2 ⟨i, hi, this.1, this.2, rfl⟩
      rw [hnil] at hmem; simp at hmem)
    (fun s s' hss' v hv => by
      rw [hflat] at hv ⊢
      intro hv'
      have hlt : s.val < rows.length := by rw [hrowslen]; exact s.2
      have hlt' : s'.val < rows.length := by rw [hrowslen]; exact s'.2
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hss') with h | h
      · exact List.pairwise_iff_getElem.1 hrowsd s.val s'.val hlt hlt' h v hv hv'
      · exact List.pairwise_iff_getElem.1 hrowsd s'.val s.val hlt' hlt h v hv' hv)
    (fun n => (hP.1 _ (hVnP n.val n.2)).1)
    (fun n n' hnn' v hv hv' => by
      have hne : kk n.val ≠ kk n'.val := by
        have a1 := hkk n.val n.2
        have a2 := hkk n'.val n'.2
        intro heq
        have hne' : n.val ≠ n'.val := Fin.val_ne_of_ne hnn'
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · have : n.val * D + D ≤ n'.val * D := by
            calc n.val * D + D = (n.val + 1) * D := by ring
              _ ≤ n'.val * D := Nat.mul_le_mul_right _ h
          omega
        · have : n'.val * D + D ≤ n.val * D := by
            calc n'.val * D + D = (n'.val + 1) * D := by ring
              _ ≤ n.val * D := Nat.mul_le_mul_right _ h
          omega
      have hVne : Vn n.val ≠ Vn n'.val := fun h =>
        hne (hVkinj _ _ (hkkm _ n.2) (hkkm _ n'.2) h)
      exact disj_of_mem hVsd (hVnVs _ n.2) (hVnVs _ n'.2) hVne v hv hv')
    (fun n s => by
      obtain ⟨i, hi, hiV⟩ := hexi s n.val n.2
      have := hkey2 s n.val n.2 i hi hiV
      exact ⟨(Rf s)[i], hiV, (mem_seg_iff _ _ _ _).2 ⟨i, hi, this.1, this.2, rfl⟩⟩)
    (fun n s v hv hvr => by
      rw [hflat] at hvr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvr
      have := hkey2 s n.val n.2 i hi hv
      exact (mem_seg_iff _ _ _ _).2 ⟨i, hi, this.1, this.2, rfl⟩)
  have hgrid := grid_of_grill r hr (N := N) (D := d) (by rw [hNdef]; unfold Nrows; exact le_rfl)
    (by rw [hddef, hNdef]; unfold Dcols; exact le_rfl) Γ hΓ
  exact isMinor_trans hgrid hΓG
