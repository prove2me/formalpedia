-- Prove2me | solution 1 for MCPoise.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:37:43.922539+00:00
-- url     : https://prove2.me/submissions/61af84bf-2d37-4016-9d92-09f32672817f

import Mathlib
import Definitions.hex_58.hex_e1.Def_MCPoise_MultirootLP
import Definitions.hex_84.hex_12.Def_MCPoise_IsStage1

open MCPoise

theorem MCP_pos_card {α : Type*} [DecidableEq α] (l : List α) (e : α) :
    ((Finset.range l.length).filter fun i => l[i]? = some e).card = l.count e := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.count_append]
    have h1 : (Finset.range l.length).filter (fun i => (l ++ [a])[i]? = some e)
        = (Finset.range l.length).filter (fun i => l[i]? = some e) := by
      apply Finset.filter_congr
      intro i hi
      rw [Finset.mem_range] at hi
      rw [List.getElem?_append_left hi]
    rw [h1]
    by_cases h : a = e
    · subst h; simp [ih]
    · simp [h, ih]

theorem MCP_forall2_mem {α β : Type*} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) : ∀ b ∈ l2, ∃ a ∈ l1, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih b hb
      exact ⟨a, by simp [ha], hr⟩

theorem MCP_pEdges_eq {V : Type*} (l : List V) :
    pEdges l = (l.zip l.tail).map (fun uv => s(uv.1, uv.2)) := by
  simp [pEdges, List.zip_eq_zipWith, List.map_zipWith]

section
variable {V : Type*} [DecidableEq V]

theorem MCP_exists_pos (M : MGraph V) (p : MPath V) (hp : IsMPath M p) (e : Sym2 V)
    (he : e ∈ pEdges p.vs) : ∃ i ∈ p.es, M.edges[i]? = some e := by
  rw [MCP_pEdges_eq, List.mem_map] at he
  obtain ⟨uv, huv, rfl⟩ := he
  exact MCP_forall2_mem hp.2 uv huv

theorem MCP_count_le (M : MGraph V) (Q : List (MPath V))
    (hQ : ∀ p ∈ Q, IsMPath M p) (hpw : Q.Pairwise fun p p' => ∀ e ∈ p.es, e ∉ p'.es)
    (e : Sym2 V) :
    (Finset.univ.filter fun q : Fin Q.length => e ∈ pEdges Q[q].vs).card ≤ M.edges.count e := by
  classical
  rw [← MCP_pos_card]
  have hex : ∀ q : Fin Q.length, e ∈ pEdges Q[q].vs → ∃ i ∈ Q[q].es, M.edges[i]? = some e :=
    fun q hq => MCP_exists_pos M Q[q] (hQ _ (List.getElem_mem _)) e hq
  let g : Fin Q.length → ℕ := fun q =>
    if h : e ∈ pEdges Q[q].vs then Classical.choose (hex q h) else 0
  have hg : ∀ q : Fin Q.length, ∀ h : e ∈ pEdges Q[q].vs,
      g q ∈ Q[q].es ∧ M.edges[g q]? = some e := by
    intro q h
    have := Classical.choose_spec (hex q h)
    simp only [g, dif_pos h]
    exact this
  apply Finset.card_le_card_of_injOn g
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    have h2 := (hg q hq).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, h2⟩
    by_contra hlt
    rw [List.getElem?_eq_none (not_lt.1 hlt)] at h2
    exact absurd h2 (by simp)
  · intro q hq q' hq' hqq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    by_contra hne
    have h1 := (hg q hq).1
    have h2 := (hg q' hq').1
    rw [hqq] at h1
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hpw q.1 q'.1 q.2 q'.2 hlt _ h1 h2
    · exact hpw q'.1 q.1 q'.2 q.2 hlt _ h2 h1

theorem MCP_ends_le (S : Finset V) (l : List V) :
    (S.filter fun t => l.head? = some t ∨ l.getLast? = some t).card ≤ 2 := by
  calc (S.filter fun t => l.head? = some t ∨ l.getLast? = some t).card
      ≤ (l.head?.toFinset ∪ l.getLast?.toFinset).card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter] at ht
        simp only [Finset.mem_union, Option.mem_toFinset, Option.mem_def]
        exact ht.2
    _ ≤ l.head?.toFinset.card + l.getLast?.toFinset.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add
        · rw [Option.card_toFinset]; cases l.head? <;> simp
        · rw [Option.card_toFinset]; cases l.getLast? <;> simp
    _ = 2 := rfl

theorem MCP_pEdges_mem {W : Type*} (l : List W) : ∀ a b, s(a, b) ∈ pEdges l → a ∈ l ∧ b ∈ l := by
  intro a b h
  rw [MCP_pEdges_eq, List.mem_map] at h
  obtain ⟨uv, huv, he⟩ := h
  have h1 := (List.of_mem_zip huv).1
  have h2 := List.mem_of_mem_tail (List.of_mem_zip huv).2
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

theorem MCP_pEdges_nodup {W : Type*} (l : List W) (h : l.Nodup) : (pEdges l).Nodup := by
  induction l with
  | nil => simp [pEdges]
  | cons x rest ih =>
    cases rest with
    | nil => simp [pEdges]
    | cons y rest =>
      have : pEdges (x :: y :: rest) = s(x, y) :: pEdges (y :: rest) := by simp [pEdges]
      rw [this, List.nodup_cons]
      rw [List.nodup_cons] at h
      exact ⟨fun hm => h.1 (MCP_pEdges_mem _ x y hm).1, ih h.2⟩

theorem MCP_fin_filter_card {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun q : Fin l.length => P l[q]).card = (l.filter P).length := by
  rw [Finset.card_filter]
  have := Fin.sum_univ_fun_getElem l (fun x => if P x then 1 else 0)
  simp only [Fin.getElem_fin]
  rw [this, ← List.countP_eq_length_filter]
  clear this
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    by_cases h : P a <;> simp [h, add_comm]

theorem MCP_pathSet_finite [Fintype V] (G : SimpleGraph V) (a b : V) (d : ℕ) :
    (pathSet G a b d).Finite := by
  have h : ({l : List V | l.Nodup}).Finite := by
    have : Finite {l : List V // l.Nodup} := inferInstance
    exact Set.finite_coe_iff.1 this
  exact h.subset (fun p hp => hp.1.1)

theorem MCP_load_nonneg (P : Set (List V)) (f : List V → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p)
    (e : Sym2 V) : 0 ≤ pathLoad P f e := by
  unfold pathLoad
  exact finsum_nonneg (fun p => finsum_nonneg (fun hp => hf p hp.1))

theorem MCP_load_sum [Fintype V] (G : SimpleGraph V) (a b : V) (d : ℕ) (f : List V → ℝ)
    (hf : ∀ p ∈ pathSet G a b d, 0 ≤ f p) (hu : ∑ᶠ p ∈ pathSet G a b d, f p = 1) :
    ∑ e : Sym2 V, pathLoad (pathSet G a b d) f e ≤ d := by
  classical
  have hfin := MCP_pathSet_finite G a b d
  set PF := hfin.toFinset with hPF
  have hmem : ∀ p, p ∈ PF ↔ p ∈ pathSet G a b d := fun p => by simp [hPF]
  have h1 : ∀ e : Sym2 V, pathLoad (pathSet G a b d) f e
      = ∑ p ∈ PF, if e ∈ pEdges p then f p else 0 := by
    intro e
    unfold pathLoad
    have : {p ∈ pathSet G a b d | e ∈ pEdges p} = ↑(PF.filter fun p => e ∈ pEdges p) := by
      ext p; simp [hmem]
    rw [this, finsum_mem_coe_finset, Finset.sum_filter]
  have h2 : ∑ p ∈ PF, f p = 1 := by
    rw [← hu]
    have : pathSet G a b d = ↑PF := by ext p; simp [hmem]
    rw [this, finsum_mem_coe_finset]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ p ∈ PF, ∑ e : Sym2 V, (if e ∈ pEdges p then f p else 0)
      = ∑ p ∈ PF, f p * ((pEdges p).toFinset.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        have hs : (Finset.univ.filter fun e : Sym2 V => e ∈ pEdges p) = (pEdges p).toFinset := by
          ext e; simp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hs]
    _ ≤ ∑ p ∈ PF, f p * (d : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (hmem p).1 hp
        apply mul_le_mul_of_nonneg_left _ (hf p hp')
        have := (List.toFinset_card_le (pEdges p)).trans hp'.2
        exact_mod_cast this
    _ = d := by rw [← Finset.sum_mul, h2, one_mul]

end

theorem MCP_double {V : Type*} [DecidableEq V] (S : Finset V) (Q : List (MPath V))
    (Qt : V → Finset (Fin Q.length))
    (hend : ∀ t ∈ S, ∀ q ∈ Qt t, Q[q].vs.head? = some t ∨ Q[q].vs.getLast? = some t)
    (P : Fin Q.length → Prop) [DecidablePred P] :
    ∑ t ∈ S, ((Qt t).filter P).card ≤ 2 * (Finset.univ.filter P).card := by
  classical
  calc ∑ t ∈ S, ((Qt t).filter P).card
      ≤ ∑ t ∈ S, ∑ q ∈ Finset.univ.filter P,
          (if Q[q].vs.head? = some t ∨ Q[q].vs.getLast? = some t then 1 else 0) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [← Finset.card_filter]
        apply Finset.card_le_card
        intro q hq
        rw [Finset.mem_filter] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq.2, hend t ht q hq.1⟩
    _ = ∑ q ∈ Finset.univ.filter P,
          (S.filter fun t => Q[q].vs.head? = some t ∨ Q[q].vs.getLast? = some t).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.card_filter]
    _ ≤ ∑ q ∈ Finset.univ.filter P, 2 := by
        apply Finset.sum_le_sum
        intro q _
        exact MCP_ends_le S _
    _ = 2 * (Finset.univ.filter P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem MCP_29_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : V)
    (S : Finset V) (Lp : ℕ) (f : V → List V → ℝ) (xh : Sym2 V → ℝ) (C : ℕ) (M : MGraph V)
    (Q : List (MPath V)) (Qt : V → Finset (Fin Q.length))
    (hs : IsStage1 G r S Lp f xh C M Q Qt)
    (hf : ∀ t ∈ S, ∀ p ∈ pathSet G r t Lp, 0 ≤ f t p)
    (hu : ∀ t ∈ S, ∑ᶠ p ∈ pathSet G r t Lp, f t p = 1) :
    (Q.filter fun p => 4 * Lp < p.es.length).length * 4 ≤ S.card * C ∧
      S.card ≤ 3 * (Sprime S Lp C Q Qt).card := by
  classical
  set N := (Finset.univ.filter fun q : Fin Q.length => 4 * Lp < Q[q].es.length).card with hN
  have hNeq : (Q.filter fun p => 4 * Lp < p.es.length).length = N := by
    rw [hN]
    exact (MCP_fin_filter_card Q (fun p => 4 * Lp < p.es.length)).symm
  have hmp : ∀ p ∈ Q, IsMPath M p := fun p hp => (hs.packing.1 p hp).1
  -- step a
  have hlen : ∀ q : Fin Q.length,
      ∑ e : Sym2 V, (if e ∈ pEdges Q[q].vs then 1 else 0) = Q[q].es.length := by
    intro q
    have hq := hmp Q[q] (List.getElem_mem _)
    rw [← Finset.card_filter]
    have h1 : (Finset.univ.filter fun e : Sym2 V => e ∈ pEdges Q[q].vs) = (pEdges Q[q].vs).toFinset := by
      ext e; simp
    rw [h1, List.toFinset_card_of_nodup (MCP_pEdges_nodup _ hq.1), hq.2.length_eq, MCP_pEdges_eq,
      List.length_map]
  have ha : N * (4 * Lp + 1) ≤ ∑ e : Sym2 V, M.edges.count e := by
    calc N * (4 * Lp + 1)
        = ∑ q ∈ Finset.univ.filter (fun q : Fin Q.length => 4 * Lp < Q[q].es.length), (4 * Lp + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin Q.length => 4 * Lp < Q[q].es.length),
            ∑ e : Sym2 V, (if e ∈ pEdges Q[q].vs then 1 else 0) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [hlen q]
          have := (Finset.mem_filter.1 hq).2
          omega
      _ ≤ ∑ q : Fin Q.length, ∑ e : Sym2 V, (if e ∈ pEdges Q[q].vs then 1 else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _; exact Nat.zero_le _
      _ = ∑ e : Sym2 V, (Finset.univ.filter fun q : Fin Q.length => e ∈ pEdges Q[q].vs).card := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro e _
          rw [← Finset.card_filter]
      _ ≤ ∑ e : Sym2 V, M.edges.count e := by
          apply Finset.sum_le_sum
          intro e _
          exact MCP_count_le M Q hmp hs.packing.2 e
  -- step b
  have hCnn : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hload : ∀ t ∈ S, ∀ e, 0 ≤ pathLoad (pathSet G r t Lp) (f t) e :=
    fun t ht e => MCP_load_nonneg _ _ (hf t ht) e
  have hb : ((∑ e : Sym2 V, M.edges.count e : ℕ) : ℝ) ≤ (C : ℝ) * ((S.card : ℝ) * Lp) := by
    push_cast
    calc ∑ e : Sym2 V, (M.edges.count e : ℝ)
        ≤ ∑ e : Sym2 V, (C : ℝ) * ∑ t ∈ S, pathLoad (pathSet G r t Lp) (f t) e := by
          apply Finset.sum_le_sum
          intro e _
          have hsum : 0 ≤ ∑ t ∈ S, pathLoad (pathSet G r t Lp) (f t) e :=
            Finset.sum_nonneg (fun t ht => hload t ht e)
          by_cases he : e ∈ G.edgeSet
          · rw [(hs.copies e).1 he]
            apply mul_le_mul_of_nonneg_left _ hCnn
            obtain ⟨t0, ht0, hx⟩ := (hs.normal e he).2
            rw [hx]
            exact Finset.single_le_sum (f := fun t => pathLoad (pathSet G r t Lp) (f t) e)
              (fun t ht => hload t ht e) ht0
          · rw [(hs.copies e).2 he]
            simp only [Nat.cast_zero]
            positivity
      _ = (C : ℝ) * ∑ t ∈ S, ∑ e : Sym2 V, pathLoad (pathSet G r t Lp) (f t) e := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (C : ℝ) * ∑ t ∈ S, (Lp : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hCnn
          apply Finset.sum_le_sum
          intro t ht
          exact MCP_load_sum G r t Lp (f t) (hf t ht) (hu t ht)
      _ = (C : ℝ) * ((S.card : ℝ) * Lp) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hc : N * (4 * Lp + 1) ≤ C * (S.card * Lp) := by
    have : ((N * (4 * Lp + 1) : ℕ) : ℝ) ≤ ((C * (S.card * Lp) : ℕ) : ℝ) := by
      have h1 : ((N * (4 * Lp + 1) : ℕ) : ℝ) ≤ ((∑ e : Sym2 V, M.edges.count e : ℕ) : ℝ) := by
        exact_mod_cast ha
      push_cast at h1 hb ⊢
      linarith
    exact_mod_cast this
  have h4N : N * 4 ≤ S.card * C := by
    rcases Nat.eq_zero_or_pos Lp with h0 | hpos
    · subst h0; simp at hc; simp [hc]
    · apply Nat.le_of_mul_le_mul_right _ hpos
      calc N * 4 * Lp ≤ N * (4 * Lp + 1) := by nlinarith
        _ ≤ C * (S.card * Lp) := hc
        _ = S.card * C * Lp := by ring
  refine ⟨by rw [hNeq]; exact h4N, ?_⟩
  -- part 2
  have hd := MCP_double S Q Qt hs.sel_end (fun q : Fin Q.length => 4 * Lp < Q[q].es.length)
  have hC := hs.C_pos
  have hbig : ∀ t ∈ S \ Sprime S Lp C Q Qt,
      3 * C + 1 ≤ 4 * ((Qt t).filter fun q : Fin Q.length => 4 * Lp < Q[q].es.length).card := by
    intro t ht
    rw [Finset.mem_sdiff] at ht
    have h1 : ¬ C ≤ 4 * (surv Lp Q Qt t).card := fun h => ht.2 (Finset.mem_filter.2 ⟨ht.1, h⟩)
    have h2 := Finset.card_filter_add_card_filter_not (s := Qt t)
      (fun q : Fin Q.length => Q[q].es.length ≤ 4 * Lp)
    have h3 : (Qt t).filter (fun q : Fin Q.length => ¬ Q[q].es.length ≤ 4 * Lp)
        = (Qt t).filter (fun q : Fin Q.length => 4 * Lp < Q[q].es.length) := by
      apply Finset.filter_congr; intro q _; exact not_le
    rw [h3, hs.sel_card t ht.1] at h2
    have h4 : (surv Lp Q Qt t).card = ((Qt t).filter fun q : Fin Q.length => Q[q].es.length ≤ 4 * Lp).card := rfl
    omega
  have hsum : (S \ Sprime S Lp C Q Qt).card * (3 * C + 1) ≤ 2 * (S.card * C) := by
    calc (S \ Sprime S Lp C Q Qt).card * (3 * C + 1)
        = ∑ t ∈ S \ Sprime S Lp C Q Qt, (3 * C + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ S \ Sprime S Lp C Q Qt,
            4 * ((Qt t).filter fun q : Fin Q.length => 4 * Lp < Q[q].es.length).card :=
          Finset.sum_le_sum hbig
      _ ≤ ∑ t ∈ S, 4 * ((Qt t).filter fun q : Fin Q.length => 4 * Lp < Q[q].es.length).card := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          intro _ _ _; exact Nat.zero_le _
      _ = 4 * ∑ t ∈ S, ((Qt t).filter fun q : Fin Q.length => 4 * Lp < Q[q].es.length).card := by
          rw [Finset.mul_sum]
      _ ≤ 4 * (2 * N) := Nat.mul_le_mul_left _ hd
      _ ≤ 2 * (S.card * C) := by omega
  have hsub : Sprime S Lp C Q Qt ⊆ S := Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  by_contra hcon
  rw [not_le] at hcon
  have h5 : (2 * S.card + 1) * C ≤ 3 * (S \ Sprime S Lp C Q Qt).card * C :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {μ : ℕ} (r : Fin μ → V)
    (S : Fin μ → Finset V) (LΔ : ℝ) (Lp : ℕ) (x : Sym2 V → Fin μ → ℝ) (f : Fin μ → V → List V → ℝ)
    (hLP : MultirootLP G r S LΔ Lp x f) (j : Fin μ) (C : ℕ) (M : MGraph V) (Q : List (MPath V))
    (Qt : V → Finset (Fin Q.length))
    (hst : IsStage1 G (r j) (S j) Lp (f j) (fun e => x e j) C M Q Qt) :
    (Q.filter fun p => 4 * Lp < p.es.length).length * 4 ≤ (S j).card * C ∧
      (S j).card ≤ 3 * (Sprime (S j) Lp C Q Qt).card :=
  MCP_29_one G (r j) (S j) Lp (f j) (fun e => x e j) C M Q Qt hst
    (fun t ht p hp => (hLP.f_mem j t ht p hp).1) (fun t ht => hLP.unit j t ht)
