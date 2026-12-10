-- Prove2me | solution 1 for TuranMatching.ColorCritical.simonovits
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:23:23.927001+00:00
-- url     : https://prove2.me/submissions/12dc6ef0-c282-4b32-b1ee-b0127ab4a072

import Mathlib
import Definitions.hex_4a.hex_65.Def_TuranMatching_ColorCritical_Setting

open Finset SimpleGraph Function

namespace TuranMatchingPortSimonovits

open TuranMatching.ColorCritical

/-! ### 1. Potential-maximizer peeling & bipartite Erdős–Stone -/

private lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : S) :
    (G.induce (S.erase x.1 : Set V)).edgeFinset.card =
      (G.induce (S : Set V)).edgeFinset.card - (G.induce (S : Set V)).degree x := by
  let H : SimpleGraph S := G.induce (S : Set V)
  let e : G.induce (S.erase x.1 : Set V) ≃g H.induce ({x}ᶜ : Set S) :=
    { toFun := fun v =>
        ⟨⟨v.1, mem_of_mem_erase v.2⟩,
          fun h => (mem_erase.mp v.2).1 (congrArg Subtype.val h)⟩
      invFun := fun v =>
        ⟨v.1.1, mem_erase.mpr ⟨fun h => v.2 (Subtype.ext h), v.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  rw [e.card_edgeFinset_eq, H.card_edgeFinset_induce_compl_singleton x,
    H.card_edgeFinset_deleteIncidenceSet x]

private lemma twice_card_edgeFinset_le_mul_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ => Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma exists_induce_minDegree_ge_and_card_ge_of_card_edgeFinset_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hE : (γ + δ) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V,
      δ * (Fintype.card V : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 ∧
      γ * ((S.card : ℝ) - 1) ≤ ((G.induce (S : Set V)).minDegree : ℝ) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    refine ⟨∅, ?_, ?_⟩
    · simp [Fintype.card_eq_zero]
    · simp only [Finset.card_empty, Nat.cast_zero, zero_sub, mul_neg, mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) (G.induce ((∅ : Finset V) : Set V)).minDegree]
  | inr hV =>
    let Φ : Finset V → ℝ := fun S =>
      2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) -
        γ * (S.card : ℝ) * ((S.card : ℝ) - 1)
    obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V)) Φ
      Finset.univ_nonempty
    have huniv_iso : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, Finset.mem_univ v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hΦ_univ : δ * (Fintype.card V : ℝ) ^ 2 ≤ Φ Finset.univ := by
      dsimp [Φ]; rw [huniv_iso.card_edgeFinset_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    have hΦ_S : δ * (Fintype.card V : ℝ) ^ 2 ≤ Φ S :=
      hΦ_univ.trans (hSmax Finset.univ (Finset.mem_univ _))
    have hcardV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hΦ_S_pos : 0 < Φ S := lt_of_lt_of_le (by positivity) hΦ_S
    have hS_ne : S.Nonempty := by
      by_contra hS_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have hΦ_empty : Φ S = 0 := by
        subst hS_empty
        have hzero : (G.induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 := by
          have hle := twice_card_edgeFinset_le_mul_pred (G.induce ((∅ : Finset V) : Set V))
          have hcard_empty : Fintype.card ((∅ : Finset V) : Set V) = 0 := Fintype.card_coe _
          rw [hcard_empty] at hle; omega
        simp [Φ, hzero]
      linarith
    have hS_pos : 1 ≤ S.card := hS_ne.card_pos
    have hS_card_ge : δ * (Fintype.card V : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      have h2e : 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
          (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have hnat := twice_card_edgeFinset_le_mul_pred (G.induce (S : Set V))
        have hcard_S : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
        rw [hcard_S] at hnat
        have hcast : (2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ)) ≤
            ((S.card * (S.card - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub hS_pos, Nat.cast_one] at hcast
        exact hcast
      have hsub_nonneg : (0 : ℝ) ≤ (S.card : ℝ) - 1 := by
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_pos
        linarith
      have hγ_term : 0 ≤ γ * (S.card : ℝ) * ((S.card : ℝ) - 1) := by positivity
      have hΦ_le : Φ S ≤ (S.card : ℝ) ^ 2 := by
        dsimp [Φ]; nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
      exact hΦ_S.trans hΦ_le
    refine ⟨S, hS_card_ge, ?_⟩
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    obtain ⟨x, hx⟩ := exists_minimal_degree_vertex (G.induce (S : Set V))
    rw [hx]
    let T := S.erase x.1
    have hT_le : Φ T ≤ Φ S := hSmax T (Finset.mem_univ T)
    have hT_card : (T.card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem x.2, Nat.cast_sub hS_pos, Nat.cast_one]
    have hdeg_le : (G.induce (S : Set V)).degree x ≤ (G.induce (S : Set V)).edgeFinset.card := by
      rw [← card_incidenceFinset_eq_degree]
      exact Finset.card_le_card ((G.induce (S : Set V)).incidenceFinset_subset x)
    have hT_edges : ((G.induce (T : Set V)).edgeFinset.card : ℝ) =
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) - ((G.induce (S : Set V)).degree x : ℝ) := by
      rw [card_edgeFinset_induce_erase G S x, Nat.cast_sub hdeg_le]
    dsimp [Φ] at hT_le
    rw [hT_edges, hT_card] at hT_le
    linarith

private lemma iso_minDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : G.minDegree = H.minDegree :=
  le_antisymm (e.toCopy.minDegree_mono e.surjective)
    (e.symm.toCopy.minDegree_mono e.symm.surjective)

private lemma erdos_stone_bipartite (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V →
      η * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
      completeEquipartiteGraph 2 N ⊑ G := by
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨M_ES, hES⟩ := Filter.eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hη2 1 N)
  let M : ℕ := max (max M_ES 2) ⌈2 / η⌉₊
  let K : ℕ := ⌈1 / η⌉₊ + 1
  refine ⟨M * K, fun {V} _ G _ hn hE => ?_⟩
  have hE_peel : (η + η) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by linarith
  obtain ⟨S, hS_card_sq, hS_minDeg⟩ :=
    exists_induce_minDegree_ge_and_card_ge_of_card_edgeFinset_ge G hη.le hη hE_peel
  have hK_ge_one : (1 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.succ_pos _
  have hK_ge_div : 1 / η ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp [K]; exact_mod_cast Nat.le_succ _)
  have hK_sq : 1 ≤ η * (K : ℝ) ^ 2 := by
    have hK_sq_ge : 1 / η ≤ (K : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hK_sq_ge hη.le
    have hcancel : η * (1 / η) = 1 := by field_simp
    linarith
  have hM_le_S : M ≤ S.card := by
    have hn_cast : (M : ℝ) * (K : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hM_sq : (M : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      calc (M : ℝ) ^ 2 = (M : ℝ) ^ 2 * 1 := by ring
        _ ≤ (M : ℝ) ^ 2 * (η * (K : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hK_sq (sq_nonneg _)
        _ = η * ((M : ℝ) * (K : ℝ)) ^ 2 := by ring
        _ ≤ η * (Fintype.card V : ℝ) ^ 2 := by gcongr
        _ ≤ (S.card : ℝ) ^ 2 := hS_card_sq
    have hM_real : (M : ℝ) ≤ (S.card : ℝ) := by nlinarith
    exact_mod_cast hM_real
  have hM_ES_le : M_ES ≤ S.card := (le_trans (le_max_left M_ES 2) (le_max_left _ _)).trans hM_le_S
  have h2_le_S : 2 ≤ S.card := (le_trans (le_max_right M_ES 2) (le_max_left _ _)).trans hM_le_S
  have h2_div : 2 / η ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans ((by exact_mod_cast le_max_right (max M_ES 2) ⌈2 / η⌉₊ : (⌈2 / η⌉₊ : ℝ) ≤ M).trans
      (by exact_mod_cast hM_le_S))
  have hη_le_one : η ≤ 1 := by
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty (S : Set V) := hS_ne.to_subtype
    have hcard_S : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    have hlt : (G.induce (S : Set V)).minDegree < S.card := by
      rw [← hcard_S]; exact (G.induce (S : Set V)).minDegree_lt_card
    have hle_pred : ((G.induce (S : Set V)).minDegree : ℝ) ≤ (S.card : ℝ) - 1 := by
      have : (G.induce (S : Set V)).minDegree ≤ S.card - 1 := Nat.le_sub_one_of_lt hlt
      have hcast : ((G.induce (S : Set V)).minDegree : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; exact hcast
    have hpos : (0 : ℝ) < (S.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast h2_le_S
      linarith
    exact le_of_mul_le_mul_right (by linarith) hpos
  have hminDeg_S : (1 - 1 / ((1 : ℕ) : ℝ) + η / 2) * (S.card : ℝ) ≤
      ((G.induce (S : Set V)).minDegree : ℝ) := by
    have hηS : 1 ≤ (η / 2) * (S.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h2_div (show (0 : ℝ) ≤ η / 2 by positivity)
      have hcancel : (η / 2) * (2 / η) = 1 := by field_simp
      linarith
    simp only [Nat.cast_one, div_one, sub_self, zero_add]
    linarith
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let H : SimpleGraph (Fin S.card) := (G.induce (S : Set V)).comap e.symm
  let φ : H ≃g G.induce (S : Set V) := { e.symm with map_rel_iff' := Iff.rfl }
  have hminDeg_H : (H.minDegree : ℝ) ≥ (1 - 1 / ((1 : ℕ) : ℝ) + η / 2) * (S.card : ℝ) := by
    rw [iso_minDegree_eq φ]; exact hminDeg_S
  have hsub_H : completeEquipartiteGraph 2 N ⊑ H := hES S.card hM_ES_le hminDeg_H
  exact (hsub_H.trans ⟨φ.toCopy⟩).trans ⟨Copy.induce G (S : Set V)⟩

/-! ### 2. Color-critical embedding & complete equipartite embeddings -/

private lemma coloring_eq_of_deleteEdges_singleton {W : Type*} {H : SimpleGraph W} {r : ℕ}
    (hnot : ¬ H.Colorable r) {u v : W}
    (C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r)) :
    C u = C v := by
  by_contra hne
  apply hnot
  refine ⟨Coloring.mk C fun {a b} hab => ?_⟩
  by_cases he : s(a, b) = s(u, v)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact C.valid (deleteEdges_adj.mpr ⟨hab, Set.mem_singleton_iff.not.mpr he⟩)

private lemma exists_adj_deleteEdges_colorable {W : Type*} {H : SimpleGraph W} {r : ℕ}
    (hH : IsColorCritical H) (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ u v : W, H.Adj u v ∧
      Nonempty ((H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r)) ∧
      ∀ C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r), C u = C v := by
  obtain ⟨e, he_mem, hlt⟩ := hH
  induction e using Sym2.ind with | _ u v =>
  have hdel_le : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).chromaticNumber ≤ (r : ℕ∞) := by
    rw [hχ, Nat.cast_add, Nat.cast_one] at hlt
    exact Order.le_of_lt_add_one hlt
  have hcol : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Colorable r :=
    chromaticNumber_le_iff_colorable.mp hdel_le
  have hnot : ¬ H.Colorable r := by
    intro hc
    have hle : H.chromaticNumber ≤ (r : ℕ∞) := hc.chromaticNumber_le
    rw [hχ] at hle; norm_cast at hle; omega
  exact ⟨u, v, he_mem, hcol, fun C => coloring_eq_of_deleteEdges_singleton hnot C⟩

private lemma isContained_of_completeMultipartite_add_edge {W V : Type*} [Fintype W]
    {H : SimpleGraph W} {r : ℕ} (hH : IsColorCritical H)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞))
    {G : SimpleGraph V} {A : Fin r → Finset V}
    (hdisj : Pairwise (Disjoint on A))
    (hcard : ∀ i : Fin r, Fintype.card W ≤ #(A i))
    (hcomp : ∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃x : V⦄, x ∈ A i → ∀ ⦃y : V⦄, y ∈ A j → G.Adj x y)
    (hedge : ∃ i₀ : Fin r, ∃ x ∈ A i₀, ∃ y ∈ A i₀, G.Adj x y) :
    H ⊑ G := by
  classical
  obtain ⟨u, v, huv, ⟨C₀⟩, hCeq⟩ := exists_adj_deleteEdges_colorable hH hχ
  obtain ⟨i₀, x, hx, y, hy, hxy⟩ := hedge
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let σ : Fin r ≃ Fin r := Equiv.swap (C₀ u) i₀
  let C : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Coloring (Fin r) :=
    (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).recolorOfEquiv σ C₀
  have hCu : C u = i₀ := Equiv.swap_apply_left (C₀ u) i₀
  have hCv : C v = i₀ := (hCeq C).symm.trans hCu
  let F₀' : Finset W := ((univ.filter fun w => C w = i₀).erase u).erase v
  let A₀' : Finset V := ((A i₀).erase x).erase y
  have hcard_F₀' : #F₀' ≤ #A₀' := by
    have huF : u ∈ univ.filter (fun w => C w = i₀) := mem_filter.mpr ⟨mem_univ u, hCu⟩
    have hvF : v ∈ univ.filter (fun w => C w = i₀) := mem_filter.mpr ⟨mem_univ v, hCv⟩
    have hv_er : v ∈ (univ.filter (fun w => C w = i₀)).erase u :=
      mem_erase.mpr ⟨huv_ne.symm, hvF⟩
    have hy_er : y ∈ (A i₀).erase x := mem_erase.mpr ⟨hxy_ne.symm, hy⟩
    have hF_le : #(univ.filter fun w => C w = i₀) ≤ Fintype.card W := card_filter_le _ _
    have hA_ge : Fintype.card W ≤ #(A i₀) := hcard i₀
    rw [card_erase_of_mem hv_er, card_erase_of_mem huF, card_erase_of_mem hy_er, card_erase_of_mem hx]
    omega
  let g₀ : F₀' ↪ A₀' :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard_F₀')).some
  let g : ∀ i : Fin r, (univ : Finset W) ↪ A i := fun i =>
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard i)).some
  let f : W → V := fun w =>
    if hw_u : w = u then x
    else if hw_v : w = v then y
    else if hci : C w = i₀ then
      (g₀ ⟨w, mem_erase.mpr ⟨hw_v, mem_erase.mpr ⟨hw_u, mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).1
    else
      (g (C w) ⟨w, mem_univ w⟩).1
  have hf_mem : ∀ w : W, f w ∈ A (C w) := by
    intro w; dsimp only [f]
    split_ifs with hwu hwv hci
    · subst hwu; rwa [hCu]
    · subst hwv; rwa [hCv]
    · have hmem := (g₀ ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu,
        mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).2
      have hA₀ : (g₀ ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu,
        mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).1 ∈ A i₀ :=
        mem_of_mem_erase (mem_of_mem_erase hmem)
      exact Set.mem_of_mem_of_subset hA₀ (by rw [hci])
    · exact (g (C w) ⟨w, mem_univ w⟩).2
  have hf_u : f u = x := by simp [f]
  have hf_v : f v = y := by simp [f, huv_ne.symm]
  have hf_g₀ : ∀ (w : W) (hwu : w ≠ u) (hwv : w ≠ v) (hci : C w = i₀),
      f w = (g₀ ⟨w, mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu,
        mem_filter.mpr ⟨mem_univ w, hci⟩⟩⟩⟩).1 := fun w hwu hwv hci => by simp [f, hwu, hwv, hci]
  have hf_g : ∀ (w : W) (hci : C w ≠ i₀), f w = (g (C w) ⟨w, mem_univ w⟩).1 := fun w hci => by
    have hwu : w ≠ u := fun h => hci (h ▸ hCu)
    have hwv : w ≠ v := fun h => hci (h ▸ hCv)
    simp [f, hwu, hwv, hci]
  have hf_inj : Injective f := by
    intro w₁ w₂ hfeq
    have hcw : C w₁ = C w₂ := by
      by_contra hc_ne
      exact Finset.disjoint_left.mp (hdisj hc_ne) (hf_mem w₁) (hfeq ▸ hf_mem w₂)
    by_cases hci : C w₁ = i₀
    · have hci₂ : C w₂ = i₀ := hcw.symm.trans hci
      have hA₀_sub : ∀ z : F₀', (g₀ z).1 ≠ x ∧ (g₀ z).1 ≠ y := fun z => by
        have hz := (g₀ z).2
        exact ⟨(mem_erase.mp (mem_erase.mp hz).2).1, (mem_erase.mp hz).1⟩
      by_cases h1u : w₁ = u
      · rw [h1u, hf_u] at hfeq
        by_cases h2u : w₂ = u
        · exact h1u.trans h2u.symm
        · by_cases h2v : w₂ = v
          · rw [h2v, hf_v] at hfeq; exact (hxy_ne hfeq).elim
          · rw [hf_g₀ w₂ h2u h2v hci₂] at hfeq; exact ((hA₀_sub _).1 hfeq.symm).elim
      · by_cases h1v : w₁ = v
        · rw [h1v, hf_v] at hfeq
          by_cases h2u : w₂ = u
          · rw [h2u, hf_u] at hfeq; exact (hxy_ne hfeq.symm).elim
          · by_cases h2v : w₂ = v
            · exact h1v.trans h2v.symm
            · rw [hf_g₀ w₂ h2u h2v hci₂] at hfeq; exact ((hA₀_sub _).2 hfeq.symm).elim
        · rw [hf_g₀ w₁ h1u h1v hci] at hfeq
          by_cases h2u : w₂ = u
          · rw [h2u, hf_u] at hfeq; exact ((hA₀_sub _).1 hfeq).elim
          · by_cases h2v : w₂ = v
            · rw [h2v, hf_v] at hfeq; exact ((hA₀_sub _).2 hfeq).elim
            · rw [hf_g₀ w₂ h2u h2v hci₂] at hfeq
              exact congrArg Subtype.val (g₀.injective (Subtype.ext hfeq))
    · have hci₂ : C w₂ ≠ i₀ := fun h => hci (hcw.trans h)
      rw [hf_g w₁ hci, hf_g w₂ hci₂, ← hcw] at hfeq
      exact congrArg Subtype.val ((g (C w₁)).injective (Subtype.ext hfeq))
  refine ⟨⟨⟨f, fun {w₁ w₂} hadj => ?_⟩, hf_inj⟩⟩
  by_cases he : s(w₁, w₂) = s(u, v)
  · rw [Sym2.eq_iff] at he
    rcases he with ⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩
    · rw [hw₁, hw₂, hf_u, hf_v]; exact hxy
    · rw [hw₁, hw₂, hf_u, hf_v]; exact hxy.symm
  · have hdel : (H.deleteEdges ({s(u, v)} : Set (Sym2 W))).Adj w₁ w₂ :=
      deleteEdges_adj.mpr ⟨hadj, Set.mem_singleton_iff.not.mpr he⟩
    exact hcomp (C.valid hdel) (hf_mem w₁) (hf_mem w₂)

private lemma isContained_completeEquipartiteGraph_of_colorable_le
    {W : Type*} [Fintype W] {H : SimpleGraph W} {p t : ℕ}
    (hc : H.Colorable p) (ht : Fintype.card W ≤ t) :
    H ⊑ completeEquipartiteGraph p t := by
  classical
  obtain ⟨C⟩ := hc
  let idx : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  let f : W → Fin p × Fin t := fun w => (C w, ⟨idx w, (idx w).isLt.trans_le ht⟩)
  have hf_inj : Injective f := fun w₁ w₂ h => by
    have h2 : (⟨(idx w₁ : ℕ), (idx w₁).isLt.trans_le ht⟩ : Fin t) =
        ⟨(idx w₂ : ℕ), (idx w₂).isLt.trans_le ht⟩ := congrArg Prod.snd h
    exact idx.injective (Fin.ext (by simpa using congrArg Fin.val h2))
  refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, hf_inj⟩⟩
  rw [completeEquipartiteGraph_adj]; exact C.valid huv

private lemma completeEquipartiteGraph_isContained_of_parts {V : Type*} {p t : ℕ}
    {G : SimpleGraph V} {A : Fin p → Finset V}
    (hdisj : Pairwise (Disjoint on A))
    (hcard : ∀ i : Fin p, t ≤ #(A i))
    (hcomp : ∀ ⦃i j : Fin p⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → G.Adj u v) :
    completeEquipartiteGraph p t ⊑ G := by
  classical
  let emb : ∀ i : Fin p, Fin t ↪ A i := fun i =>
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard i)).some
  let f : Fin p × Fin t → V := fun x => (emb x.1 x.2).1
  have hf_inj : Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    change (emb i₁ j₁).1 = (emb i₂ j₂).1 at heq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) (emb i₁ j₁).2 (heq ▸ (emb i₂ j₂).2)
    subst hi
    exact Prod.ext rfl ((emb i₁).injective (Subtype.ext heq))
  refine ⟨⟨⟨f, fun {x y} hxy => ?_⟩, hf_inj⟩⟩
  rw [completeEquipartiteGraph_adj] at hxy
  exact hcomp hxy (emb x.1 x.2).2 (emb y.1 y.2).2

/-! ### 3. Regularity-free stability for high-min-degree `H`-free graphs -/

private lemma deleteEdges_colorable_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (B_tot : Finset V) (c : V → Fin r) {ε : ℝ} (hε : 0 ≤ ε)
    (hB_tot_card : (#B_tot : ℝ) ≤ (ε / 4) * (Fintype.card V : ℝ))
    (hVi_edges : ∀ i : Fin r,
      let Vi : Finset V := (univ \ B_tot).filter (fun v => c v = i)
      (#(G.induce (Vi : Set V)).edgeFinset : ℝ) ≤ (ε / (4 * (r : ℝ))) * (Fintype.card V : ℝ) ^ 2) :
    ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (#E : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
      (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  classical
  let m : ℕ := Fintype.card V
  let V_part : Fin r → Finset V := fun i => (univ \ B_tot).filter (fun v => c v = i)
  let emb : ∀ i : Fin r, Sym2 (V_part i : Set V) ↪ Sym2 V := fun _ =>
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_inc : Finset (Sym2 V) := B_tot.biUnion (fun v => G.incidenceFinset v)
  let E_int : Finset (Sym2 V) := univ.biUnion (fun i : Fin r => (G.induce (V_part i : Set V)).edgeFinset.map (emb i))
  let E : Finset (Sym2 V) := E_inc ∪ E_int
  have hE_sub : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    rcases mem_union.mp (mem_coe.mp he) with h1 | h2
    · rcases mem_biUnion.mp h1 with ⟨v, _, hv⟩
      exact G.incidenceSet_subset v ((G.mem_incidenceFinset v e).mp hv)
    · rcases mem_biUnion.mp h2 with ⟨i, _, hi⟩
      rcases mem_map.mp hi with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      exact (G.induce (V_part i : Set V)).mem_edgeFinset.mp he'
  have hE_inc_card : (#E_inc : ℝ) ≤ (ε / 4) * (m : ℝ) ^ 2 := by
    have hnat : #E_inc ≤ #B_tot * m := by
      calc #E_inc ≤ ∑ v ∈ B_tot, #(G.incidenceFinset v) := card_biUnion_le
        _ = ∑ v ∈ B_tot, G.degree v := sum_congr rfl fun v _ => G.card_incidenceFinset_eq_degree v
        _ ≤ ∑ _v ∈ B_tot, m := sum_le_sum fun v _ => by
            rw [← G.card_neighborFinset_eq_degree v]; exact card_le_univ _
        _ = #B_tot * m := by simp
    have hcast : (#E_inc : ℝ) ≤ (#B_tot : ℝ) * (m : ℝ) := by exact_mod_cast hnat
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [hB_tot_card]
  have hE_int_card : (#E_int : ℝ) ≤ (ε / 4) * (m : ℝ) ^ 2 := by
    have hnat : #E_int ≤ ∑ i : Fin r, #(G.induce (V_part i : Set V)).edgeFinset := by
      calc #E_int ≤ ∑ i : Fin r, #((G.induce (V_part i : Set V)).edgeFinset.map (emb i)) := card_biUnion_le
        _ = ∑ i : Fin r, #(G.induce (V_part i : Set V)).edgeFinset :=
            sum_congr rfl fun i _ => card_map _
    have hcast : (#E_int : ℝ) ≤ ∑ i : Fin r, (#(G.induce (V_part i : Set V)).edgeFinset : ℝ) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
    calc (#E_int : ℝ)
        ≤ ∑ i : Fin r, (#(G.induce (V_part i : Set V)).edgeFinset : ℝ) := hcast
      _ ≤ ∑ _i : Fin r, (ε / (4 * (r : ℝ))) * (m : ℝ) ^ 2 := sum_le_sum fun i _ => hVi_edges i
      _ = (r : ℝ) * ((ε / (4 * (r : ℝ))) * (m : ℝ) ^ 2) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (ε / 4) * (m : ℝ) ^ 2 := by
          have hr_ne : (r : ℝ) ≠ 0 := by positivity
          field_simp [hr_ne]
  have hE_card : (#E : ℝ) ≤ ε * (m : ℝ) ^ 2 := by
    have hu : (#E : ℝ) ≤ (#E_inc : ℝ) + (#E_int : ℝ) := by exact_mod_cast card_union_le E_inc E_int
    have hεm : 0 ≤ ε * (m : ℝ) ^ 2 := mul_nonneg hε (sq_nonneg (m : ℝ))
    linarith
  have hcol_del : (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
    refine ⟨Coloring.mk (fun v => if v ∈ B_tot then ⟨0, by omega⟩ else c v) ?_⟩
    intro u v huv hcol
    obtain ⟨huvG, huv_notE⟩ := deleteEdges_adj.mp huv
    have hu_not : u ∉ B_tot := fun huB =>
      huv_notE (mem_coe.mpr (mem_union_left E_int
        (mem_biUnion.mpr ⟨u, huB, (G.mem_incidenceFinset u _).mpr ⟨huvG, Sym2.mem_mk_left u v⟩⟩)))
    have hv_not : v ∉ B_tot := fun hvB =>
      huv_notE (mem_coe.mpr (mem_union_left E_int
        (mem_biUnion.mpr ⟨v, hvB, (G.mem_incidenceFinset v _).mpr ⟨huvG, Sym2.mem_mk_right u v⟩⟩)))
    rw [if_neg hu_not, if_neg hv_not] at hcol
    have hu_part : u ∈ V_part (c u) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, hu_not⟩, rfl⟩
    have hv_part : v ∈ V_part (c u) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv_not⟩, hcol.symm⟩
    exact huv_notE (mem_coe.mpr (mem_union_right E_inc (mem_biUnion.mpr
      ⟨c u, mem_univ _, mem_map.mpr
        ⟨s(⟨u, hu_part⟩, ⟨v, hv_part⟩), (G.induce (V_part (c u) : Set V)).mem_edgeFinset.mpr huvG, rfl⟩⟩)))
  exact ⟨E, hE_sub, hE_card, hcol_del⟩

private lemma stability_of_minDegree {W : Type*} [Fintype W] {H : SimpleGraph W}
    {r : ℕ} (hr : 2 ≤ r) (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → H.Free G →
      (∀ v : V, (1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (#E : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        (G.deleteEdges (E : Set (Sym2 V))).Colorable r := by
  classical
  let t : ℕ := max 2 (Fintype.card W)
  have ht2 : 2 ≤ t := le_max_left 2 _
  have htW : Fintype.card W ≤ t := le_max_right 2 _
  have hHK : H ⊑ completeEquipartiteGraph (r + 1) t :=
    isContained_completeEquipartiteGraph_of_colorable_le
      (chromaticNumber_le_iff_colorable.mp hχ.le) htW
  let δ : ℝ := min (1 / (4 * (r : ℝ) ^ 2)) (ε / (48 * (r : ℝ) * (t : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let T : ℕ := max (3 * t) (⌈48 * (t : ℝ) ^ 2 / ε⌉₊ + 1)
  have hT_ge_3t : 3 * t ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by omega
  have hT_real_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  -- Step 1: Erdős-Stone in min-degree form gives `K_r(T) ⊑ G`.
  have hES_gap : (0 : ℝ) < 1 / (2 * (r : ℝ) ^ 2) := by positivity
  obtain ⟨N_ES1, hES1⟩ := Filter.eventually_atTop.mp
    (eventually_completeEquipartiteGraph_isContained_of_minDegree hES_gap (r - 1) T)
  -- Step 2: Bipartite Erdős-Stone gives upper bound on edges inside `K_{t,t}`-free `G[V_i]`.
  obtain ⟨N_ES2, hES2⟩ := erdos_stone_bipartite t (show (0 : ℝ) < ε / (4 * (r : ℝ)) by positivity)
  let C0 : ℕ := t * (T.choose t) ^ r
  let C_tot : ℕ := C0 + r * T + 3 * t * r * (C0 + r * T)
  let N₀ : ℕ := max (max N_ES1 1)
    (max (⌈8 * (C_tot : ℝ) / ε⌉₊ + 1) (⌈Real.sqrt (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε)⌉₊ + 1))
  refine ⟨δ, hδ_pos, N₀, fun {V} _ G _ hm hfree hdeg => ?_⟩
  let m : ℕ := Fintype.card V
  have hm_pos : 0 < m := lt_of_lt_of_le (by omega) ((le_max_right N_ES1 1).trans ((le_max_left _ _).trans hm))
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hKfree : (completeEquipartiteGraph (r + 1) t).Free G := fun hcont => hfree (hHK.trans hcont)
  -- Embed `K_r(T)` into `G`.
  have hKrT : completeEquipartiteGraph r T ⊑ G := by
    let e : V ≃ Fin m := Fintype.equivFin V
    let G0 : SimpleGraph (Fin m) := G.map e.toEmbedding
    have hiso : G ≃g G0 := Iso.map e G
    have hmin_G : (1 - 1 / ((r - 1 : ℕ) : ℝ) + 1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) ≤ (G.minDegree : ℝ) := by
      have : Nonempty V := Fintype.card_pos_iff.mp hm_pos
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv]
      have hdv := hdeg v
      have hgap : (1 - 1 / ((r - 1 : ℕ) : ℝ) + 1 / (2 * (r : ℝ) ^ 2)) ≤ 1 - 1 / (r : ℝ) - δ := by
        have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
        have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hr1]
        have hδ1 : δ ≤ 1 / (4 * (r : ℝ) ^ 2) := min_le_left _ _
        have hdiff : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
          field_simp [(show (r : ℝ) ≠ 0 by linarith), (show (r : ℝ) - 1 ≠ 0 by linarith)]; ring
        have hge : 1 / (r : ℝ) ^ 2 ≤ 1 / ((r : ℝ) * ((r : ℝ) - 1)) :=
          one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        have h12 : 1 / (2 * (r : ℝ) ^ 2) + 1 / (4 * (r : ℝ) ^ 2) ≤ 1 / (r : ℝ) ^ 2 := by
          have hr2_ne : (r : ℝ) ^ 2 ≠ 0 := by positivity
          have : 1 / (2 * (r : ℝ) ^ 2) + 1 / (4 * (r : ℝ) ^ 2) = (3 / 4) * (1 / (r : ℝ) ^ 2) := by
            field_simp [hr2_ne]; ring
          have hpos : (0 : ℝ) ≤ 1 / (r : ℝ) ^ 2 := by positivity
          linarith
        linarith
      exact (mul_le_mul_of_nonneg_right hgap hm_rpos.le).trans hdv
    have hmin_G0 : (G0.minDegree : ℝ) ≥ (1 - 1 / ((r - 1 : ℕ) : ℝ) + 1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) := by
      rw [← iso_minDegree_eq hiso]; exact hmin_G
    have hm_ES1 : N_ES1 ≤ m := (le_max_left N_ES1 1).trans ((le_max_left _ _).trans hm)
    have hsub := hES1 m hm_ES1 hmin_G0
    rw [show (r - 1) + 1 = r by omega] at hsub
    exact hsub.trans ⟨hiso.symm.toCopy⟩
  obtain ⟨fU⟩ := hKrT
  let U : Fin r → Finset V := fun i => univ.image (fun j : Fin T => fU (i, j))
  have hU_card : ∀ i : Fin r, #(U i) = T := fun i => by
    dsimp only [U]
    have hinj : Injective (fun j : Fin T => fU (i, j)) :=
      fun j₁ j₂ h => (Prod.mk.inj (fU.injective h)).2
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hU_disj : Pairwise (Disjoint on U) := fun i₁ i₂ hij => by
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_image.mp hv1 with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hv2 with ⟨j₂, _, heq⟩
    exact hij (Prod.mk.inj (fU.injective heq)).1.symm
  have hU_comp : ∀ ⦃i₁ i₂ : Fin r⦄, i₁ ≠ i₂ → ∀ ⦃u : V⦄, u ∈ U i₁ → ∀ ⦃v : V⦄, v ∈ U i₂ → G.Adj u v := by
    intro i₁ i₂ hij u hu v hv
    rcases mem_image.mp hu with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hv with ⟨j₂, _, rfl⟩
    exact fU.toHom.map_adj (by simp [hij])
  let U_all : Finset V := univ.biUnion U
  have hU_all_card : #U_all = r * T := by
    rw [card_biUnion (fun i₁ _ i₂ _ hij => hU_disj hij)]
    simp [hU_card]
  -- Define `B₀`: vertices outside `U_all` with ≥ `t` neighbors in every `U i`.
  let B₀ : Finset V := (univ \ U_all).filter (fun v => ∀ i : Fin r, t ≤ #(G.neighborFinset v ∩ U i))
  have hB₀_card : #B₀ ≤ C0 := by
    -- Map each `v ∈ B₀` to a choice of `t`-subsets `(S_i ⊆ N(v) ∩ U_i)_{i : Fin r}`.
    let Ω := ∀ i : Fin r, {A : Finset V // A ∈ (U i).powersetCard t}
    have hΩ_card : Fintype.card Ω = (T.choose t) ^ r := by
      rw [Fintype.card_pi]
      calc ∏ i : Fin r, Fintype.card {A : Finset V // A ∈ (U i).powersetCard t}
          = ∏ i : Fin r, #((U i).powersetCard t) := Finset.prod_congr rfl fun i _ => Fintype.card_coe _
        _ = ∏ _i : Fin r, T.choose t := Finset.prod_congr rfl fun i _ => by rw [card_powersetCard, hU_card i]
        _ = (T.choose t) ^ r := by simp
    let pick : B₀ → Ω := fun v i =>
      let hv := (mem_filter.mp v.2).2 i
      let hEx := exists_subset_card_eq hv
      ⟨hEx.choose, mem_powersetCard.mpr ⟨hEx.choose_spec.1.trans inter_subset_right, hEx.choose_spec.2⟩⟩
    have hpick_sub : ∀ (v : B₀) (i : Fin r), (pick v i).1 ⊆ G.neighborFinset v.1 := fun v i =>
      (((exists_subset_card_eq ((mem_filter.mp v.2).2 i)).choose_spec.1).trans inter_subset_left)
    have hfiber : ∀ ω : Ω, #(B₀.attach.filter fun v => pick v = ω) < t := by
      intro ω
      by_contra hge
      push Not at hge
      obtain ⟨F, hF_sub, hF_card⟩ := exists_subset_card_eq hge
      let A_last : Finset V := F.map ⟨Subtype.val, Subtype.val_injective⟩
      let Parts : Fin (r + 1) → Finset V :=
        Fin.snoc (fun i : Fin r => (ω i).1) A_last
      have hParts_disj : Pairwise (Disjoint on Parts) := fun a b hab => by
        rw [Function.onFun, Finset.disjoint_left]
        revert hab
        refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;> intro hab
        · exact (hab rfl).elim
        · intro x hxA hxU
          simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hxA hxU
          rcases mem_map.mp hxA with ⟨v, hvF, rfl⟩
          have hvU : v.1 ∉ U_all := (mem_sdiff.mp (mem_filter.mp v.2).1).2
          have hsub_Ui : (ω j).1 ⊆ U j := (mem_powersetCard.mp (ω j).2).1
          exact hvU (mem_biUnion.mpr ⟨j, mem_univ j, hsub_Ui hxU⟩)
        · intro x hxU hxA
          simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hxU hxA
          rcases mem_map.mp hxA with ⟨v, hvF, rfl⟩
          have hvU : v.1 ∉ U_all := (mem_sdiff.mp (mem_filter.mp v.2).1).2
          have hsub_Ui : (ω i).1 ⊆ U i := (mem_powersetCard.mp (ω i).2).1
          exact hvU (mem_biUnion.mpr ⟨i, mem_univ i, hsub_Ui hxU⟩)
        · intro x hxi hxj
          simp only [Parts, Fin.snoc_castSucc] at hxi hxj
          have hij : i ≠ j := fun h => hab (congrArg Fin.castSucc h)
          exact Finset.disjoint_left.mp (hU_disj hij)
            ((mem_powersetCard.mp (ω i).2).1 hxi) ((mem_powersetCard.mp (ω j).2).1 hxj)
      have hParts_card : ∀ a : Fin (r + 1), t ≤ #(Parts a) :=
        Fin.lastCases (by simp [Parts, A_last, hF_card])
          (fun i => by simp [Parts, (mem_powersetCard.mp (ω i).2).2])
      have hParts_comp : ∀ ⦃a b : Fin (r + 1)⦄, a ≠ b → ∀ ⦃x : V⦄, x ∈ Parts a → ∀ ⦃y : V⦄, y ∈ Parts b → G.Adj x y := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;> intro hab
        · exact (hab rfl).elim
        · intro x hxA y hyU
          simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hxA hyU
          rcases mem_map.mp hxA with ⟨v, hvF, rfl⟩
          have hv_pick : pick v = ω := (mem_filter.mp (hF_sub hvF)).2
          have hy_nb : y ∈ G.neighborFinset v.1 := hpick_sub v j (hv_pick.symm ▸ hyU)
          exact (G.mem_neighborFinset v.1 y).mp hy_nb
        · intro x hxU y hyA
          simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hxU hyA
          rcases mem_map.mp hyA with ⟨v, hvF, rfl⟩
          have hv_pick : pick v = ω := (mem_filter.mp (hF_sub hvF)).2
          have hx_nb : x ∈ G.neighborFinset v.1 := hpick_sub v i (hv_pick.symm ▸ hxU)
          exact ((G.mem_neighborFinset v.1 x).mp hx_nb).symm
        · intro x hxi y hxj
          simp only [Parts, Fin.snoc_castSucc] at hxi hxj
          have hij : i ≠ j := fun h => hab (congrArg Fin.castSucc h)
          exact hU_comp hij ((mem_powersetCard.mp (ω i).2).1 hxi) ((mem_powersetCard.mp (ω j).2).1 hxj)
      exact hKfree (completeEquipartiteGraph_isContained_of_parts hParts_disj hParts_card hParts_comp)
    calc #B₀ = #B₀.attach := (card_attach).symm
      _ = ∑ ω : Ω, #(B₀.attach.filter fun v => pick v = ω) :=
          card_eq_sum_card_fiberwise (f := pick) (t := univ) (fun _ _ => mem_univ _)
      _ ≤ ∑ _ω : Ω, t := sum_le_sum fun ω _ => (hfiber ω).le
      _ = Fintype.card Ω * t := by rw [sum_const, card_univ, smul_eq_mul]
      _ = C0 := by rw [hΩ_card]; dsimp [C0]; ring
  -- For every `v ∉ B₀ ∪ U_all`, choose `c v : Fin r` with `#(N(v) ∩ U (c v)) < t`.
  have hc_ex : ∀ v : V, v ∉ B₀ ∪ U_all → ∃ i : Fin r, #(G.neighborFinset v ∩ U i) < t := by
    intro v hv
    have hvU : v ∉ U_all := fun h => hv (mem_union_right B₀ h)
    have hvB : v ∉ B₀ := fun h => hv (mem_union_left U_all h)
    by_contra hall; push Not at hall
    exact hvB (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvU⟩, hall⟩)
  let c : V → Fin r := fun v =>
    if h : v ∉ B₀ ∪ U_all then (hc_ex v h).choose else ⟨0, by omega⟩
  have hc_lt : ∀ v : V, v ∉ B₀ ∪ U_all → #(G.neighborFinset v ∩ U (c v)) < t := fun v hv => by
    simp only [c, hv]; exact (hc_ex v hv).choose_spec
  -- Degree sum identity: `∑ u ∈ U_all, d(u) = ∑ v, #(N(v) ∩ U_all)`.
  have hdeg_sum_eq : ∑ u ∈ U_all, G.degree u = ∑ v : V, #(G.neighborFinset v ∩ U_all) := by
    have h1 : ∀ u ∈ U_all, G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := fun u _ => by
      rw [← G.card_neighborFinset_eq_degree u, card_eq_sum_ones, ← sum_filter]
      congr 1; ext v; simp [G.mem_neighborFinset]
    have h2 : ∀ v : V, #(G.neighborFinset v ∩ U_all) = ∑ u ∈ U_all, if G.Adj u v then 1 else 0 := fun v => by
      rw [card_eq_sum_ones, ← sum_filter]
      congr 1; ext u; simp [mem_inter, mem_filter, G.mem_neighborFinset, G.adj_comm, and_comm]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun v _ => (h2 v).symm
  have hnb_U_all : ∀ v : V, #(G.neighborFinset v ∩ U_all) = ∑ j : Fin r, #(G.neighborFinset v ∩ U j) := by
    intro v
    have hsplit : G.neighborFinset v ∩ U_all = univ.biUnion (fun j : Fin r => G.neighborFinset v ∩ U j) := by
      ext u; simp [U_all, mem_inter, mem_biUnion]
    rw [hsplit, card_biUnion]
    intro i₁ _ i₂ _ hij
    exact (hU_disj hij).mono inter_subset_right inter_subset_right
  -- Bound the total missing cross-neighbors for `v ∉ B₀ ∪ U_all`.
  let G_rem : Finset V := univ \ (B₀ ∪ U_all)
  have hmiss_sum :
      (∑ v ∈ G_rem, ∑ j ∈ univ.erase (c v), (T - #(G.neighborFinset v ∩ U j)) : ℝ) ≤
        (r * δ * (T : ℝ) + (t : ℝ)) * (m : ℝ) + (r : ℝ) * (T : ℝ) * ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) := by
    have hlhs : ((r : ℝ) * (T : ℝ)) * ((1 - 1 / (r : ℝ) - δ) * (m : ℝ)) ≤
        (∑ u ∈ U_all, (G.degree u : ℝ)) := by
      calc ((r : ℝ) * (T : ℝ)) * ((1 - 1 / (r : ℝ) - δ) * (m : ℝ))
          = ∑ _u ∈ U_all, (1 - 1 / (r : ℝ) - δ) * (m : ℝ) := by
            rw [sum_const, hU_all_card, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ ∑ u ∈ U_all, (G.degree u : ℝ) := sum_le_sum fun u _ => hdeg u
    have hsum_cast : ∑ u ∈ U_all, (G.degree u : ℝ) = ∑ v : V, (#(G.neighborFinset v ∩ U_all) : ℝ) := by
      exact_mod_cast hdeg_sum_eq
    have hsplit_V : ∑ v : V, (#(G.neighborFinset v ∩ U_all) : ℝ) =
        ∑ v ∈ B₀ ∪ U_all, (#(G.neighborFinset v ∩ U_all) : ℝ) +
        ∑ v ∈ G_rem, (#(G.neighborFinset v ∩ U_all) : ℝ) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ _)]
    have hbad_ub : ∑ v ∈ B₀ ∪ U_all, (#(G.neighborFinset v ∩ U_all) : ℝ) ≤
        ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) * ((r : ℝ) * (T : ℝ)) := by
      have hcard_u : (#(B₀ ∪ U_all) : ℝ) ≤ (#B₀ : ℝ) + (r : ℝ) * (T : ℝ) := by
        have hnat : #(B₀ ∪ U_all) ≤ #B₀ + #U_all := card_union_le _ _
        rw [hU_all_card] at hnat; exact_mod_cast hnat
      calc ∑ v ∈ B₀ ∪ U_all, (#(G.neighborFinset v ∩ U_all) : ℝ)
          ≤ ∑ _v ∈ B₀ ∪ U_all, ((r : ℝ) * (T : ℝ)) := sum_le_sum fun v _ => by
            have hle : #(G.neighborFinset v ∩ U_all) ≤ #U_all := card_le_card inter_subset_right
            rw [hU_all_card] at hle; exact_mod_cast hle
        _ = (#(B₀ ∪ U_all) : ℝ) * ((r : ℝ) * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) * ((r : ℝ) * (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_u (by positivity)
    have hrem_ub : ∀ v ∈ G_rem,
        (#(G.neighborFinset v ∩ U_all) : ℝ) +
          (∑ j ∈ univ.erase (c v), ((T - #(G.neighborFinset v ∩ U j) : ℕ) : ℝ)) ≤
        (t : ℝ) + ((r : ℝ) - 1) * (T : ℝ) := by
      intro v hv
      have hv_not : v ∉ B₀ ∪ U_all := (mem_sdiff.mp hv).2
      have hlt : (#(G.neighborFinset v ∩ U (c v)) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (hc_lt v hv_not).le
      have hsum_j : (#(G.neighborFinset v ∩ U_all) : ℝ) =
          (#(G.neighborFinset v ∩ U (c v)) : ℝ) +
            ∑ j ∈ univ.erase (c v), (#(G.neighborFinset v ∩ U j) : ℝ) := by
        have hnat := hnb_U_all v
        rw [← add_sum_erase univ (fun j => #(G.neighborFinset v ∩ U j)) (mem_univ (c v))] at hnat
        exact_mod_cast hnat
      have hadd_T :
          ∑ j ∈ univ.erase (c v), (#(G.neighborFinset v ∩ U j) : ℝ) +
            ∑ j ∈ univ.erase (c v), ((T - #(G.neighborFinset v ∩ U j) : ℕ) : ℝ) =
          ((r : ℝ) - 1) * (T : ℝ) := by
        rw [← sum_add_distrib]
        have hterm : ∀ j ∈ univ.erase (c v),
            (#(G.neighborFinset v ∩ U j) : ℝ) + ((T - #(G.neighborFinset v ∩ U j) : ℕ) : ℝ) = (T : ℝ) := by
          intro j _
          have hle : #(G.neighborFinset v ∩ U j) ≤ T := by
            rw [← hU_card j]; exact card_le_card inter_subset_right
          rw [Nat.cast_sub hle]; ring
        rw [sum_congr rfl hterm, sum_const, card_erase_of_mem (mem_univ _), card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hrem_sum : ∑ v ∈ G_rem, (#(G.neighborFinset v ∩ U_all) : ℝ) +
        ∑ v ∈ G_rem, ∑ j ∈ univ.erase (c v), ((T - #(G.neighborFinset v ∩ U j) : ℕ) : ℝ) ≤
        ((t : ℝ) + ((r : ℝ) - 1) * (T : ℝ)) * (m : ℝ) := by
      rw [← sum_add_distrib]
      calc ∑ v ∈ G_rem, ((#(G.neighborFinset v ∩ U_all) : ℝ) +
              ∑ j ∈ univ.erase (c v), ((T - #(G.neighborFinset v ∩ U j) : ℕ) : ℝ))
          ≤ ∑ _v ∈ G_rem, ((t : ℝ) + ((r : ℝ) - 1) * (T : ℝ)) := sum_le_sum hrem_ub
        _ = (#G_rem : ℝ) * ((t : ℝ) + ((r : ℝ) - 1) * (T : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * ((t : ℝ) + ((r : ℝ) - 1) * (T : ℝ)) := by
            have hle : (#G_rem : ℝ) ≤ (m : ℝ) := by exact_mod_cast card_le_univ G_rem
            have hnn : 0 ≤ (t : ℝ) + ((r : ℝ) - 1) * (T : ℝ) := by
              have : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
              nlinarith
            exact mul_le_mul_of_nonneg_right hle hnn
        _ = ((t : ℝ) + ((r : ℝ) - 1) * (T : ℝ)) * (m : ℝ) := mul_comm _ _
    have hlhs_simp : ((r : ℝ) * (T : ℝ)) * ((1 - 1 / (r : ℝ) - δ) * (m : ℝ)) =
        (((r : ℝ) - 1) * (T : ℝ) - (r : ℝ) * δ * (T : ℝ)) * (m : ℝ) := by
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      field_simp [hr_ne]
    have hcast_eq : (∑ v ∈ G_rem, ∑ j ∈ univ.erase (c v), (T - #(G.neighborFinset v ∩ U j)) : ℝ) =
        ∑ v ∈ G_rem, ∑ j ∈ univ.erase (c v), ((T - #(G.neighborFinset v ∩ U j) : ℕ) : ℝ) := by
      refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
      have hle : #(G.neighborFinset v ∩ U j) ≤ T := by
        rw [← hU_card j]; exact card_le_card inter_subset_right
      rw [Nat.cast_sub hle]
    rw [hcast_eq]
    linarith
  -- Define `B_bad`: vertices in `G_rem` missing ≥ `T / (3t)` neighbors in some `U j` (`j ≠ c v`).
  let B_bad : Finset V := G_rem.filter (fun v =>
    ∃ j ∈ univ.erase (c v), (T : ℝ) / (3 * (t : ℝ)) ≤ (T - #(G.neighborFinset v ∩ U j) : ℝ))
  have hB_bad_card : (#B_bad : ℝ) ≤
      (3 * (t : ℝ) * ((r : ℝ) * δ + (t : ℝ) / (T : ℝ))) * (m : ℝ) +
        3 * (t : ℝ) * (r : ℝ) * ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) := by
    have hmarkov : (#B_bad : ℝ) * ((T : ℝ) / (3 * (t : ℝ))) ≤
        ∑ v ∈ G_rem, ∑ j ∈ univ.erase (c v), (T - #(G.neighborFinset v ∩ U j) : ℝ) := by
      calc (#B_bad : ℝ) * ((T : ℝ) / (3 * (t : ℝ)))
          = ∑ _v ∈ B_bad, (T : ℝ) / (3 * (t : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B_bad, ∑ j ∈ univ.erase (c v), (T - #(G.neighborFinset v ∩ U j) : ℝ) := by
            refine sum_le_sum fun v hv => ?_
            obtain ⟨j, hj, hge⟩ := (mem_filter.mp hv).2
            refine hge.trans (single_le_sum (f := fun j' => (T - #(G.neighborFinset v ∩ U j') : ℝ))
              (fun j' _ => ?_) hj)
            have hle : #(G.neighborFinset v ∩ U j') ≤ T := by
              rw [← hU_card j']; exact card_le_card inter_subset_right
            have : (#(G.neighborFinset v ∩ U j') : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle
            linarith
        _ ≤ ∑ v ∈ G_rem, ∑ j ∈ univ.erase (c v), (T - #(G.neighborFinset v ∩ U j) : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ =>
              sum_nonneg fun j _ => ?_
            have hle : #(G.neighborFinset v ∩ U j) ≤ T := by
              rw [← hU_card j]; exact card_le_card inter_subset_right
            have : (#(G.neighborFinset v ∩ U j) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle
            linarith
    have hdiv_pos : (0 : ℝ) < (T : ℝ) / (3 * (t : ℝ)) := by positivity
    refine le_of_mul_le_mul_right ?_ hdiv_pos
    have hrhs_eq :
        ((3 * (t : ℝ) * ((r : ℝ) * δ + (t : ℝ) / (T : ℝ))) * (m : ℝ) +
          3 * (t : ℝ) * (r : ℝ) * ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ))) * ((T : ℝ) / (3 * (t : ℝ))) =
        ((r : ℝ) * δ * (T : ℝ) + (t : ℝ)) * (m : ℝ) +
          (r : ℝ) * (T : ℝ) * ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) := by
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      field_simp [hT_real_pos.ne', ht_ne]
    linarith
  -- Total exceptional vertex set `B_tot = B₀ ∪ U_all ∪ B_bad`.
  let B_tot : Finset V := (B₀ ∪ U_all) ∪ B_bad
  have hB_tot_card : (#B_tot : ℝ) ≤ (ε / 4) * (m : ℝ) := by
    have hB_u : (#B_tot : ℝ) ≤ (#B₀ : ℝ) + (r : ℝ) * (T : ℝ) + (#B_bad : ℝ) := by
      have h1 : #B_tot ≤ #B₀ + #U_all + #B_bad :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      rw [hU_all_card] at h1; exact_mod_cast h1
    have hδ_bound : (r : ℝ) * δ ≤ ε / (48 * (t : ℝ)) := by
      have hδ2 : δ ≤ ε / (48 * (r : ℝ) * (t : ℝ)) := min_le_right _ _
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hδ2 (show (0 : ℝ) ≤ r by positivity)
      have hcancel : (r : ℝ) * (ε / (48 * (r : ℝ) * (t : ℝ))) = ε / (48 * (t : ℝ)) := by
        field_simp [hr_ne]
      linarith
    have hT_bound : (t : ℝ) / (T : ℝ) ≤ ε / (48 * (t : ℝ)) := by
      have hT_ge : 48 * (t : ℝ) ^ 2 / ε ≤ (T : ℝ) := by
        have h1 : 48 * (t : ℝ) ^ 2 / ε ≤ (⌈48 * (t : ℝ) ^ 2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hT_nat : ⌈48 * (t : ℝ) ^ 2 / ε⌉₊ ≤ T := (Nat.le_succ _).trans (le_max_right (3 * t) _)
        have h2 : (⌈48 * (t : ℝ) ^ 2 / ε⌉₊ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_nat
        exact h1.trans h2
      rw [div_le_div_iff₀ hT_real_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hT_ge hε.le
      have hcancel : ε * (48 * (t : ℝ) ^ 2 / ε) = 48 * (t : ℝ) ^ 2 := by field_simp [hε.ne']
      linarith
    have hlin_coeff : 3 * (t : ℝ) * ((r : ℝ) * δ + (t : ℝ) / (T : ℝ)) ≤ ε / 8 := by
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      have h1 : 3 * (t : ℝ) * ((r : ℝ) * δ + (t : ℝ) / (T : ℝ)) ≤
          3 * (t : ℝ) * (ε / (48 * (t : ℝ)) + ε / (48 * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hδ_bound hT_bound) (by positivity)
      have h2 : 3 * (t : ℝ) * (ε / (48 * (t : ℝ)) + ε / (48 * (t : ℝ))) = ε / 8 := by
        field_simp [ht_ne]; ring
      linarith
    have hconst_bound :
        (#B₀ : ℝ) + (r : ℝ) * (T : ℝ) + 3 * (t : ℝ) * (r : ℝ) * ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) ≤
          (ε / 8) * (m : ℝ) := by
      have hle_Ctot : (#B₀ : ℝ) + (r : ℝ) * (T : ℝ) +
          3 * (t : ℝ) * (r : ℝ) * ((#B₀ : ℝ) + (r : ℝ) * (T : ℝ)) ≤ (C_tot : ℝ) := by
        have hB₀_r : (#B₀ : ℝ) ≤ (C0 : ℝ) := by exact_mod_cast hB₀_card
        have h3tr : (0 : ℝ) ≤ 3 * (t : ℝ) * (r : ℝ) := by positivity
        dsimp [C_tot]; push_cast; nlinarith
      have hm_C : 8 * (C_tot : ℝ) / ε ≤ (m : ℝ) := by
        have h1 : 8 * (C_tot : ℝ) / ε ≤ (⌈8 * (C_tot : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈8 * (C_tot : ℝ) / ε⌉₊ : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast ((Nat.le_succ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hm)
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hm_C (show (0 : ℝ) ≤ ε / 8 by positivity)
      have hcancel : (ε / 8) * (8 * (C_tot : ℝ) / ε) = (C_tot : ℝ) := by field_simp [hε.ne']
      linarith
    nlinarith
  -- Good classes `V_i`: every `G.induce (V_i)` is `K_{t,t}`-free!
  let V_part : Fin r → Finset V := fun i => (univ \ B_tot).filter (fun v => c v = i)
  have hVi_free : ∀ i : Fin r, (completeEquipartiteGraph 2 t).Free (G.induce (V_part i : Set V)) := by
    intro i ⟨fB⟩
    let A0 : Finset V := univ.image (fun j : Fin t => (fB (0, j)).1)
    let A1 : Finset V := univ.image (fun j : Fin t => (fB (1, j)).1)
    have hA0_sub : A0 ⊆ V_part i := fun x hx => by
      rcases mem_image.mp hx with ⟨j, _, rfl⟩; exact (fB (0, j)).2
    have hA1_sub : A1 ⊆ V_part i := fun x hx => by
      rcases mem_image.mp hx with ⟨j, _, rfl⟩; exact (fB (1, j)).2
    have hA0_card : #A0 = t := by
      dsimp only [A0]
      have hinj : Injective (fun j : Fin t => (fB (0, j)).1) :=
        fun j₁ j₂ h => (Prod.mk.inj (fB.injective (Subtype.ext h))).2
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hA1_card : #A1 = t := by
      dsimp only [A1]
      have hinj : Injective (fun j : Fin t => (fB (1, j)).1) :=
        fun j₁ j₂ h => (Prod.mk.inj (fB.injective (Subtype.ext h))).2
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hA01_disj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases mem_image.mp hx0 with ⟨j0, _, rfl⟩
      rcases mem_image.mp hx1 with ⟨j1, _, heq⟩
      have h01 := (Prod.mk.inj (fB.injective (Subtype.ext heq))).1
      exact (by decide : (0 : Fin 2) ≠ 1) h01.symm
    have hA01_adj : ∀ u ∈ A0, ∀ v ∈ A1, G.Adj u v := by
      intro u hu v hv
      rcases mem_image.mp hu with ⟨j0, _, rfl⟩
      rcases mem_image.mp hv with ⟨j1, _, rfl⟩
      exact fB.toHom.map_adj (by simp)
    -- For every `j ≠ i`, the `2t` vertices of `A0 ∪ A1` have at least `t` common neighbors in `U j`.
    have hcommon : ∀ j : Fin r, j ≠ i →
        ∃ S : Finset V, S ⊆ U j ∧ #S = t ∧ ∀ u ∈ A0 ∪ A1, ∀ w ∈ S, G.Adj u w := by
      intro j hji
      let missed : Finset V := (A0 ∪ A1).biUnion (fun u => U j \ G.neighborFinset u)
      have hmiss_card : (#missed : ℝ) < (2 / 3 : ℝ) * (T : ℝ) := by
        have h1 : (#missed : ℝ) ≤ ∑ u ∈ A0 ∪ A1, (#(U j \ G.neighborFinset u) : ℝ) := by
          exact_mod_cast (card_biUnion_le : #missed ≤ ∑ u ∈ A0 ∪ A1, #(U j \ G.neighborFinset u))
        have hterm : ∀ u ∈ A0 ∪ A1, (#(U j \ G.neighborFinset u) : ℝ) < (T : ℝ) / (3 * (t : ℝ)) := by
          intro u hu
          have huV : u ∈ V_part i := (mem_union.mp hu).elim (fun h => hA0_sub h) (fun h => hA1_sub h)
          have hu_not_Btot : u ∉ B_tot := (mem_sdiff.mp (mem_filter.mp huV).1).2
          have hu_ci : c u = i := (mem_filter.mp huV).2
          have hu_rem : u ∈ G_rem := mem_sdiff.mpr ⟨mem_univ u, fun h => hu_not_Btot (mem_union_left B_bad h)⟩
          have hu_not_Bbad : u ∉ B_bad := fun h => hu_not_Btot (mem_union_right _ h)
          have hlt : (T - #(G.neighborFinset u ∩ U j) : ℝ) < (T : ℝ) / (3 * (t : ℝ)) := by
            by_contra hge; push Not at hge
            exact hu_not_Bbad (mem_filter.mpr ⟨hu_rem, j, mem_erase.mpr ⟨hu_ci ▸ hji, mem_univ j⟩, hge⟩)
          have hcard_sdiff : #(U j \ G.neighborFinset u) = T - #(G.neighborFinset u ∩ U j) := by
            have hadd := card_sdiff_add_card_inter (U j) (G.neighborFinset u)
            rw [inter_comm, hU_card j] at hadd; omega
          have hle_T : #(G.neighborFinset u ∩ U j) ≤ T := by
            rw [← hU_card j]; exact card_le_card inter_subset_right
          rw [hcard_sdiff, Nat.cast_sub hle_T]; exact hlt
        have hA01_card : #(A0 ∪ A1) = 2 * t := by
          rw [card_union_of_disjoint hA01_disj, hA0_card, hA1_card]; ring
        have hne_A01 : (A0 ∪ A1).Nonempty := card_pos.mp (by omega)
        have h2 : ∑ u ∈ A0 ∪ A1, (#(U j \ G.neighborFinset u) : ℝ) <
            ∑ _u ∈ A0 ∪ A1, (T : ℝ) / (3 * (t : ℝ)) := sum_lt_sum_of_nonempty hne_A01 hterm
        rw [sum_const, hA01_card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h2
        have ht_ne : (t : ℝ) ≠ 0 := by positivity
        have heq : (2 : ℝ) * (t : ℝ) * ((T : ℝ) / (3 * (t : ℝ))) = (2 / 3 : ℝ) * (T : ℝ) := by
          field_simp [ht_ne]
        linarith
      have hgood_ge : t ≤ #(U j \ missed) := by
        have h1 : T - #missed ≤ #(U j \ missed) := by
          rw [← hU_card j]; exact le_card_sdiff missed (U j)
        have h3m : 3 * #missed < 2 * T := by
          have : (3 : ℝ) * (#missed : ℝ) < 2 * (T : ℝ) := by linarith
          exact_mod_cast this
        omega
      obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hgood_ge
      refine ⟨S, hS_sub.trans sdiff_subset, hS_card, fun u hu w hw => ?_⟩
      have hw_not_miss : w ∉ missed := (mem_sdiff.mp (hS_sub hw)).2
      have hw_Uj : w ∈ U j := (mem_sdiff.mp (hS_sub hw)).1
      by_contra hnot
      exact hw_not_miss (mem_biUnion.mpr ⟨u, hu, mem_sdiff.mpr ⟨hw_Uj, by rwa [G.mem_neighborFinset]⟩⟩)
    -- Assemble `r + 1` parts: `A0`, `A1`, and `S_j` for `j ≠ i`.
    let Parts : Fin (r + 1) → Finset V :=
      Fin.snoc (fun j : Fin r => if hji : j = i then A0 else (hcommon j hji).choose) A1
    have hParts_disj : Pairwise (Disjoint on Parts) := fun a b hab => by
      rw [Function.onFun, Finset.disjoint_left]
      have hA_not_U : ∀ x ∈ V_part i, x ∉ U_all := fun x hx =>
        fun hxU => (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_union_left B_bad (mem_union_right B₀ hxU))
      revert hab
      refine Fin.lastCases ?_ (fun j₁ => ?_) a <;> refine Fin.lastCases ?_ (fun j₂ => ?_) b <;> intro hab
      · exact (hab rfl).elim
      · intro x hx1 hx2
        simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hx1 hx2
        split_ifs at hx2 with h2
        · exact Finset.disjoint_left.mp hA01_disj hx2 hx1
        · exact hA_not_U x (hA1_sub hx1) (mem_biUnion.mpr ⟨j₂, mem_univ j₂, (hcommon j₂ h2).choose_spec.1 hx2⟩)
      · intro x hx1 hx2
        simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hx1 hx2
        split_ifs at hx1 with h1
        · exact Finset.disjoint_left.mp hA01_disj hx1 hx2
        · exact hA_not_U x (hA1_sub hx2) (mem_biUnion.mpr ⟨j₁, mem_univ j₁, (hcommon j₁ h1).choose_spec.1 hx1⟩)
      · intro x hx1 hx2
        simp only [Parts, Fin.snoc_castSucc] at hx1 hx2
        have hjne : j₁ ≠ j₂ := fun h => hab (congrArg Fin.castSucc h)
        split_ifs at hx1 hx2 with h1 h2 h2
        · exact hjne (h1.trans h2.symm)
        · exact hA_not_U x (hA0_sub hx1) (mem_biUnion.mpr ⟨j₂, mem_univ j₂, (hcommon j₂ h2).choose_spec.1 hx2⟩)
        · exact hA_not_U x (hA0_sub hx2) (mem_biUnion.mpr ⟨j₁, mem_univ j₁, (hcommon j₁ h1).choose_spec.1 hx1⟩)
        · exact Finset.disjoint_left.mp (hU_disj hjne)
            ((hcommon j₁ h1).choose_spec.1 hx1) ((hcommon j₂ h2).choose_spec.1 hx2)
    have hParts_card : ∀ a : Fin (r + 1), t ≤ #(Parts a) :=
      Fin.lastCases (by simp [Parts, hA1_card]) fun j => by
        simp only [Parts, Fin.snoc_castSucc]
        split_ifs with hji
        · exact hA0_card.ge
        · exact (hcommon j hji).choose_spec.2.1.ge
    have hParts_comp : ∀ ⦃a b : Fin (r + 1)⦄, a ≠ b → ∀ ⦃x : V⦄, x ∈ Parts a → ∀ ⦃y : V⦄, y ∈ Parts b → G.Adj x y := by
      intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun j₁ => ?_) a <;> refine Fin.lastCases ?_ (fun j₂ => ?_) b <;> intro hab
      · exact (hab rfl).elim
      · intro x hx1 y hy2
        simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hx1 hy2
        split_ifs at hy2 with h2
        · exact (hA01_adj y hy2 x hx1).symm
        · exact (hcommon j₂ h2).choose_spec.2.2 x (mem_union_right A0 hx1) y hy2
      · intro x hx1 y hy2
        simp only [Parts, Fin.snoc_last, Fin.snoc_castSucc] at hx1 hy2
        split_ifs at hx1 with h1
        · exact hA01_adj x hx1 y hy2
        · exact ((hcommon j₁ h1).choose_spec.2.2 y (mem_union_right A0 hy2) x hx1).symm
      · intro x hx1 y hy2
        simp only [Parts, Fin.snoc_castSucc] at hx1 hy2
        have hjne : j₁ ≠ j₂ := fun h => hab (congrArg Fin.castSucc h)
        split_ifs at hx1 hy2 with h1 h2 h2
        · exact (hjne (h1.trans h2.symm)).elim
        · exact (hcommon j₂ h2).choose_spec.2.2 x (mem_union_left A1 hx1) y hy2
        · exact ((hcommon j₁ h1).choose_spec.2.2 y (mem_union_left A1 hy2) x hx1).symm
        · exact hU_comp hjne ((hcommon j₁ h1).choose_spec.1 hx1) ((hcommon j₂ h2).choose_spec.1 hy2)
    exact hKfree (completeEquipartiteGraph_isContained_of_parts hParts_disj hParts_card hParts_comp)
  -- Bound edges inside each `V_part i` by `(ε / (4 * r)) * m^2`.
  have hVi_edges : ∀ i : Fin r,
      (#(G.induce (V_part i : Set V)).edgeFinset : ℝ) ≤ (ε / (4 * (r : ℝ))) * (m : ℝ) ^ 2 := by
    intro i
    by_cases hbig : N_ES2 ≤ #(V_part i)
    · have hlt : (#(G.induce (V_part i : Set V)).edgeFinset : ℝ) <
          (ε / (4 * (r : ℝ))) * (#(V_part i) : ℝ) ^ 2 := by
        by_contra hge; push Not at hge
        have hcard_coe : Fintype.card (V_part i : Set V) = #(V_part i) := Fintype.card_coe _
        exact hVi_free i (hES2 (G.induce (V_part i : Set V)) (by rwa [hcard_coe]) (by rwa [hcard_coe]))
      have hle_m : (#(V_part i) : ℝ) ≤ (m : ℝ) := by exact_mod_cast card_le_univ (V_part i)
      have hsq : (#(V_part i) : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle_m 2
      have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ε / (4 * (r : ℝ)) by positivity)
      linarith
    · have hlt_N2 : #(V_part i) ≤ N_ES2 := by omega
      have hedge_le : (#(G.induce (V_part i : Set V)).edgeFinset : ℝ) ≤ (N_ES2 : ℝ) ^ 2 := by
        have h1 := twice_card_edgeFinset_le_mul_pred (G.induce (V_part i : Set V))
        have hcard_coe : Fintype.card (V_part i : Set V) = #(V_part i) := Fintype.card_coe _
        rw [hcard_coe] at h1
        have h2 : #(G.induce (V_part i : Set V)).edgeFinset ≤ N_ES2 * N_ES2 := by
          have : #(V_part i) * (#(V_part i) - 1) ≤ N_ES2 * N_ES2 :=
            Nat.mul_le_mul hlt_N2 ((Nat.sub_le _ _).trans hlt_N2)
          omega
        rw [sq]; exact_mod_cast h2
      have hm_sq : 4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε ≤ (m : ℝ) ^ 2 := by
        have h1 : Real.sqrt (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε) ≤ (m : ℝ) := by
          have ha : Real.sqrt (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε) ≤
              (⌈Real.sqrt (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
          have hb : (⌈Real.sqrt (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε)⌉₊ : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast ((Nat.le_succ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hm)
          exact ha.trans hb
        calc 4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε
            = (Real.sqrt (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have hmul := mul_le_mul_of_nonneg_left hm_sq (show (0 : ℝ) ≤ ε / (4 * (r : ℝ)) by positivity)
      have hcancel : (ε / (4 * (r : ℝ))) * (4 * (r : ℝ) * (N_ES2 : ℝ) ^ 2 / ε) = (N_ES2 : ℝ) ^ 2 := by
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        field_simp [hε.ne', hr_ne]
      linarith
  exact deleteEdges_colorable_of_partition G (by omega) B_tot c hε.le hB_tot_card hVi_edges

/-! ### 4. Turán step-difference identity & Simonovits's theorem -/

private lemma card_filter_mod_eq {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #((range n).filter (fun i => i % r = n % r)) = n / r := by
  have hmod_lt : n % r < r := Nat.mod_lt n hr
  rw [← card_range (n / r)]
  symm
  refine Finset.card_bij (fun k _ => k * r + n % r) ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    have hk1 : k * r + r ≤ n / r * r := by
      simpa [add_one_mul] using Nat.mul_le_mul_right r (Nat.succ_le_of_lt hk)
    have hdiv : n / r * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_right_cancel h)
  · intro i hi
    obtain ⟨hi_lt, hi_mod⟩ := mem_filter.mp hi
    rw [mem_range] at hi_lt
    refine ⟨i / r, mem_range.mpr ?_, ?_⟩
    · by_contra hge
      have hmul_le : n / r * r ≤ i / r * r := Nat.mul_le_mul_right r (Nat.le_of_not_lt hge)
      have hn_eq : n / r * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
      have hi_eq : i / r * r + i % r = i := by rw [mul_comm]; exact Nat.div_add_mod i r
      omega
    · rw [← hi_mod, mul_comm]; exact Nat.div_add_mod i r

private lemma degree_turanGraph_last {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (turanGraph (n + 1) r).degree (Fin.last n) = n - n / r := by
  rw [← card_neighborFinset_eq_degree]
  have hbij : #((turanGraph (n + 1) r).neighborFinset (Fin.last n)) =
      #((range n).filter (fun i => i % r ≠ n % r)) := by
    refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro v hv
      rw [mem_neighborFinset] at hv
      have hv_ne : v ≠ Fin.last n := (turanGraph (n + 1) r).ne_of_adj hv.symm
      have hv_lt : v.1 < n := lt_of_le_of_ne (Nat.le_of_lt_succ v.2) (Fin.val_ne_of_ne hv_ne)
      rw [turanGraph_adj] at hv
      exact mem_filter.mpr ⟨mem_range.mpr hv_lt, hv.symm⟩
    · intro i hi
      obtain ⟨hi_lt, hi_mod⟩ := mem_filter.mp hi
      refine ⟨⟨i, Nat.lt_succ_of_lt (mem_range.mp hi_lt)⟩, ?_, rfl⟩
      rw [mem_neighborFinset, turanGraph_adj]; exact hi_mod.symm
  rw [hbij]
  have hpart := card_filter_add_card_filter_not (s := range n) (p := fun i => i % r = n % r)
  rw [card_range, card_filter_mod_eq hr n] at hpart
  change #((range n).filter (fun i => ¬ i % r = n % r)) = n - n / r
  omega

private def turanGraphInduceComplLastIso (n r : ℕ) :
    turanGraph n r ≃g (turanGraph (n + 1) r).induce ({Fin.last n}ᶜ : Set (Fin (n + 1))) where
  toFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  invFun v := v.1.castPred v.2
  left_inv _ := Fin.castPred_castSucc
  right_inv v := Subtype.ext (Fin.castSucc_castPred v.1 v.2)
  map_rel_iff' := by
    intro i j
    change (turanGraph (n + 1) r).Adj i.castSucc j.castSucc ↔ (turanGraph n r).Adj i j
    simp [turanGraph_adj]

private lemma card_edgeFinset_turanGraph_succ_eq_add {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    #(turanGraph (n + 1) r).edgeFinset = #(turanGraph n r).edgeFinset + (n - n / r) := by
  have hiso := (turanGraphInduceComplLastIso n r).card_edgeFinset_eq
  rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet] at hiso
  have hdeg_le : (turanGraph (n + 1) r).degree (Fin.last n) ≤
      #(turanGraph (n + 1) r).edgeFinset := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card ((turanGraph (n + 1) r).incidenceFinset_subset (Fin.last n))
  rw [degree_turanGraph_last hr n] at hiso hdeg_le
  omega

private def monoSubgraph {V : Type*} (G : SimpleGraph V) {r : ℕ} (c : V → Fin r) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private instance instDecidableRelMonoSubgraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) : DecidableRel (monoSubgraph G c).Adj :=
  fun _ _ => instDecidableAnd

private def cutSubgraph {V : Type*} (G : SimpleGraph V) {r : ℕ} (c : V → Fin r) :
    SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private instance instDecidableRelCutSubgraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) : DecidableRel (cutSubgraph G c).Adj :=
  fun _ _ => instDecidableAnd

private def colorPart {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) (j : Fin r) : Finset V :=
  univ.filter (fun v => c v = j)

private def degIn {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (c : V → Fin r) (j : Fin r) (v : V) : ℕ :=
  #((G.neighborFinset v).filter (fun u => c u = j))

private lemma sum_card_colorPart {V : Type*} [Fintype V] {r : ℕ} (c : V → Fin r) :
    ∑ j : Fin r, #(colorPart c j) = Fintype.card V := by
  simpa [colorPart] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
    (fun x _ => mem_univ (c x))).symm

private lemma sum_degIn_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) (v : V) :
    ∑ j : Fin r, degIn G c j v = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree v]
  simpa [degIn] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := G.neighborFinset v)
    (t := univ) (fun x _ => mem_univ (c x))).symm

private lemma monoSubgraph_degree_eq_degIn {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) (v : V) :
    (monoSubgraph G c).degree v = degIn G c (c v) v := by
  rw [← card_neighborFinset_eq_degree]; congr 1; ext u
  rw [mem_neighborFinset, mem_filter, mem_neighborFinset]
  exact and_congr_right fun _ => eq_comm

private lemma sum_degIn_self_eq_twice_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    ∑ v : V, degIn G c (c v) v = 2 * #(monoSubgraph G c).edgeFinset := by
  simpa [monoSubgraph_degree_eq_degIn] using (monoSubgraph G c).sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_eq_mono_add_cut {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) :
    #G.edgeFinset = #(monoSubgraph G c).edgeFinset + #(cutSubgraph G c).edgeFinset := by
  classical
  have hdisj : Disjoint (monoSubgraph G c).edgeFinset (cutSubgraph G c).edgeFinset := by
    rw [Finset.disjoint_left]; intro e he₁ he₂; induction e using Sym2.ind with | _ x y =>
    exact ((cutSubgraph G c).mem_edgeFinset.mp he₂).2 ((monoSubgraph G c).mem_edgeFinset.mp he₁).2
  have hunion : (monoSubgraph G c).edgeFinset ∪ (cutSubgraph G c).edgeFinset = G.edgeFinset := by
    ext e; induction e using Sym2.ind with | _ x y =>
    rw [mem_union, mem_edgeFinset, mem_edgeFinset, mem_edgeFinset]
    change (G.Adj x y ∧ c x = c y) ∨ (G.Adj x y ∧ c x ≠ c y) ↔ G.Adj x y
    by_cases h : c x = c y <;> simp [h]
  rw [← hunion, card_union_of_disjoint hdisj]

private lemma degIn_self_le_of_min_monoSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} {c : V → Fin r}
    (hmin : ∀ c' : V → Fin r, #(monoSubgraph G c).edgeFinset ≤ #(monoSubgraph G c').edgeFinset)
    (v : V) (j : Fin r) :
    degIn G c (c v) v ≤ degIn G c j v := by
  classical
  let c' : V → Fin r := Function.update c v j
  have hdel_card :
      #((monoSubgraph G c).deleteIncidenceSet v).edgeFinset =
        #((monoSubgraph G c').deleteIncidenceSet v).edgeFinset := by
    rw [edgeFinset_deleteIncidenceSet_eq_filter, edgeFinset_deleteIncidenceSet_eq_filter]
    congr 1; ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, not_or]
    refine and_congr_left fun ⟨hvx, hvy⟩ => ?_
    have hx' : c' x = c x := Function.update_of_ne (Ne.symm hvx) j c
    have hy' : c' y = c y := Function.update_of_ne (Ne.symm hvy) j c
    change (G.Adj x y ∧ c x = c y) ↔ G.Adj x y ∧ c' x = c' y
    rw [hx', hy']
  have hcard_eq (c₀ : V → Fin r) :
      #(monoSubgraph G c₀).edgeFinset =
        #((monoSubgraph G c₀).deleteIncidenceSet v).edgeFinset + degIn G c₀ (c₀ v) v := by
    have hsub := (monoSubgraph G c₀).card_edgeFinset_deleteIncidenceSet v
    have hle : (monoSubgraph G c₀).degree v ≤ #(monoSubgraph G c₀).edgeFinset := by
      rw [← card_incidenceFinset_eq_degree]
      exact card_le_card ((monoSubgraph G c₀).incidenceFinset_subset v)
    rw [monoSubgraph_degree_eq_degIn] at hsub hle; omega
  have hdeg_c' : degIn G c' (c' v) v = degIn G c j v := by
    have hcv : c' v = j := Function.update_self v j c
    rw [hcv]; dsimp [degIn]; congr 1
    refine filter_congr fun u hu => ?_
    rw [mem_neighborFinset] at hu; simp [c', (G.ne_of_adj hu).symm]
  have hcmp := hmin c'
  rw [hcard_eq c, hcard_eq c', hdel_card, hdeg_c'] at hcmp
  omega

private lemma abs_card_colorPart_sub_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (c : V → Fin r) {μ η₀ ε : ℝ}
    (hμ : 0 ≤ μ) (hsum_param : η₀ + 2 * ε ≤ μ ^ 2)
    (hedges : (1 - 1 / (r : ℝ) - η₀) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ))
    (hmono : (#(monoSubgraph G c).edgeFinset : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2)
    (j : Fin r) :
    |(#(colorPart c j) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤ μ * (Fintype.card V : ℝ) := by
  classical
  let m : ℕ := Fintype.card V
  have hcut_deg (v : V) : (cutSubgraph G c).degree v ≤ m - #(colorPart c (c v)) := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : (cutSubgraph G c).neighborFinset v ⊆ univ \ colorPart c (c v) := by
      intro u hu; rw [mem_neighborFinset] at hu
      exact mem_sdiff.mpr ⟨mem_univ u, fun hmem => hu.2 (mem_filter.mp hmem).2.symm⟩
    exact (card_le_card hsub).trans_eq (by rw [card_sdiff_of_subset (subset_univ _), card_univ])
  have hcut_sum_nat : 2 * #(cutSubgraph G c).edgeFinset ≤
      ∑ i : Fin r, #(colorPart c i) * (m - #(colorPart c i)) := by
    rw [← (cutSubgraph G c).sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, (cutSubgraph G c).degree v
        ≤ ∑ v : V, (m - #(colorPart c (c v))) := sum_le_sum fun v _ => hcut_deg v
      _ = ∑ i : Fin r, ∑ v ∈ colorPart c i, (m - #(colorPart c (c v))) := by
        simpa [colorPart] using (Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := c)
          (fun x _ => mem_univ (c x)) (fun v => m - #(colorPart c (c v)))).symm
      _ = ∑ i : Fin r, #(colorPart c i) * (m - #(colorPart c i)) :=
        sum_congr rfl fun i _ => by
          rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]
  have hpart_sum : ∑ i : Fin r, (#(colorPart c i) : ℝ) = (m : ℝ) := by
    exact_mod_cast sum_card_colorPart c
  have hcut_real : 2 * ((#G.edgeFinset : ℝ) - (#(monoSubgraph G c).edgeFinset : ℝ)) ≤
      (m : ℝ) ^ 2 - ∑ i : Fin r, (#(colorPart c i) : ℝ) ^ 2 := by
    have hcast : (#G.edgeFinset : ℝ) =
        (#(monoSubgraph G c).edgeFinset : ℝ) + (#(cutSubgraph G c).edgeFinset : ℝ) := by
      exact_mod_cast card_edgeFinset_eq_mono_add_cut G c
    have h1 : ((2 * #(cutSubgraph G c).edgeFinset : ℕ) : ℝ) ≤
        ((∑ i : Fin r, #(colorPart c i) * (m - #(colorPart c i)) : ℕ) : ℝ) := by
      exact_mod_cast hcut_sum_nat
    push_cast at h1
    have h2 : (2 * (#(cutSubgraph G c).edgeFinset : ℝ)) ≤
        ∑ i : Fin r, (#(colorPart c i) : ℝ) * ((m : ℝ) - (#(colorPart c i) : ℝ)) :=
      h1.trans_eq (sum_congr rfl fun i _ => by rw [Nat.cast_sub (card_le_univ _)])
    have hexpand : ∑ i : Fin r, (#(colorPart c i) : ℝ) * ((m : ℝ) - (#(colorPart c i) : ℝ)) =
        (m : ℝ) ^ 2 - ∑ i : Fin r, (#(colorPart c i) : ℝ) ^ 2 := by
      have hmul_sub : ∀ i : Fin r, (#(colorPart c i) : ℝ) * ((m : ℝ) - (#(colorPart c i) : ℝ)) =
          (m : ℝ) * (#(colorPart c i) : ℝ) - (#(colorPart c i) : ℝ) ^ 2 := fun _ => by ring
      simp_rw [hmul_sub, sum_sub_distrib, ← mul_sum, hpart_sum, sq]
    linarith
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr).ne'
  have hvar_eq : ∑ i : Fin r, ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 =
      (∑ i : Fin r, (#(colorPart c i) : ℝ) ^ 2) - (m : ℝ) ^ 2 / (r : ℝ) := by
    have hterm : ∀ i : Fin r, ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 =
        (#(colorPart c i) : ℝ) ^ 2 - 2 * ((m : ℝ) / (r : ℝ)) * (#(colorPart c i) : ℝ) +
          ((m : ℝ) / (r : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hpart_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr_ne]; ring
  have hvar_le : ∑ i : Fin r, ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 ≤
      (μ * (m : ℝ)) ^ 2 := by
    have hparam_m : (η₀ + 2 * ε) * (m : ℝ) ^ 2 ≤ μ ^ 2 * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hsum_param (sq_nonneg (m : ℝ))
    have h1mr : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) ^ 2 =
        (m : ℝ) ^ 2 - (m : ℝ) ^ 2 / (r : ℝ) - η₀ * (m : ℝ) ^ 2 := by ring
    have hmu2 : (μ * (m : ℝ)) ^ 2 = μ ^ 2 * (m : ℝ) ^ 2 := by ring
    dsimp only [m] at *; linarith
  have hsingle : ((#(colorPart c j) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2 ≤ (μ * (m : ℝ)) ^ 2 :=
    (single_le_sum (f := fun i : Fin r => ((#(colorPart c i) : ℝ) - (m : ℝ) / (r : ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ j)).trans hvar_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsingle (mul_nonneg hμ (Nat.cast_nonneg m)))

private lemma card_colorPart_sdiff_neighborFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (c : V → Fin r) {μ η₀ : ℝ}
    (hη₀_le : η₀ ≤ μ) {v : V} {j : Fin r} (hj : j ≠ c v)
    (hgood : (degIn G c (c v) v : ℝ) < μ * (Fintype.card V : ℝ))
    (hpart : |(#(colorPart c (c v)) : ℝ) - (Fintype.card V : ℝ) / (r : ℝ)| ≤
      μ * (Fintype.card V : ℝ))
    (hdeg : (1 - 1 / (r : ℝ) - η₀) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) :
    (#(colorPart c j \ G.neighborFinset v) : ℝ) ≤ 3 * μ * (Fintype.card V : ℝ) := by
  let m : ℕ := Fintype.card V
  have hsub : colorPart c j \ G.neighborFinset v ⊆
      (univ \ colorPart c (c v)) \ (G.neighborFinset v \ colorPart c (c v)) := by
    intro z hz
    obtain ⟨hz_j, hz_not_nb⟩ := mem_sdiff.mp hz
    have hcz : c z = j := (mem_filter.mp hz_j).2
    refine mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, fun hz_in => hz_not_nb (mem_sdiff.mp hz_in).1⟩
    exact fun hz_cv => hj (hcz.symm.trans (mem_filter.mp hz_cv).2)
  have hnb_sub : G.neighborFinset v \ colorPart c (c v) ⊆ univ \ colorPart c (c v) :=
    sdiff_subset_sdiff (subset_univ _) Subset.rfl
  have hcard_nb_sdiff :
      #(G.neighborFinset v \ colorPart c (c v)) = G.degree v - degIn G c (c v) v := by
    have hinter : G.neighborFinset v ∩ colorPart c (c v) =
        (G.neighborFinset v).filter (fun u => c u = c v) := by ext u; simp [colorPart]
    have hadd := card_sdiff_add_card_inter (G.neighborFinset v) (colorPart c (c v))
    rw [hinter, card_neighborFinset_eq_degree] at hadd
    change #(G.neighborFinset v \ colorPart c (c v)) + degIn G c (c v) v = G.degree v at hadd
    omega
  have hcard_le_nat : #(colorPart c j \ G.neighborFinset v) ≤
      (m - #(colorPart c (c v))) - (G.degree v - degIn G c (c v) v) := by
    calc #(colorPart c j \ G.neighborFinset v)
        ≤ #((univ \ colorPart c (c v)) \ (G.neighborFinset v \ colorPart c (c v))) := card_le_card hsub
      _ = (m - #(colorPart c (c v))) - (G.degree v - degIn G c (c v) v) := by
          rw [card_sdiff_of_subset hnb_sub, card_sdiff_of_subset (subset_univ _), card_univ, hcard_nb_sdiff]
  have hdegIn_le_deg : degIn G c (c v) v ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact card_filter_le _ _
  have hsub_le_outer : G.degree v - degIn G c (c v) v ≤ m - #(colorPart c (c v)) := by
    have h1 := card_le_card hnb_sub
    rwa [hcard_nb_sdiff, card_sdiff_of_subset (subset_univ _), card_univ] at h1
  have h1 : (#(colorPart c j \ G.neighborFinset v) : ℝ) ≤
      (((m - #(colorPart c (c v))) - (G.degree v - degIn G c (c v) v) : ℕ) : ℝ) := by
    exact_mod_cast hcard_le_nat
  rw [Nat.cast_sub hsub_le_outer, Nat.cast_sub (card_le_univ _), Nat.cast_sub hdegIn_le_deg] at h1
  have hpart_low : (m : ℝ) / (r : ℝ) - μ * (m : ℝ) ≤ (#(colorPart c (c v)) : ℝ) := by
    dsimp only [m] at *; linarith [(abs_le.mp hpart).1]
  have hη₀_m : η₀ * (m : ℝ) ≤ μ * (m : ℝ) := mul_le_mul_of_nonneg_right hη₀_le (Nat.cast_nonneg m)
  have hdiv_eq : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) =
      (m : ℝ) - (m : ℝ) / (r : ℝ) - η₀ * (m : ℝ) := by ring
  dsimp only [m] at *; linarith

private lemma cross_degIn_ge_of_min_monoSubgraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr2 : 2 ≤ r) {c : V → Fin r}
    (hmin : ∀ v j, degIn G c (c v) v ≤ degIn G c j v) {μ η₀ : ℝ}
    (hμ_pos : 0 ≤ μ) (hη₀_le : η₀ ≤ μ) (hr3_μ : (r : ℝ) ^ 3 * μ ≤ 1 / 64)
    (hpart_up : ∀ i : Fin r,
      (#(colorPart c i) : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) + μ * (Fintype.card V : ℝ))
    {x : V} (hdeg : (1 - 1 / (r : ℝ) - η₀) * (Fintype.card V : ℝ) ≤ (G.degree x : ℝ))
    {j : Fin r} (hj : j ≠ c x) :
    (1 / (2 * (r : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤ (degIn G c j x : ℝ) := by
  let m : ℕ := Fintype.card V
  by_cases hhigh : (1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) ≤ (degIn G c (c x) x : ℝ)
  · exact hhigh.trans (Nat.cast_le.mpr (hmin x j))
  · push Not at hhigh
    let rest : Finset (Fin r) := (univ.erase (c x)).erase j
    have hj_mem : j ∈ (univ : Finset (Fin r)).erase (c x) := mem_erase.mpr ⟨hj, mem_univ j⟩
    have hsum_split : (G.degree x : ℝ) = (degIn G c (c x) x : ℝ) + (degIn G c j x : ℝ) +
        ∑ i ∈ rest, (degIn G c i x : ℝ) := by
      have hnat := sum_degIn_eq_degree G c x
      have h1 := (add_sum_erase univ (fun i => degIn G c i x) (mem_univ (c x))).symm
      have h2 := (add_sum_erase (univ.erase (c x)) (fun i => degIn G c i x) hj_mem).symm
      have htot : G.degree x = degIn G c (c x) x + degIn G c j x + ∑ i ∈ rest, degIn G c i x := by
        dsimp only [rest]; omega
      exact_mod_cast htot
    have hdegIn_le_part (i : Fin r) : (degIn G c i x : ℝ) ≤ (#(colorPart c i) : ℝ) :=
      Nat.cast_le.mpr (card_le_card fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩)
    have hrest_card : (#rest : ℝ) = (r : ℝ) - 2 := by
      have hc2 : #rest = r - 2 := by
        dsimp [rest]
        rw [card_erase_of_mem hj_mem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      rw [hc2, Nat.cast_sub hr2, Nat.cast_ofNat]
    have hrest_sum : ∑ i ∈ rest, (degIn G c i x : ℝ) ≤
        ((r : ℝ) - 2) * ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) := by
      calc ∑ i ∈ rest, (degIn G c i x : ℝ)
          ≤ ∑ _i ∈ rest, ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) :=
            sum_le_sum fun i _ => (hdegIn_le_part i).trans (hpart_up i)
        _ = ((r : ℝ) - 2) * ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, hrest_card]
    have hr_pos : (0 : ℝ) < r := by positivity
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have hcoeff : 1 / (2 * (r : ℝ) ^ 2) ≤
        (1 - 1 / (r : ℝ) - η₀) - 1 / (2 * (r : ℝ) ^ 2) - ((r : ℝ) - 2) * (1 / (r : ℝ) + μ) := by
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hr2_pos
      have hlhs : (r : ℝ) ^ 2 * (1 / (2 * (r : ℝ) ^ 2)) = 1 / 2 := by field_simp [hr_pos.ne']
      have hrhs : (r : ℝ) ^ 2 * ((1 - 1 / (r : ℝ) - η₀) - 1 / (2 * (r : ℝ) ^ 2) -
            ((r : ℝ) - 2) * (1 / (r : ℝ) + μ)) =
          (r : ℝ) - 1 / 2 - (r : ℝ) ^ 2 * η₀ - (r : ℝ) ^ 2 * ((r : ℝ) - 2) * μ := by
        field_simp [hr_pos.ne']; ring
      have h1 : (r : ℝ) ^ 2 * η₀ ≤ (r : ℝ) ^ 2 * μ := mul_le_mul_of_nonneg_left hη₀_le hr2_pos.le
      have h2 : (r : ℝ) ^ 2 * μ + (r : ℝ) ^ 2 * ((r : ℝ) - 2) * μ ≤ (r : ℝ) ^ 3 * μ := by
        nlinarith [hμ_pos, hr2_pos]
      linarith
    have hcoeff_m := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg m)
    have hprod_expand : ((r : ℝ) - 2) * ((m : ℝ) / (r : ℝ) + μ * (m : ℝ)) =
        ((r : ℝ) - 2) * (1 / (r : ℝ) + μ) * (m : ℝ) := by ring
    dsimp only [m] at *; linarith

private lemma card_sub_one_le_card_erase {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    #s - 1 ≤ #(s.erase a) := by
  by_cases ha : a ∈ s
  · rw [card_erase_of_mem ha]
  · rw [erase_eq_of_notMem ha]; omega

private lemma exists_initial_part_with_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr2 : 2 ≤ r) (ht2 : 2 ≤ t)
    (c : V → Fin r) {μ : ℝ} (hμ_def : μ = 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)))
    (hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ Fintype.card V) {B_bad : Finset V}
    (hB_def : ∀ v : V, v ∈ B_bad ↔ μ * (Fintype.card V : ℝ) ≤ (degIn G c (c v) v : ℝ))
    (hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (Fintype.card V : ℝ))
    (hpart_low : ∀ j : Fin r,
      (Fintype.card V : ℝ) / (r : ℝ) - μ * (Fintype.card V : ℝ) ≤ (#(colorPart c j) : ℝ))
    {x₀ y₀ : V} (hadj₀ : G.Adj x₀ y₀) (hc₀ : c x₀ = c y₀) :
    ∃ (i₀ : Fin r) (x y : V) (A₀ : Finset V),
      G.Adj x y ∧ c x = i₀ ∧ x ∈ A₀ ∧ y ∈ A₀ ∧ A₀ ⊆ colorPart c i₀ ∧ #A₀ = t ∧
      ∀ u ∈ A₀.erase x, u ∉ B_bad := by
  let m : ℕ := Fintype.card V
  let i₀ : Fin r := c x₀
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hμ_pos : 0 < μ := by rw [hμ_def]; positivity
  have hgood_edge : ∃ x y : V, G.Adj x y ∧ c x = i₀ ∧ c y = i₀ ∧ y ∉ B_bad := by
    by_cases hy₀ : y₀ ∈ B_bad
    · have hdeg_ge : μ * (m : ℝ) ≤ (degIn G c i₀ y₀ : ℝ) := by
        have h1 := (hB_def y₀).mp hy₀; rwa [← hc₀] at h1
      have hμm_pos : 0 < μ * (m : ℝ) := mul_pos hμ_pos hm_pos
      have hlt_deg : #B_bad < #((G.neighborFinset y₀).filter (fun u => c u = i₀)) := by
        have hlt_real : (#B_bad : ℝ) < (degIn G c i₀ y₀ : ℝ) := by dsimp only [m] at *; linarith
        exact_mod_cast hlt_real
      have hne_sdiff : (((G.neighborFinset y₀).filter (fun u => c u = i₀)) \ B_bad).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
        exact not_le_of_gt hlt_deg (card_le_card hempty)
      obtain ⟨y', hy'⟩ := hne_sdiff
      obtain ⟨hy'_in, hy'_good⟩ := mem_sdiff.mp hy'
      obtain ⟨hy'_nb, hy'_c⟩ := mem_filter.mp hy'_in
      rw [mem_neighborFinset] at hy'_nb
      exact ⟨y₀, y', hy'_nb, hc₀.symm, hy'_c, hy'_good⟩
    · exact ⟨x₀, y₀, hadj₀, rfl, hc₀.symm, hy₀⟩
  obtain ⟨x, y, hxy, hcx, hcy, hy_good⟩ := hgood_edge
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let pool : Finset V := ((colorPart c i₀ \ B_bad).erase x).erase y
  have hpool_ge : t - 2 ≤ #pool := by
    have h1 : #(colorPart c i₀) - #B_bad ≤ #(colorPart c i₀ \ B_bad) :=
      le_card_sdiff B_bad (colorPart c i₀)
    have ha := card_sub_one_le_card_erase (colorPart c i₀ \ B_bad) x
    have hb := card_sub_one_le_card_erase ((colorPart c i₀ \ B_bad).erase x) y
    have h2 : #(colorPart c i₀ \ B_bad) - 2 ≤ #pool := by dsimp only [pool]; omega
    have hr_pos : (0 : ℝ) < r := by positivity
    have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have hμ_bound : (3 / 2 : ℝ) * μ ≤ 1 / (2 * (r : ℝ)) := by
      rw [hμ_def, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have hr3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith [sq_nonneg (r : ℝ)]
      nlinarith
    have hm_t : (2 * (r : ℝ)) * (t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 2 * r * t ≤ m by nlinarith)
    have hdiff_real : (t : ℝ) ≤ (#(colorPart c i₀) : ℝ) - (#B_bad : ℝ) := by
      have hlow := hpart_low i₀
      have hmul := mul_le_mul_of_nonneg_right hμ_bound hm_pos.le
      have hsub_half : (m : ℝ) / (r : ℝ) - (m : ℝ) / (2 * (r : ℝ)) =
          (1 / (2 * (r : ℝ))) * (m : ℝ) := by field_simp [hr_pos.ne']; ring
      have ht_le_div : (t : ℝ) ≤ (m : ℝ) / (2 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      dsimp only [m] at *; linarith
    have hdiff_nat : t ≤ #(colorPart c i₀) - #B_bad := by
      by_cases hle : #B_bad ≤ #(colorPart c i₀)
      · rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hle]; exact hdiff_real
      · have hlt : (#(colorPart c i₀) : ℝ) < (#B_bad : ℝ) := by exact_mod_cast not_le.mp hle
        linarith
    omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq hpool_ge
  let A₀ : Finset V := insert x (insert y S₀)
  have hy_not_S₀ : y ∉ S₀ := fun hyS => (mem_erase.mp (hS₀_sub hyS)).1 rfl
  have hx_not_S₀ : x ∉ S₀ := fun hxS => (mem_erase.mp (mem_erase.mp (hS₀_sub hxS)).2).1 rfl
  have hx_not_ins : x ∉ insert y S₀ := by
    rw [mem_insert]; rintro (rfl | hxS)
    · exact hxy_ne rfl
    · exact hx_not_S₀ hxS
  have hA₀_card : #A₀ = t := by
    dsimp [A₀]; rw [card_insert_of_notMem hx_not_ins, card_insert_of_notMem hy_not_S₀, hS₀_card]; omega
  have hA₀_sub : A₀ ⊆ colorPart c i₀ := by
    intro u hu; simp only [A₀, mem_insert] at hu
    rcases hu with rfl | rfl | huS
    · exact mem_filter.mpr ⟨mem_univ u, hcx⟩
    · exact mem_filter.mpr ⟨mem_univ u, hcy⟩
    · exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase (hS₀_sub huS)))).1
  refine ⟨i₀, x, y, A₀, hxy, hcx, mem_insert_self x _, mem_insert_of_mem (mem_insert_self y S₀),
    hA₀_sub, hA₀_card, fun u hu => ?_⟩
  obtain ⟨hu_ne_x, hu_in⟩ := mem_erase.mp hu
  simp only [A₀, mem_insert] at hu_in
  rcases hu_in with rfl | rfl | huS
  · exact (hu_ne_x rfl).elim
  · exact hy_good
  · exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase (hS₀_sub huS)))).2

private lemma exists_next_part_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr2 : 2 ≤ r)
    (c : V → Fin r) {μ : ℝ} (hμ_def : μ = 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)))
    (hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ Fintype.card V) {B_bad : Finset V}
    (hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (Fintype.card V : ℝ))
    (hmiss : ∀ ⦃u : V⦄, u ∉ B_bad → ∀ ⦃j : Fin r⦄, j ≠ c u →
      (#(colorPart c j \ G.neighborFinset u) : ℝ) ≤ 3 * μ * (Fintype.card V : ℝ))
    (hcross : ∀ (z : V) ⦃j : Fin r⦄, j ≠ c z →
      (1 / (2 * (r : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤ (degIn G c j z : ℝ))
    {x : V} {j₀ : Fin r} (hj₀_ne_cx : j₀ ≠ c x) (A : Fin r → Finset V)
    (hAi_le : ∀ i : Fin r, #((A i).erase x) ≤ t)
    (hAi_good : ∀ i : Fin r, i ≠ j₀ → ∀ u ∈ (A i).erase x, u ∉ B_bad ∧ c u ≠ j₀) :
    ∃ T₀ : Finset V, T₀ ⊆ colorPart c j₀ \ B_bad ∧ #T₀ = t ∧
      ∀ w ∈ T₀, ∀ i : Fin r, i ≠ j₀ → ∀ u ∈ A i, G.Adj u w := by
  let m : ℕ := Fintype.card V
  let goodPrev : Finset V := (univ.erase j₀).biUnion (fun i => (A i).erase x)
  let startSet : Finset V := ((G.neighborFinset x).filter (fun w => c w = j₀)) \ B_bad
  let badMiss : Finset V := goodPrev.biUnion (fun u => colorPart c j₀ \ G.neighborFinset u)
  let cand : Finset V :=
    (colorPart c j₀ \ B_bad).filter (fun w => ∀ i : Fin r, i ≠ j₀ → ∀ u ∈ A i, G.Adj u w)
  have hsub_cand : startSet \ badMiss ⊆ cand := by
    intro w hw
    obtain ⟨hw_start, hw_not_miss⟩ := mem_sdiff.mp hw
    obtain ⟨hw_nb_x, hw_good⟩ := mem_sdiff.mp hw_start
    obtain ⟨hw_x, hcw⟩ := mem_filter.mp hw_nb_x
    rw [mem_neighborFinset] at hw_x
    have hw_part : w ∈ colorPart c j₀ := mem_filter.mpr ⟨mem_univ w, hcw⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw_part, hw_good⟩, fun i hi_ne u huA => ?_⟩
    by_cases hux : u = x
    · exact hux ▸ hw_x
    · have hu_prev : u ∈ goodPrev :=
        mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi_ne, mem_univ i⟩, mem_erase.mpr ⟨hux, huA⟩⟩
      by_contra hnot_adj
      refine hw_not_miss (mem_biUnion.mpr ⟨u, hu_prev, mem_sdiff.mpr ⟨hw_part, ?_⟩⟩)
      rwa [mem_neighborFinset]
  have hgoodPrev_props : ∀ u ∈ goodPrev, u ∉ B_bad ∧ c u ≠ j₀ := by
    intro u hu
    obtain ⟨i, hi_er, hu_er⟩ := mem_biUnion.mp hu
    exact hAi_good i (mem_erase.mp hi_er).1 u hu_er
  have hgoodPrev_card : #goodPrev ≤ r * t := by
    calc #goodPrev ≤ ∑ i ∈ univ.erase j₀, #((A i).erase x) := card_biUnion_le
      _ ≤ ∑ _i ∈ univ.erase j₀, t := sum_le_sum fun i _ => hAi_le i
      _ = #(univ.erase j₀) * t := by rw [sum_const, smul_eq_mul]
      _ ≤ r * t := Nat.mul_le_mul_right t (card_erase_le.trans_eq (by simp))
  have hmiss_card : (#badMiss : ℝ) ≤ 3 * (r : ℝ) * (t : ℝ) * μ * (m : ℝ) := by
    have h1_r : (#badMiss : ℝ) ≤
        ∑ u ∈ goodPrev, (#(colorPart c j₀ \ G.neighborFinset u) : ℝ) := by
      exact_mod_cast (card_biUnion_le :
        #badMiss ≤ ∑ u ∈ goodPrev, #(colorPart c j₀ \ G.neighborFinset u))
    have h2_r : ∑ u ∈ goodPrev, (#(colorPart c j₀ \ G.neighborFinset u) : ℝ) ≤
        (#goodPrev : ℝ) * (3 * μ * (m : ℝ)) := by
      calc ∑ u ∈ goodPrev, (#(colorPart c j₀ \ G.neighborFinset u) : ℝ)
          ≤ ∑ _u ∈ goodPrev, (3 * μ * (m : ℝ)) := sum_le_sum fun u hu =>
            hmiss (hgoodPrev_props u hu).1 (hgoodPrev_props u hu).2.symm
        _ = (#goodPrev : ℝ) * (3 * μ * (m : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    have hμ_nn : 0 ≤ μ := by rw [hμ_def]; positivity
    have hgp_r : (#goodPrev : ℝ) ≤ (r : ℝ) * (t : ℝ) := by exact_mod_cast hgoodPrev_card
    have hmul := mul_le_mul_of_nonneg_right hgp_r (show 0 ≤ 3 * μ * (m : ℝ) by positivity)
    linarith
  have hcand_ge : t ≤ #cand := by
    by_cases ht0 : t = 0
    · omega
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have hr_pos : (0 : ℝ) < r := by positivity
    have hcross_x : (1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) ≤ (degIn G c j₀ x : ℝ) := hcross x hj₀_ne_cx
    have hμ_sum : μ / 2 + 3 * (r : ℝ) * (t : ℝ) * μ ≤ 1 / (4 * (r : ℝ) ^ 2) := by
      rw [hμ_def]
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero ht0
      have hrt_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) := by nlinarith
      have hd : 0 ≤ 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)) := by positivity
      have h1 : (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) / 2 ≤
          (r : ℝ) * (t : ℝ) * (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) := by nlinarith
      have h2 : 4 * (r : ℝ) * (t : ℝ) * (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) =
          1 / (8 * (r : ℝ) ^ 2) := by field_simp [hr_pos.ne', ht_pos.ne']; ring
      have h3 : 1 / (8 * (r : ℝ) ^ 2) ≤ 1 / (4 * (r : ℝ) ^ 2) := by gcongr; norm_num
      linarith
    have hm_t : 4 * (r : ℝ) ^ 2 * (t : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (show 4 * r ^ 2 * t ≤ m by omega)
    have ht_real : (t : ℝ) ≤ (degIn G c j₀ x : ℝ) - (#B_bad : ℝ) - (#badMiss : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hμ_sum (Nat.cast_nonneg m)
      have hdiff : (1 / (2 * (r : ℝ) ^ 2)) * (m : ℝ) - (1 / (4 * (r : ℝ) ^ 2)) * (m : ℝ) =
          (1 / (4 * (r : ℝ) ^ 2)) * (m : ℝ) := by field_simp [hr_pos.ne']; ring
      have hdiv : (1 / (4 * (r : ℝ) ^ 2)) * (4 * (r : ℝ) ^ 2 * (t : ℝ)) = (t : ℝ) := by
        field_simp [hr_pos.ne']
      have hq_pos : (0 : ℝ) ≤ 1 / (4 * (r : ℝ) ^ 2) := by positivity
      have ht_le_q : (t : ℝ) ≤ (1 / (4 * (r : ℝ) ^ 2)) * (m : ℝ) := by nlinarith
      dsimp only [m] at *; linarith
    have hstart_ge : degIn G c j₀ x - #B_bad ≤ #startSet :=
      le_card_sdiff B_bad ((G.neighborFinset x).filter (fun w => c w = j₀))
    have hsdiff_ge : #startSet - #badMiss ≤ #(startSet \ badMiss) := le_card_sdiff badMiss startSet
    have hcand_ge_sdiff : #(startSet \ badMiss) ≤ #cand := card_le_card hsub_cand
    by_cases hB_le : #B_bad ≤ degIn G c j₀ x
    · by_cases hM_le : #badMiss ≤ degIn G c j₀ x - #B_bad
      · have hnat_le : t ≤ degIn G c j₀ x - #B_bad - #badMiss := by
          rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hM_le, Nat.cast_sub hB_le]; exact ht_real
        omega
      · have hlt : ((degIn G c j₀ x - #B_bad : ℕ) : ℝ) < (#badMiss : ℝ) := by
          exact_mod_cast not_le.mp hM_le
        rw [Nat.cast_sub hB_le] at hlt; linarith
    · have hlt : (degIn G c j₀ x : ℝ) < (#B_bad : ℝ) := by exact_mod_cast not_le.mp hB_le
      linarith
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq hcand_ge
  exact ⟨T₀, hT₀_sub.trans (filter_subset _ _), hT₀_card, fun w hw => (mem_filter.mp (hT₀_sub hw)).2⟩

private lemma exists_complete_multipartite_parts_of_initial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r t : ℕ} (hr2 : 2 ≤ r)
    (c : V → Fin r) {μ : ℝ} (hμ_def : μ = 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ)))
    (hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ Fintype.card V) {B_bad : Finset V}
    (hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (Fintype.card V : ℝ))
    (hmiss : ∀ ⦃u : V⦄, u ∉ B_bad → ∀ ⦃j : Fin r⦄, j ≠ c u →
      (#(colorPart c j \ G.neighborFinset u) : ℝ) ≤ 3 * μ * (Fintype.card V : ℝ))
    (hcross : ∀ (z : V) ⦃j : Fin r⦄, j ≠ c z →
      (1 / (2 * (r : ℝ) ^ 2)) * (Fintype.card V : ℝ) ≤ (degIn G c j z : ℝ))
    {i₀ : Fin r} {x : V} {A₀ : Finset V}
    (hcx : c x = i₀) (hA₀_sub : A₀ ⊆ colorPart c i₀) (hA₀_card : #A₀ = t)
    (hA₀_good : ∀ u ∈ A₀.erase x, u ∉ B_bad) :
    ∃ A : Fin r → Finset V,
      A i₀ = A₀ ∧ (∀ j : Fin r, A j ⊆ colorPart c j) ∧ (∀ j : Fin r, #(A j) = t) ∧
      (∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → G.Adj u v) := by
  suffices hind : ∀ k : ℕ, k ≤ r →
      ∃ A : Fin r → Finset V,
        A i₀ = A₀ ∧
        (∀ j : Fin r, j ≠ i₀ → j.1 < k → A j ⊆ colorPart c j \ B_bad ∧ #(A j) = t) ∧
        (∀ j : Fin r, j ≠ i₀ → k ≤ j.1 → A j = ∅) ∧
        (∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → G.Adj u v) by
    obtain ⟨A, hAi₀, hlt, _, hcomp⟩ := hind r le_rfl
    refine ⟨A, hAi₀, fun j => ?_, fun j => ?_, hcomp⟩
    · by_cases hj : j = i₀; · exact hj ▸ hAi₀ ▸ hA₀_sub
      · exact (hlt j hj j.2).1.trans sdiff_subset
    · by_cases hj : j = i₀; · exact hj ▸ hAi₀ ▸ hA₀_card
      · exact (hlt j hj j.2).2
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j => if j = i₀ then A₀ else ∅, by simp, fun j _ hjlt => ?_,
      fun j hj _ => by simp [hj], fun i j hij u hu v hv => ?_⟩
    · exact (Nat.not_lt_zero j.1 hjlt).elim
    · by_cases hi : i = i₀
      · simp [show j ≠ i₀ from fun h => hij (hi.trans h.symm)] at hv
      · simp [hi] at hu
  | succ k ih =>
    intro hk_le
    obtain ⟨A, hAi₀, hlt, hge, hcomp⟩ := ih (Nat.le_of_succ_le hk_le)
    let j₀ : Fin r := ⟨k, hk_le⟩
    by_cases hj₀_eq : j₀ = i₀
    · refine ⟨A, hAi₀, fun j hj hj_lt => ?_, fun j hj hj_ge => hge j hj (by omega), hcomp⟩
      have hj_ne_k : j.1 ≠ k := fun hval => hj (hj₀_eq ▸ Fin.ext hval)
      exact hlt j hj (by omega)
    · obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_adj⟩ :=
        exists_next_part_subset G hr2 c hμ_def hm_large hB_card hmiss hcross
          (by rwa [hcx]) A
          (fun i => card_erase_le.trans (by
            by_cases hi₀ : i = i₀; · rw [hi₀, hAi₀, hA₀_card]
            · by_cases hik : i.1 < k; · rw [(hlt i hi₀ hik).2]
              · rw [hge i hi₀ (Nat.le_of_not_lt hik), card_empty]; exact Nat.zero_le t))
          (fun i hi_ne_j₀ u hu_er => by
            obtain ⟨hu_ne_x, huA⟩ := mem_erase.mp hu_er
            by_cases hi₀ : i = i₀
            · rw [hi₀] at hi_ne_j₀; rw [hi₀, hAi₀] at huA
              exact ⟨hA₀_good u (mem_erase.mpr ⟨hu_ne_x, huA⟩),
                (mem_filter.mp (hA₀_sub huA)).2 ▸ hi_ne_j₀⟩
            · by_cases hik : i.1 < k
              · obtain ⟨hu_part, hu_good⟩ := mem_sdiff.mp ((hlt i hi₀ hik).1 huA)
                exact ⟨hu_good, (mem_filter.mp hu_part).2 ▸ hi_ne_j₀⟩
              · rw [hge i hi₀ (Nat.le_of_not_lt hik)] at huA; exact (notMem_empty u huA).elim)
      let A' : Fin r → Finset V := Function.update A j₀ T₀
      refine ⟨A', ?_, ?_, ?_, ?_⟩
      · dsimp [A']; rw [Function.update_of_ne (Ne.symm hj₀_eq), hAi₀]
      · intro j hj_ne_i₀ hj_lt; dsimp [A']
        by_cases hjj₀ : j = j₀
        · subst hjj₀; rw [Function.update_self]; exact ⟨hT₀_sub, hT₀_card⟩
        · rw [Function.update_of_ne hjj₀]
          have hj_ne_k : j.1 ≠ k := fun hval => hjj₀ (Fin.ext hval)
          exact hlt j hj_ne_i₀ (by omega)
      · intro j hj_ne_i₀ hj_ge
        have hjj₀ : j ≠ j₀ := fun h => by have : j.1 = k := congrArg Fin.val h; omega
        dsimp [A']; rw [Function.update_of_ne hjj₀]; exact hge j hj_ne_i₀ (by omega)
      · intro i j hij u hu v hv; dsimp [A'] at hu hv
        by_cases hij₀ : i = j₀
        · subst hij₀; have hjj₀ : j ≠ j₀ := hij.symm
          rw [Function.update_self] at hu; rw [Function.update_of_ne hjj₀] at hv
          exact (hT₀_adj u hu j hjj₀ v hv).symm
        · rw [Function.update_of_ne hij₀] at hu
          by_cases hjj₀ : j = j₀
          · subst hjj₀; rw [Function.update_self] at hv; exact hT₀_adj v hv i hij₀ u hu
          · rw [Function.update_of_ne hjj₀] at hv; exact hcomp hij hu hv

private lemma exists_colorable_of_minDegree {W : Type*} [Fintype W] {H : SimpleGraph W}
    {r : ℕ} (hH : IsColorCritical H) (hr2 : 2 ≤ r)
    (hχ : H.chromaticNumber = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ η : ℝ, 0 < η ∧ ∃ M₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      M₀ ≤ Fintype.card V → H.Free G →
      (∀ v : V, (1 - 1 / (r : ℝ) - η) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      G.Colorable r := by
  classical
  have hr : 1 ≤ r := by omega
  let t : ℕ := max 2 (Fintype.card W)
  have ht2 : 2 ≤ t := le_max_left 2 _
  have htW : Fintype.card W ≤ t := le_max_right 2 _
  let μ : ℝ := 1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))
  have hμ_pos : 0 < μ := by positivity
  let η₀ : ℝ := μ ^ 2 / 2
  let ε : ℝ := μ ^ 2 / 4
  obtain ⟨δ₀, hδ₀_pos, N₀, hstab⟩ :=
    stability_of_minDegree hr2 hχ (show 0 < ε by positivity)
  let η : ℝ := min η₀ δ₀
  let M₀ : ℕ := max N₀ (4 * r ^ 2 * t + 4 * r * t + 1)
  refine ⟨η, lt_min (by positivity) hδ₀_pos, M₀, fun {V} _ G _ hm hfree hdeg => ?_⟩
  let m : ℕ := Fintype.card V
  have hm_N₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hm_large : 4 * r ^ 2 * t + 4 * r * t + 1 ≤ m := (le_max_right _ _).trans hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hη_le_δ₀ : η ≤ δ₀ := min_le_right η₀ δ₀
  have hη_le_η₀ : η ≤ η₀ := min_le_left η₀ δ₀
  have hdeg_δ₀ (v : V) : (1 - 1 / (r : ℝ) - δ₀) * (m : ℝ) ≤ (G.degree v : ℝ) := by
    dsimp only [m] at *; nlinarith [hdeg v, hm_pos]
  obtain ⟨E, _, hE_card, ⟨C₀⟩⟩ := hstab G hm_N₀ hfree hdeg_δ₀
  have hmono_C₀ : (#(monoSubgraph G C₀).edgeFinset : ℝ) ≤ ε * (m : ℝ) ^ 2 := by
    have hsub : (monoSubgraph G C₀).edgeFinset ⊆ E := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨huv, hc_eq⟩ := (monoSubgraph G C₀).mem_edgeFinset.mp he
      by_contra hnotE
      exact C₀.valid (deleteEdges_adj.mpr ⟨huv, by simpa [mem_coe] using hnotE⟩) hc_eq
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hE_card
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, -, hc_min⟩ :=
    exists_min_image (univ : Finset (V → Fin r)) (fun c' => #(monoSubgraph G c').edgeFinset)
      univ_nonempty
  have hmin_c : ∀ c' : V → Fin r,
      #(monoSubgraph G c).edgeFinset ≤ #(monoSubgraph G c').edgeFinset :=
    fun c' => hc_min c' (mem_univ c')
  have hmono_c : (#(monoSubgraph G c).edgeFinset : ℝ) ≤ ε * (m : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (hmin_c C₀)).trans hmono_C₀
  have h2edges : (1 - 1 / (r : ℝ) - η) * (m : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
    have hsum_deg : ∑ _v : V, (1 - 1 / (r : ℝ) - η) * (m : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) :=
      sum_le_sum fun v _ => hdeg v
    rw [sum_const, card_univ, nsmul_eq_mul] at hsum_deg
    have htwice : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    dsimp only [m] at *; nlinarith
  have h2edges_η₀ : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
    nlinarith [sq_nonneg (m : ℝ)]
  have hdeg_η₀ (v : V) : (1 - 1 / (r : ℝ) - η₀) * (m : ℝ) ≤ (G.degree v : ℝ) := by
    dsimp only [m] at *; nlinarith [hdeg v, hm_pos]
  have hpart_abs (j : Fin r) : |(#(colorPart c j) : ℝ) - (m : ℝ) / (r : ℝ)| ≤ μ * (m : ℝ) :=
    abs_card_colorPart_sub_le G hr c hμ_pos.le (by dsimp [η₀, ε]; linarith) h2edges_η₀ hmono_c j
  have hμ_le1 : μ ≤ 1 := by
    dsimp [μ]
    have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hr)
    have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hη₀_le_μ : η₀ ≤ μ := by dsimp [η₀]; nlinarith [hμ_pos]
  have hr3_μ : (r : ℝ) ^ 3 * μ ≤ 1 / 64 := by
    dsimp [μ]
    have hr_pos : (0 : ℝ) < r := by positivity
    have ht_ge2 : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have hcancel : (r : ℝ) ^ 3 * (1 / (32 * (r : ℝ) ^ 3 * (t : ℝ))) = 1 / (32 * (t : ℝ)) := by
      field_simp [hr_pos.ne', (show (0 : ℝ) < t by positivity).ne']
    rw [hcancel]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let B_bad : Finset V := univ.filter (fun v => μ * (m : ℝ) ≤ (degIn G c (c v) v : ℝ))
  have hB_card : (#B_bad : ℝ) ≤ (μ / 2) * (m : ℝ) := by
    have hmarkov : μ * (m : ℝ) * (#B_bad : ℝ) ≤ ∑ v : V, (degIn G c (c v) v : ℝ) := by
      calc μ * (m : ℝ) * (#B_bad : ℝ)
          = ∑ _v ∈ B_bad, μ * (m : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B_bad, (degIn G c (c v) v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ ≤ ∑ v : V, (degIn G c (c v) v : ℝ) := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hsum_mono : ∑ v : V, (degIn G c (c v) v : ℝ) = 2 * (#(monoSubgraph G c).edgeFinset : ℝ) := by
      exact_mod_cast sum_degIn_self_eq_twice_mono G c
    have h2mono : 2 * (#(monoSubgraph G c).edgeFinset : ℝ) ≤ (μ * (m : ℝ)) * ((μ / 2) * (m : ℝ)) := by
      dsimp [ε] at hmono_c; nlinarith
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hμ_pos hm_pos)
  refine ⟨Coloring.mk c fun {x₀ y₀} hadj₀ hc₀ => ?_⟩
  obtain ⟨i₀, x, y, A₀, hxy, hcx, hxA₀, hyA₀, hA₀_sub, hA₀_card, hA₀_good⟩ :=
    exists_initial_part_with_edge G hr2 ht2 c rfl hm_large
      (fun v => mem_filter.trans (and_iff_right (mem_univ v))) hB_card
      (fun j => by linarith [(abs_le.mp (hpart_abs j)).1]) hadj₀ hc₀
  obtain ⟨A, hAi₀, hA_sub, hA_card, hA_comp⟩ :=
    exists_complete_multipartite_parts_of_initial G hr2 c rfl hm_large hB_card
      (fun u hu j hj => card_colorPart_sdiff_neighborFinset_le G c hη₀_le_μ hj
        (not_le.mp fun hle => hu (mem_filter.mpr ⟨mem_univ u, hle⟩))
        (hpart_abs (c u)) (hdeg_η₀ u))
      (fun z j hj => cross_degIn_ge_of_min_monoSubgraph G hr2
        (degIn_self_le_of_min_monoSubgraph G hmin_c) hμ_pos.le hη₀_le_μ hr3_μ
        (fun i => by linarith [(abs_le.mp (hpart_abs i)).2]) (hdeg_η₀ z) hj)
      hcx hA₀_sub hA₀_card hA₀_good
  have hdisj : Pairwise (Disjoint on A) := fun i j hij => by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun v hvi hvj =>
      hij ((mem_filter.mp (hA_sub i hvi)).2.symm.trans (mem_filter.mp (hA_sub j hvj)).2)
  exact hfree (isContained_of_completeMultipartite_add_edge hH hχ hdisj
    (fun j => htW.trans_eq (hA_card j).symm) hA_comp ⟨i₀, x, hAi₀ ▸ hxA₀, y, hAi₀ ▸ hyA₀, hxy⟩)

private lemma degree_add_one_le_turan_step_of_lt {r n d : ℕ} {η : ℝ}
    (hr : 1 ≤ r) (hη_large : 2 < η * ((n + 1 : ℕ) : ℝ))
    (hd : (d : ℝ) < (1 - 1 / (r : ℝ) - η) * ((n + 1 : ℕ) : ℝ)) :
    d + 1 ≤ n - n / r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv_le : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
    (le_div_iff₀ hr_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n r)
  have hstep_ge : (1 - 1 / (r : ℝ)) * (n : ℝ) ≤ ((n - n / r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.div_le_self n r)]
    have hexp : (1 - 1 / (r : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (r : ℝ) := by ring
    linarith
  have h1r_nn : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
  have hlt_real : ((d + 1 : ℕ) : ℝ) < ((n - n / r : ℕ) : ℝ) := by
    push_cast at hd hη_large ⊢
    have hexp : (1 - 1 / (r : ℝ) - η) * ((n : ℝ) + 1) + 1 =
        (1 - 1 / (r : ℝ)) * (n : ℝ) + (2 - 1 / (r : ℝ) - η * ((n : ℝ) + 1)) := by ring
    linarith
  exact (Nat.cast_lt.mp hlt_real).le

private lemma surplus_eq_zero_of_free
    {W : Type*} {H : SimpleGraph W} {r M₁ : ℕ}
    (hr : 1 ≤ r) {η : ℝ} (hη_pos : 0 < η) (hη_M₁ : ⌈2 / η⌉₊ + 2 ≤ M₁)
    (hmin_col : ∀ {n : ℕ}, M₁ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.Free G →
      (∀ v : Fin n, (1 - 1 / (r : ℝ) - η) * (n : ℝ) ≤ (G.degree v : ℝ)) →
      G.Colorable r) :
    ∀ (k s : ℕ), M₁.choose 2 < s + k →
      ∀ (G : SimpleGraph (Fin (M₁ + k))) [DecidableRel G.Adj],
        H.Free G →
        #(turanGraph (M₁ + k) r).edgeFinset + s ≤ #G.edgeFinset →
        s = 0 := by
  intro k
  induction k with
  | zero =>
    intro s hs G _ _ hedges
    have hmax : #G.edgeFinset ≤ M₁.choose 2 := by
      simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
    omega
  | succ k ih =>
    intro s hs G _ hfree hedges
    let n : ℕ := M₁ + k
    change #(turanGraph (n + 1) r).edgeFinset + s ≤ #G.edgeFinset at hedges
    by_cases hdeg : ∀ v : Fin (n + 1),
        (1 - 1 / (r : ℝ) - η) * ((n + 1 : ℕ) : ℝ) ≤ (G.degree v : ℝ)
    · have hcol : G.Colorable r := hmin_col (by omega) G hfree hdeg
      have hcf : G.CliqueFree (r + 1) := hcol.cliqueFree (Nat.lt_succ_self r)
      have hle_turan : #G.edgeFinset ≤ #(turanGraph (n + 1) r).edgeFinset :=
        (isTuranMaximal_turanGraph (by omega : 0 < r)).2 hcf
      omega
    · classical
      push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have hη_large : 2 < η * ((n + 1 : ℕ) : ℝ) := by
        have hlt_n1 : (⌈2 / η⌉₊ : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show ⌈2 / η⌉₊ < n + 1 by omega)
        have hdiv_lt : 2 / η < ((n + 1 : ℕ) : ℝ) := (Nat.le_ceil (2 / η)).trans_lt hlt_n1
        rwa [div_lt_iff₀ hη_pos, mul_comm] at hdiv_lt
      have hdeg_step : G.degree v + 1 ≤ n - n / r :=
        degree_add_one_le_turan_step_of_lt hr hη_large hv
      have hcard_compl : Fintype.card ({v}ᶜ : Set (Fin (n + 1))) = n := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Fintype.card_ofFinset]
        have heq : univ.filter (fun x : Fin (n + 1) => ¬ x = v) = univ.erase v := by
          ext x; simp [and_comm]
        rw [heq, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      let φ : ({v}ᶜ : Set (Fin (n + 1))) ≃ Fin n := Fintype.equivFinOfCardEq hcard_compl
      let G' : SimpleGraph (Fin n) := (G.induce ({v}ᶜ : Set (Fin (n + 1)))).map φ.toEmbedding
      have hiso' : G.induce ({v}ᶜ : Set (Fin (n + 1))) ≃g G' :=
        Iso.map φ (G.induce ({v}ᶜ : Set (Fin (n + 1))))
      have hfree' : H.Free G' := fun hcont =>
        hfree ((hcont.trans ⟨hiso'.symm.toCopy⟩).trans ⟨Copy.induce G ({v}ᶜ : Set (Fin (n + 1)))⟩)
      have hcard_G' : #G'.edgeFinset = #G.edgeFinset - G.degree v := by
        rw [← hiso'.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton,
          card_edgeFinset_deleteIncidenceSet]
      have hdeg_le_edges : G.degree v ≤ #G.edgeFinset := by
        rw [← card_incidenceFinset_eq_degree]
        exact card_le_card (G.incidenceFinset_subset v)
      have hturan_succ := card_edgeFinset_turanGraph_succ_eq_add hr n
      have hedges' : #(turanGraph n r).edgeFinset + (s + 1) ≤ #G'.edgeFinset := by omega
      have hfalse := ih (s + 1) (by omega) G' hfree' hedges'
      omega

end TuranMatchingPortSimonovits

open TuranMatching.ColorCritical

theorem solution (W : Type) [Fintype W] (H : SimpleGraph W) (k : ℕ) (hk : 2 ≤ k)
    (hH : IsColorCritical H) (hχ : H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], H.Free G →
      #G.edgeFinset ≤ TuranMatching.Clique.turanNum N k := by
  obtain ⟨η, hη_pos, M₀, hmin⟩ :=
    TuranMatchingPortSimonovits.exists_colorable_of_minDegree hH hk hχ
  set M₁ : ℕ := max M₀ (⌈2 / η⌉₊ + 2)
  let N₀ : ℕ := M₁ + M₁.choose 2 + 1
  have hpeel := TuranMatchingPortSimonovits.surplus_eq_zero_of_free (H := H) (r := k) (M₁ := M₁)
    (by omega) hη_pos (le_max_right M₀ _) fun {n} hn G _ hfree hdeg =>
      hmin G (by rw [Fintype.card_fin]; exact (le_max_left M₀ (⌈2 / η⌉₊ + 2)).trans hn)
        hfree (by simpa [Fintype.card_fin] using hdeg)
  refine ⟨N₀, fun N hN G _ hfree => ?_⟩
  classical
  change #G.edgeFinset ≤ #(turanGraph N k).edgeFinset
  by_contra hgt
  push Not at hgt
  set d : ℕ := N - M₁
  have hN_eq : N = M₁ + d := by omega
  have hd_gt : M₁.choose 2 < d := by omega
  set s : ℕ := #G.edgeFinset - #(turanGraph N k).edgeFinset
  have hs_pos : 1 ≤ s := by omega
  let φ : Fin N ≃ Fin (M₁ + d) := finCongr hN_eq
  let G₀ : SimpleGraph (Fin (M₁ + d)) := G.map φ.toEmbedding
  have hiso₀ : G ≃g G₀ := Iso.map φ G
  have hfree₀ : H.Free G₀ := fun hcont => hfree (hcont.trans ⟨hiso₀.symm.toCopy⟩)
  have hedges₀ : #(turanGraph (M₁ + d) k).edgeFinset + s ≤ #G₀.edgeFinset := by
    rw [← hiso₀.card_edgeFinset_eq, ← hN_eq]; omega
  have hs0 := hpeel d s (by omega) G₀ hfree₀ hedges₀
  omega
