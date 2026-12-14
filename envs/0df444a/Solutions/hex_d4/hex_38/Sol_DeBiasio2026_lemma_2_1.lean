-- Prove2me | solution 1 for DeBiasio2026.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:30:24.862062+00:00
-- url     : https://prove2.me/submissions/083a275d-e53c-4bf9-97d7-a5ec41aa7b75

import Definitions.hex_c0.hex_df.Def_DeBiasio2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace DeBiasio2026

open Finset

section Lemma22

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed neighbourhood `N[v]`. -/
def cnb (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset V :=
  insert v (H.neighborFinset v)

theorem mem_cnb (H : SimpleGraph V) [DecidableRel H.Adj] (v w : V) :
    w ∈ cnb H v ↔ w = v ∨ H.Adj v w := by
  simp [cnb]

theorem card_cnb_le (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) (hk : 0 < k)
    (hΔ : H.maxDegree ≤ k - 1) (v : V) : (cnb H v).card ≤ k := by
  unfold cnb
  have h1 : v ∉ H.neighborFinset v := by simp
  rw [card_insert_of_notMem h1, SimpleGraph.card_neighborFinset_eq_degree]
  have := H.degree_le_maxDegree v
  omega

theorem card_closed_nbhd_le (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) (hk : 0 < k)
    (hΔ : H.maxDegree ≤ k - 1) (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : H.Adj x y) : (S.biUnion (cnb H)).card + 2 ≤ k * S.card := by
  have hne : x ≠ y := H.ne_of_adj hxy
  have hsub : S.biUnion (cnb H) ⊆
      ((S.erase x).biUnion (cnb H)) ∪ (((cnb H x).erase x).erase y) := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨s, hs, hws⟩ := hw
    rw [mem_union, mem_biUnion]
    by_cases hsx : s = x
    · subst hsx
      by_cases hwx : w = s
      · left
        refine ⟨y, mem_erase.2 ⟨hne.symm, hy⟩, ?_⟩
        rw [mem_cnb]
        right
        rw [hwx]
        exact hxy.symm
      · by_cases hwy : w = y
        · left
          refine ⟨y, mem_erase.2 ⟨hne.symm, hy⟩, ?_⟩
          rw [mem_cnb]
          left
          exact hwy
        · right
          exact mem_erase.2 ⟨hwy, mem_erase.2 ⟨hwx, hws⟩⟩
    · left
      exact ⟨s, mem_erase.2 ⟨hsx, hs⟩, hws⟩
  have hyx : y ∈ (cnb H x).erase x := mem_erase.2 ⟨hne.symm, (mem_cnb H x y).2 (Or.inr hxy)⟩
  have hc1 : (((cnb H x).erase x).erase y).card + 2 = (cnb H x).card := by
    rw [card_erase_of_mem hyx, card_erase_of_mem ((mem_cnb H x x).2 (Or.inl rfl))]
    have : 2 ≤ (cnb H x).card := by
      have h2 : ({x, y} : Finset V) ⊆ cnb H x := by
        intro w hw
        rw [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (mem_cnb H w w).2 (Or.inl rfl)
        · exact (mem_cnb H x w).2 (Or.inr hxy)
      have := card_le_card h2
      rw [card_pair hne] at this
      exact this
    omega
  have hsum : ((S.erase x).biUnion (cnb H)).card ≤ k * (S.erase x).card := by
    calc ((S.erase x).biUnion (cnb H)).card ≤ ∑ s ∈ S.erase x, (cnb H s).card :=
          card_biUnion_le
      _ ≤ ∑ _s ∈ S.erase x, k := sum_le_sum fun s _ => card_cnb_le H k hk hΔ s
      _ = k * (S.erase x).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hS : (S.erase x).card + 1 = S.card := card_erase_add_one hx
  have hx1 := card_cnb_le H k hk hΔ x
  have := card_le_card hsub
  have hu := card_union_le ((S.erase x).biUnion (cnb H)) (((cnb H x).erase x).erase y)
  nlinarith

/-- `S` is admissible for Lemma 2.2. -/
def Good (H : SimpleGraph V) [DecidableRel H.Adj] (A I₁ I₂ S : Finset V) : Prop :=
  H.IsIndepSet ((S ∩ A : Finset V) : Set V) ∧ H.IsIndepSet ((S ∩ Aᶜ : Finset V) : Set V) ∧
    (S ∩ A).card = I₁.card ∧ (S ∩ Aᶜ).card = I₂.card ∧
    ∀ v ∈ I₁ ∪ I₂, (∀ w ∈ I₁ ∪ I₂, ¬ H.Adj v w) → v ∈ S ∧ ∀ w ∈ S, ¬ H.Adj v w

/-- The isolated vertices of `H[S]`. -/
def isoSet (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) : Finset V :=
  S.filter (fun v => ∀ w ∈ S, ¬ H.Adj v w)

end Lemma22

section Lemma22b

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem card_swap_inter (S P : Finset V) (z w : V) (hz : z ∈ S) (hw : w ∉ S)
    (hzw : z ∈ P ↔ w ∈ P) : (insert w (S.erase z) ∩ P).card = (S ∩ P).card := by
  by_cases hwP : w ∈ P
  · rw [insert_inter_of_mem hwP, erase_inter, card_insert_of_notMem, card_erase_of_mem]
    · have : 0 < (S ∩ P).card := card_pos.2 ⟨z, mem_inter.2 ⟨hz, hzw.2 hwP⟩⟩
      omega
    · exact mem_inter.2 ⟨hz, hzw.2 hwP⟩
    · intro h
      exact hw (mem_inter.1 (mem_of_mem_erase h)).1
  · rw [insert_inter_of_notMem hwP, erase_inter, erase_eq_of_notMem]
    intro h
    exact hwP (hzw.1 (mem_inter.1 h).2)

omit [Fintype V] in
theorem indep_swap (H : SimpleGraph V) (S P : Finset V) (z w : V)
    (hS : H.IsIndepSet ((S ∩ P : Finset V) : Set V)) (hw : ∀ s ∈ S, ¬ H.Adj s w) :
    H.IsIndepSet ((insert w (S.erase z) ∩ P : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [coe_inter, coe_insert, coe_erase, Set.mem_inter_iff, Set.mem_insert_iff,
    Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ha hb
  rcases ha with ⟨ha | ⟨ha, -⟩, haP⟩ <;> rcases hb with ⟨hb | ⟨hb, -⟩, hbP⟩
  · exact absurd (ha.trans hb.symm) hab
  · subst ha
    exact fun h => hw b hb h.symm
  · subst hb
    exact hw a ha
  · exact hS (by simp [ha, haP]) (by simp [hb, hbP]) hab

theorem exchange (H : SimpleGraph V) [DecidableRel H.Adj] (A I₁ I₂ S : Finset V)
    (hS : Good H A I₁ I₂ S) (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : H.Adj x y) (w : V)
    (hw : w ∉ S.biUnion (cnb H)) :
    ∃ S', Good H A I₁ I₂ S' ∧ (isoSet H S).card < (isoSet H S').card := by
  obtain ⟨hA, hAc, hc1, hc2, hiso⟩ := hS
  have hwS : w ∉ S := fun h => hw (mem_biUnion.2 ⟨w, h, (mem_cnb H w w).2 (Or.inl rfl)⟩)
  have hwadj : ∀ s ∈ S, ¬ H.Adj s w := fun s hs h =>
    hw (mem_biUnion.2 ⟨s, hs, (mem_cnb H s w).2 (Or.inr h)⟩)
  -- `x` and `y` lie in different parts
  have hpart : ¬ (x ∈ A ↔ y ∈ A) := by
    intro h
    have hne : x ≠ y := H.ne_of_adj hxy
    by_cases hxA : x ∈ A
    · exact hA (by simp [hx, hxA]) (by simp [hy, h.1 hxA]) hne hxy
    · exact hAc (mem_coe.2 (mem_inter.2 ⟨hx, mem_compl.2 hxA⟩))
        (mem_coe.2 (mem_inter.2 ⟨hy, mem_compl.2 fun h' => hxA (h.2 h')⟩)) hne hxy
  -- the endpoint `z` in the same part as `w`, and its partner `z'`
  obtain ⟨z, z', hz, hz', hzz', hzw⟩ : ∃ z z', z ∈ S ∧ z' ∈ S ∧ H.Adj z z' ∧ (z ∈ A ↔ w ∈ A) := by
    by_cases h : x ∈ A ↔ w ∈ A
    · exact ⟨x, y, hx, hy, hxy, h⟩
    · refine ⟨y, x, hy, hx, hxy.symm, ?_⟩
      tauto
  have hzwc : z ∈ Aᶜ ↔ w ∈ Aᶜ := by simp only [mem_compl]; tauto
  refine ⟨insert w (S.erase z), ⟨indep_swap H S A z w hA hwadj,
    indep_swap H S Aᶜ z w hAc hwadj, ?_, ?_, ?_⟩, ?_⟩
  · rw [card_swap_inter S A z w hz hwS hzw, hc1]
  · rw [card_swap_inter S Aᶜ z w hz hwS hzwc, hc2]
  · intro v hv hvi
    obtain ⟨hvS, hvn⟩ := hiso v hv hvi
    have hvz : v ≠ z := by
      rintro rfl
      exact hvn z' hz' hzz'
    refine ⟨mem_insert_of_mem (mem_erase.2 ⟨hvz, hvS⟩), fun u hu => ?_⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact hwadj v hvS
    · exact hvn u (mem_of_mem_erase hu)
  · apply card_lt_card
    have hsub : isoSet H S ⊆ isoSet H (insert w (S.erase z)) := by
      intro v hv
      simp only [isoSet, mem_filter] at hv ⊢
      obtain ⟨hvS, hvn⟩ := hv
      have hvz : v ≠ z := by
        rintro rfl
        exact hvn z' hz' hzz'
      refine ⟨mem_insert_of_mem (mem_erase.2 ⟨hvz, hvS⟩), fun u hu => ?_⟩
      rcases mem_insert.1 hu with rfl | hu
      · exact hwadj v hvS
      · exact hvn u (mem_of_mem_erase hu)
    rw [ssubset_iff_of_subset hsub]
    refine ⟨w, ?_, ?_⟩
    · simp only [isoSet, mem_filter]
      refine ⟨mem_insert_self _ _, fun u hu => ?_⟩
      rcases mem_insert.1 hu with rfl | hu
      · exact H.irrefl
      · exact fun h => hwadj u (mem_of_mem_erase hu) h.symm
    · simp only [isoSet, mem_filter]
      exact fun h => hwS h.1

theorem lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (k : ℕ) (hk : 0 < k) (hΔ : H.maxDegree ≤ k - 1)
    (A I₁ I₂ : Finset V) (h₁ : I₁ ⊆ A) (h₂ : I₂ ⊆ Aᶜ)
    (hi₁ : H.IsIndepSet (I₁ : Set V)) (hi₂ : H.IsIndepSet (I₂ : Set V))
    (hV : k * (I₁.card + I₂.card) ≤ Fintype.card V + 1) :
    ∃ S : Finset V, H.IsIndepSet (S : Set V) ∧ (S ∩ A).card = I₁.card ∧
      (S ∩ Aᶜ).card = I₂.card ∧
      ∀ v ∈ I₁ ∪ I₂, (∀ w ∈ I₁ ∪ I₂, ¬ H.Adj v w) → v ∈ S := by
  classical
  have e1 : (I₁ ∪ I₂) ∩ A = I₁ := by
    ext v
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hA⟩
      · exact h
      · exact absurd hA (mem_compl.1 (h₂ h))
    · intro h
      exact ⟨Or.inl h, h₁ h⟩
  have e2 : (I₁ ∪ I₂) ∩ Aᶜ = I₂ := by
    ext v
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hA⟩
      · exact absurd (h₁ h) (mem_compl.1 hA)
      · exact h
    · intro h
      exact ⟨Or.inr h, h₂ h⟩
  have hgood0 : Good H A I₁ I₂ (I₁ ∪ I₂) := by
    refine ⟨by rw [e1]; exact hi₁, by rw [e2]; exact hi₂, by rw [e1], by rw [e2], ?_⟩
    intro v hv hvi
    exact ⟨hv, hvi⟩
  set C := (univ : Finset (Finset V)).filter (fun S => Good H A I₁ I₂ S) with hC
  have hCne : C.Nonempty := ⟨I₁ ∪ I₂, by simp [hC, hgood0]⟩
  obtain ⟨S, hSC, hSmax⟩ := exists_max_image C (fun S => (isoSet H S).card) hCne
  have hS : Good H A I₁ I₂ S := (mem_filter.1 hSC).2
  have hcardS : S.card = I₁.card + I₂.card := by
    rw [← hS.2.2.1, ← hS.2.2.2.1, ← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
  have hnoedge : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y := by
    intro x hx y hy hxy
    have hb := card_closed_nbhd_le H k hk hΔ S x y hx hy hxy
    rw [hcardS] at hb
    have hlt : (S.biUnion (cnb H)).card < (univ : Finset V).card := by
      rw [card_univ]
      omega
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨S', hS', hlt'⟩ := exchange H A I₁ I₂ S hS x y hx hy hxy w hw
    have := hSmax S' (by simp [hC, hS'])
    omega
  refine ⟨S, fun x hx y hy _ => hnoedge x hx y hy, hS.2.2.1, hS.2.2.2.1, ?_⟩
  intro v hv hvi
  exact (hS.2.2.2.2 v hv hvi).1

end Lemma22b

section Lemma21

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem cut_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cut G A B = ∑ a ∈ A, degIn G B a := by
  unfold cut degIn
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro a _
  rw [card_filter]

omit [Fintype V] [DecidableEq V] in
theorem cut_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cut G A B = cut G B A := by
  rw [cut_eq_sum, cut_eq_sum]
  unfold degIn
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  simp only [G.adj_comm]

omit [Fintype V] in
theorem degIn_union (G : SimpleGraph V) [DecidableRel G.Adj] (B C : Finset V)
    (h : Disjoint B C) (a : V) : degIn G (B ∪ C) a = degIn G B a + degIn G C a := by
  unfold degIn
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem degIn_add_compl (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (a : V) :
    degIn G P a + degIn G Pᶜ a = G.degree a := by
  rw [← degIn_union G P Pᶜ disjoint_compl_right, union_compl, ← G.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem degIn_indep (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (hU : G.IsIndepSet (U : Set V)) (u : V) (hu : u ∈ U) : degIn G U u = 0 := by
  unfold degIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx hadj
  exact hU (mem_coe.2 hu) (mem_coe.2 hx) (G.ne_of_adj hadj) hadj

theorem potential_compl (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V) :
    potential G m Aᶜ = potential G m A := by
  unfold potential
  rw [compl_compl, cut_comm]
  ring

/-- Inequality (1) of the paper: moving a nonempty proper independent subset `U` of a
maximizing part `P` whose vertices have at least `d` neighbours in `P`. -/
theorem move_ineq (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hcard : Fintype.card V = k * m) (hΔ : G.maxDegree ≤ k - 1) (hk : 0 < k)
    (P : Finset V)
    (hmax : ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → potential G m B ≤ potential G m P)
    (U : Finset V) (hUP : U ⊆ P) (hUne : U.Nonempty) (hUproper : U ≠ P)
    (hU : G.IsIndepSet (U : Set V)) (d : ℕ) (hd : ∀ u ∈ U, d ≤ degIn G P u) :
    (U.card : ℤ) ≤ 2 * ((P.card : ℤ) - m * d) - m := by
  set D := P \ U with hD
  have hDne : D.Nonempty := by
    rw [hD, sdiff_nonempty]
    intro h
    exact hUproper (subset_antisymm hUP h)
  have hDc : Dᶜ = Pᶜ ∪ U := by
    rw [hD, sdiff_eq_inter_compl, compl_inter, compl_compl]
  have hDcne : Dᶜ.Nonempty := by
    rw [hDc]
    obtain ⟨u, hu⟩ := hUne
    exact ⟨u, mem_union_right _ hu⟩
  have hΦ := hmax D hDne hDcne
  -- the cut after the move
  have hdisj : Disjoint Pᶜ U := by
    rw [disjoint_comm]
    exact disjoint_of_subset_left hUP disjoint_compl_right
  have hcutD : (cut G D Dᶜ : ℤ) =
      ∑ a ∈ D, (degIn G Pᶜ a : ℤ) + ∑ u ∈ U, (degIn G P u : ℤ) := by
    rw [hDc, cut_eq_sum]
    simp only [degIn_union G Pᶜ U hdisj]
    push_cast
    rw [sum_add_distrib]
    congr 1
    have h1 : ∑ a ∈ D, (degIn G U a : ℤ) = (cut G D U : ℤ) := by
      rw [cut_eq_sum]; push_cast; rfl
    rw [h1, cut_comm, cut_eq_sum]
    push_cast
    apply sum_congr rfl
    intro u hu
    have hPU : P = D ∪ U := by rw [hD, sdiff_union_of_subset hUP]
    have hdj : Disjoint D U := by rw [hD]; exact sdiff_disjoint
    rw [hPU, degIn_union G D U hdj, degIn_indep G U hU u hu]
    simp
  have hcutP : (cut G P Pᶜ : ℤ) =
      ∑ a ∈ D, (degIn G Pᶜ a : ℤ) + ∑ u ∈ U, (degIn G Pᶜ u : ℤ) := by
    rw [cut_eq_sum]
    push_cast
    rw [hD, sum_sdiff hUP]
  have hdeg : ∀ u ∈ U, (degIn G Pᶜ u : ℤ) ≤ (k : ℤ) - 1 - degIn G P u := by
    intro u _
    have h1 := degIn_add_compl G P u
    have h2 := G.degree_le_maxDegree u
    have : G.degree u + 1 ≤ k := by omega
    omega
  have hgain : (U.card : ℤ) * (2 * d - k + 1) ≤ (cut G D Dᶜ : ℤ) - cut G P Pᶜ := by
    rw [hcutD, hcutP]
    have : ∑ u ∈ U, (2 * (d : ℤ) - k + 1) ≤
        ∑ u ∈ U, ((degIn G P u : ℤ) - degIn G Pᶜ u) := by
      apply sum_le_sum
      intro u hu
      have := hdeg u hu
      have := hd u hu
      omega
    rw [sum_const, nsmul_eq_mul] at this
    rw [sum_sub_distrib] at this
    linarith
  -- part sizes
  have hDcard : (D.card : ℤ) = P.card - U.card := by
    rw [hD, card_sdiff_of_subset hUP]
    push_cast [card_le_card hUP]
    ring
  have hDccard : (Dᶜ.card : ℤ) = (k * m : ℕ) - P.card + U.card := by
    rw [hDc, card_union_of_disjoint hdisj, card_compl, hcard]
    have := card_le_univ P
    rw [hcard] at this
    push_cast [this]
    ring
  have hPccard : (Pᶜ.card : ℤ) = (k * m : ℕ) - P.card := by
    rw [card_compl, hcard]
    have := card_le_univ P
    rw [hcard] at this
    push_cast [this]
    ring
  unfold potential at hΦ
  rw [hDcard, hDccard, hPccard] at hΦ
  have hu0 : (0 : ℤ) < U.card := by exact_mod_cast hUne.card_pos
  push_cast at hΦ
  have key : (U.card : ℤ) * ((m : ℤ) * (2 * d - k + 1)) ≤
      (U.card : ℤ) * (2 * P.card - k * m - U.card) := by
    nlinarith
  have := le_of_mul_le_mul_left key hu0
  linarith

end Lemma21

section Lemma21b

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem indep_singleton (G : SimpleGraph V) (v : V) : G.IsIndepSet (({v} : Finset V) : Set V) := by
  rw [coe_singleton]
  exact Set.pairwise_singleton _ _

theorem lemma_2_1_core (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ) (hk : 2 ≤ k)
    (hm : 2 ≤ m) (hcard : Fintype.card V = k * m) (hΔ : G.maxDegree ≤ k - 1)
    (P : Finset V) (hP : P.Nonempty)
    (hmax : ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → potential G m B ≤ potential G m P) :
    ((∀ v ∈ P, degIn G P v ≤ P.card / m) ∧
      (2 ≤ P.card → 2 * (P.card % m) ≤ m → ∀ v ∈ P, degIn G P v + 1 ≤ P.card / m)) ∧
    ∀ U ⊆ P, G.IsIndepSet (U : Set V) → (∀ u ∈ U, degIn G P u = P.card / m) →
      U.card ≤ P.card % m := by
  have hk0 : 0 < k := by omega
  have hdm := Nat.div_add_mod P.card m
  have hrm := Nat.mod_lt P.card (show 0 < m by omega)
  set q := P.card / m with hq
  set r := P.card % m with hr
  have hpz : (P.card : ℤ) = m * q + r := by exact_mod_cast hdm.symm
  have hrz : (r : ℤ) + 1 ≤ m := by exact_mod_cast hrm
  -- singletons are proper subsets when `|P| ≥ 2`
  have hsingle : ∀ v ∈ P, 2 ≤ P.card → ({v} : Finset V) ≠ P := by
    intro v _ h2 h
    rw [← h, card_singleton] at h2
    omega
  refine ⟨⟨fun v hv => ?_, fun h2 hr2 v hv => ?_⟩, fun U hUP hU hdeg => ?_⟩
  · by_cases h2 : 2 ≤ P.card
    · have h1 := move_ineq G k m hcard hΔ hk0 P hmax {v} (singleton_subset_iff.2 hv)
        (singleton_nonempty v) (hsingle v hv h2) (indep_singleton G v) (degIn G P v)
        (fun u hu => by rw [mem_singleton.1 hu])
      rw [card_singleton] at h1
      by_contra hlt
      have hge : q + 1 ≤ degIn G P v := by omega
      have hmul : (m : ℤ) * (q + 1) ≤ m * (degIn G P v) := by
        have := Nat.mul_le_mul_left m hge
        exact_mod_cast this
      push_cast at h1
      nlinarith
    · have hP1 : P.card = 1 := by
        have := hP.card_pos
        omega
      obtain ⟨a, ha⟩ := card_eq_one.1 hP1
      have hva : v = a := by rw [ha] at hv; exact mem_singleton.1 hv
      have : degIn G P v = 0 := by
        rw [ha, hva]
        exact degIn_indep G {a} (indep_singleton G a) a (mem_singleton_self a)
      rw [this]
      exact Nat.zero_le _
  · by_contra hlt
    have hge : q ≤ degIn G P v := by omega
    have h1 := move_ineq G k m hcard hΔ hk0 P hmax {v} (singleton_subset_iff.2 hv)
      (singleton_nonempty v) (hsingle v hv h2) (indep_singleton G v) q
      (fun u hu => by rw [mem_singleton.1 hu]; exact hge)
    rw [card_singleton] at h1
    have hr2z : 2 * (r : ℤ) ≤ m := by exact_mod_cast hr2
    push_cast at h1
    linarith
  · by_cases hUe : U = ∅
    · rw [hUe, card_empty]
      exact Nat.zero_le _
    by_cases hUP' : U = P
    · subst hUP'
      obtain ⟨a, ha⟩ := hP
      have h0 := degIn_indep G U hU a ha
      rw [hdeg a ha] at h0
      have : U.card = r := by
        have : m * q = 0 := by rw [h0, mul_zero]
        omega
      omega
    · have h1 := move_ineq G k m hcard hΔ hk0 P hmax U hUP (nonempty_iff_ne_empty.2 hUe) hUP' hU q
        (fun u hu => (hdeg u hu).ge)
      have : (U.card : ℤ) ≤ r := by linarith
      exact_mod_cast this

theorem lemma_2_1_arch {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hcard : Fintype.card V = k * m) (hΔ : G.maxDegree ≤ k - 1)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hmax : ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → potential G m B ≤ potential G m A)
    (P : Finset V) (hP : P = A ∨ P = Aᶜ) :
    ((∀ v ∈ P, degIn G P v ≤ P.card / m) ∧
      (2 ≤ P.card → 2 * (P.card % m) ≤ m → ∀ v ∈ P, degIn G P v + 1 ≤ P.card / m)) ∧
    ∀ U ⊆ P, G.IsIndepSet (U : Set V) → (∀ u ∈ U, degIn G P u = P.card / m) →
      U.card ≤ P.card % m := by
  rcases hP with rfl | rfl
  · exact lemma_2_1_core G k m hk hm hcard hΔ P hA hmax
  · refine lemma_2_1_core G k m hk hm hcard hΔ Aᶜ hAc ?_
    intro B hB hBc
    rw [potential_compl]
    exact hmax B hB hBc

end Lemma21b

section Glue

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subgraph induced on the finset `s`, as a graph on the subtype of `s`. -/
def sub (G : SimpleGraph V) (s : Finset V) : SimpleGraph {x // x ∈ s} :=
  G.comap Subtype.val

instance sub_decRel (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    DecidableRel (sub G s).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.1 v.1))

omit [Fintype V] [DecidableEq V] in
theorem sub_adj (G : SimpleGraph V) (s : Finset V) (u v : {x // x ∈ s}) :
    (sub G s).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem sub_degree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : {x // x ∈ s}) :
    (sub G s).degree v = degIn G s v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  unfold degIn
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hadj⟩
    exact ⟨⟨x, hx⟩, hadj, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem sub_maxDegree_le (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (q : ℕ)
    (h : ∀ v ∈ s, degIn G s v + 1 ≤ q) : (sub G s).maxDegree ≤ q - 1 := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  rw [sub_degree]
  have := h v.1 v.2
  omega

omit [DecidableEq V] in
theorem card_class_map (s : Finset V) (c1 : {x // x ∈ s} → ℕ) (c : V → ℕ) (i j : ℕ)
    (h : ∀ v, c v = i ↔ ∃ hv : v ∈ s, c1 ⟨v, hv⟩ = j) :
    (univ.filter (fun v => c v = i)).card = (univ.filter (fun x => c1 x = j)).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.subtype_apply, h]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨⟨v, hv⟩, hc, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩

/-- Gluing colorings of two parts and an extra independent class. -/
theorem combine (G : SimpleGraph V) [DecidableRel G.Adj] (m k₁ k₂ s : ℕ) (hs : s ≤ 1)
    (X Y S : Finset V) (hXY : Disjoint X Y) (hXS : Disjoint X S) (hYS : Disjoint Y S)
    (hcov : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ S) (hSind : G.IsIndepSet (S : Set V))
    (hScard : S.card = s * m)
    (c₁ : {x // x ∈ X} → ℕ) (hc₁ : ∀ x, c₁ x < k₁) (hp₁ : ∀ u v, (sub G X).Adj u v → c₁ u ≠ c₁ v)
    (hm₁ : ∀ i < k₁, (univ.filter (fun x => c₁ x = i)).card = m)
    (c₂ : {x // x ∈ Y} → ℕ) (hc₂ : ∀ x, c₂ x < k₂) (hp₂ : ∀ u v, (sub G Y).Adj u v → c₂ u ≠ c₂ v)
    (hm₂ : ∀ i < k₂, (univ.filter (fun x => c₂ x = i)).card = m) :
    ∃ c : V → ℕ, (∀ v, c v < k₁ + k₂ + s) ∧ (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ i < k₁ + k₂ + s, (univ.filter (fun v => c v = i)).card = m := by
  let c : V → ℕ := fun v =>
    if h : v ∈ X then c₁ ⟨v, h⟩ else if h' : v ∈ Y then k₁ + c₂ ⟨v, h'⟩ else k₁ + k₂
  have hnotXY : ∀ v, v ∈ S → v ∉ X ∧ v ∉ Y := fun v hv =>
    ⟨fun h => disjoint_left.1 hXS h hv, fun h => disjoint_left.1 hYS h hv⟩
  have hYnX : ∀ v, v ∈ Y → v ∉ X := fun v hv h => disjoint_left.1 hXY h hv
  have cX : ∀ v (h : v ∈ X), c v = c₁ ⟨v, h⟩ := fun v h => by simp [c, h]
  have cY : ∀ v (h : v ∈ Y), c v = k₁ + c₂ ⟨v, h⟩ := fun v h => by simp [c, h, hYnX v h]
  have cS : ∀ v, v ∈ S → c v = k₁ + k₂ := fun v h => by
    simp [c, (hnotXY v h).1, (hnotXY v h).2]
  have hSpos : ∀ v, v ∈ S → s = 1 := by
    intro v hv
    have hpos : 0 < S.card := card_pos.2 ⟨v, hv⟩
    rw [hScard] at hpos
    have : s ≠ 0 := by
      rintro rfl
      simp at hpos
    omega
  refine ⟨c, fun v => ?_, fun u v huv => ?_, fun i hi => ?_⟩
  · rcases hcov v with h | h | h
    · rw [cX v h]; have := hc₁ ⟨v, h⟩; omega
    · rw [cY v h]; have := hc₂ ⟨v, h⟩; omega
    · rw [cS v h]; have := hSpos v h; omega
  · rcases hcov u with hu | hu | hu <;> rcases hcov v with hv | hv | hv
    · rw [cX u hu, cX v hv]; exact hp₁ ⟨u, hu⟩ ⟨v, hv⟩ huv
    · rw [cX u hu, cY v hv]; have := hc₁ ⟨u, hu⟩; omega
    · rw [cX u hu, cS v hv]; have := hc₁ ⟨u, hu⟩; omega
    · rw [cY u hu, cX v hv]; have := hc₁ ⟨v, hv⟩; omega
    · rw [cY u hu, cY v hv]
      have := hp₂ ⟨u, hu⟩ ⟨v, hv⟩ huv
      omega
    · rw [cY u hu, cS v hv]; have := hc₂ ⟨u, hu⟩; omega
    · rw [cS u hu, cX v hv]; have := hc₁ ⟨v, hv⟩; omega
    · rw [cS u hu, cY v hv]; have := hc₂ ⟨v, hv⟩; omega
    · exact absurd huv (hSind (mem_coe.2 hu) (mem_coe.2 hv) (G.ne_of_adj huv))
  · rcases Nat.lt_or_ge i k₁ with h1 | h1
    · rw [card_class_map X c₁ c i i]
      · exact hm₁ i h1
      intro v
      constructor
      · intro hv
        rcases hcov v with h | h | h
        · exact ⟨h, by rw [← cX v h]; exact hv⟩
        · rw [cY v h] at hv; omega
        · rw [cS v h] at hv; omega
      · rintro ⟨h, hv⟩
        rw [cX v h]; exact hv
    rcases Nat.lt_or_ge i (k₁ + k₂) with h2 | h2
    · rw [card_class_map Y c₂ c i (i - k₁)]
      · exact hm₂ (i - k₁) (by omega)
      intro v
      constructor
      · intro hv
        rcases hcov v with h | h | h
        · rw [cX v h] at hv; have := hc₁ ⟨v, h⟩; omega
        · exact ⟨h, by rw [cY v h] at hv; omega⟩
        · rw [cS v h] at hv; omega
      · rintro ⟨h, hv⟩
        rw [cY v h]; omega
    · have hi' : i = k₁ + k₂ := by omega
      have hs1 : s = 1 := by omega
      have : univ.filter (fun v => c v = i) = S := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hv
          rcases hcov v with h | h | h
          · rw [cX v h] at hv; have := hc₁ ⟨v, h⟩; omega
          · rw [cY v h] at hv; have := hc₂ ⟨v, h⟩; omega
          · exact h
        · intro h
          rw [cS v h]; exact hi'.symm
      rw [this, hScard, hs1, one_mul]

end Glue

section Greedy

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem indep_insert' (G : SimpleGraph V) (T : Finset V) (v : V)
    (hT : G.IsIndepSet (T : Set V)) (hv : ∀ t ∈ T, ¬ G.Adj v t) :
    G.IsIndepSet ((insert v T : Finset V) : Set V) := by
  intro x hx y hy hxy
  rw [coe_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact hv y hy
  · intro h
    exact hv x hx h.symm
  · exact hT hx hy hxy

omit [Fintype V] in
/-- Greedy extension of an independent set inside a finset of bounded inner degree. -/
theorem greedy_extend (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (d r : ℕ)
    (hdeg : ∀ v ∈ W, degIn G W v ≤ d) (hW : (d + 1) * r ≤ W.card) :
    ∀ n : ℕ, ∀ T : Finset V, T.card + n = r → T ⊆ W → G.IsIndepSet (T : Set V) →
      ∃ I : Finset V, T ⊆ I ∧ I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧ I.card = r := by
  intro n
  induction n with
  | zero =>
    intro T hTn hTW hT
    exact ⟨T, Subset.rfl, hTW, hT, by omega⟩
  | succ n ih =>
    intro T hTn hTW hT
    let N := T.biUnion (fun t => insert t (W.filter (G.Adj t)))
    have hN : N.card < W.card := by
      have h1 : N.card ≤ ∑ t ∈ T, (insert t (W.filter (G.Adj t))).card := card_biUnion_le
      have h2 : ∑ t ∈ T, (insert t (W.filter (G.Adj t))).card ≤ T.card * (d + 1) := by
        have := sum_le_card_nsmul T (fun t => (insert t (W.filter (G.Adj t))).card) (d + 1)
          (fun t ht => by
            refine (card_insert_le _ _).trans ?_
            have := hdeg t (hTW ht)
            unfold degIn at this
            omega)
        simpa using this
      have h3 : T.card * (d + 1) < (d + 1) * r := by
        rw [mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos d)
      omega
    obtain ⟨w, hwW, hwN⟩ := exists_mem_notMem_of_card_lt_card hN
    have hwT : w ∉ T := fun h => hwN (mem_biUnion.2 ⟨w, h, mem_insert_self _ _⟩)
    have hwadj : ∀ t ∈ T, ¬ G.Adj w t := by
      intro t ht hadj
      exact hwN (mem_biUnion.2 ⟨t, ht, mem_insert_of_mem
        (mem_filter.2 ⟨hwW, hadj.symm⟩)⟩)
    obtain ⟨I, hTI, hIW, hI, hIc⟩ := ih (insert w T)
      (by rw [card_insert_of_notMem hwT]; omega)
      (insert_subset hwW hTW) (indep_insert' G T w hT hwadj)
    exact ⟨I, (subset_insert _ _).trans hTI, hIW, hI, hIc⟩

omit [Fintype V] in
theorem greedy (G : SimpleGraph V) [DecidableRel G.Adj] (W T : Finset V) (d r : ℕ)
    (hTW : T ⊆ W) (hT : G.IsIndepSet (T : Set V)) (hTr : T.card ≤ r)
    (hdeg : ∀ v ∈ W, degIn G W v ≤ d) (hW : (d + 1) * r ≤ W.card) :
    ∃ I : Finset V, T ⊆ I ∧ I ⊆ W ∧ G.IsIndepSet (I : Set V) ∧ I.card = r :=
  greedy_extend G W d r hdeg hW (r - T.card) T (by omega) hTW hT

omit [Fintype V] [DecidableEq V] in
theorem degIn_mono (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (h : A ⊆ B) (v : V) :
    degIn G A v ≤ degIn G B v :=
  card_le_card (filter_subset_filter _ h)

end Greedy

section CaseB

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `s` splits into `j` independent classes of size `m` (as a coloring of the induced graph). -/
def Splittable (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (s : Finset V) (j : ℕ) : Prop :=
  ∃ c : {x // x ∈ s} → ℕ, (∀ x, c x < j) ∧ (∀ u v, (sub G s).Adj u v → c u ≠ c v) ∧
    ∀ i < j, (univ.filter (fun x => c x = i)).card = m

/-- The case `r₁ + r₂ = m` of the proof of Theorem 1.1 (parts labelled so that `r₁ ≤ r₂`). -/
theorem caseB (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ) (hk : 0 < k)
    (hcard : Fintype.card V = k * m) (hΔ : G.maxDegree ≤ k - 1)
    (IHs : ∀ j < k, ∀ s : Finset V, s.card = j * m → (∀ v ∈ s, degIn G s v + 1 ≤ j) →
      Splittable G m s j)
    (P : Finset V) (k₁ k₂ r₁ r₂ : ℕ) (hm : 2 ≤ m) (hP1 : P.card = m * k₁ + r₁)
    (hP2 : Pᶜ.card = m * k₂ + r₂) (hr : r₁ + r₂ = m) (hr12 : r₁ ≤ r₂) (hk12 : k₁ + k₂ + 1 = k)
    (hA1 : 2 ≤ P.card → 2 * r₁ ≤ m → ∀ v ∈ P, degIn G P v + 1 ≤ k₁)
    (hA0 : ∀ v ∈ P, degIn G P v ≤ k₁)
    (hB1 : ∀ v ∈ Pᶜ, degIn G Pᶜ v ≤ k₂)
    (hB2 : ∀ U ⊆ Pᶜ, G.IsIndepSet (U : Set V) → (∀ u ∈ U, degIn G Pᶜ u = k₂) → U.card ≤ r₂) :
    ∃ c : V → ℕ, (∀ v, c v < k) ∧ (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ i < k, (univ.filter (fun v => c v = i)).card = m := by
  classical
  -- a maximal independent set `T` among the vertices of degree `k₂` in `G[Pᶜ]`
  set D2 := Pᶜ.filter (fun v => degIn G Pᶜ v = k₂) with hD2
  obtain ⟨T, hTmem, hTmax⟩ := exists_max_image
    (D2.powerset.filter (fun T : Finset V => G.IsIndepSet (T : Set V))) Finset.card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hTD, hT⟩ := mem_filter.1 hTmem
  have hTD' : T ⊆ D2 := mem_powerset.1 hTD
  have hTP : T ⊆ Pᶜ := hTD'.trans (filter_subset _ _)
  have hTdeg : ∀ t ∈ T, degIn G Pᶜ t = k₂ := fun t ht => (mem_filter.1 (hTD' ht)).2
  have hTdom : ∀ v ∈ D2, v ∉ T → ∃ t ∈ T, G.Adj v t := by
    intro v hv hvT
    by_contra hcon
    push Not at hcon
    have hmem : insert v T ∈ D2.powerset.filter (fun T : Finset V => G.IsIndepSet (T : Set V)) :=
      mem_filter.2 ⟨mem_powerset.2 (insert_subset hv hTD'), indep_insert' G T v hT hcon⟩
    have := hTmax _ hmem
    rw [card_insert_of_notMem hvT] at this
    omega
  have hTr : T.card ≤ r₂ := hB2 T hTP hT hTdeg
  -- extend `T` to `I₂` of size `r₂` inside `Pᶜ`
  obtain ⟨I₂, hTI₂, hI₂P, hI₂, hI₂c⟩ := greedy G Pᶜ T k₂ r₂ hTP hT hTr hB1 (by
    rw [hP2]
    have : k₂ * r₂ ≤ k₂ * m := Nat.mul_le_mul_left _ (by omega)
    nlinarith)
  -- choose `I₁` of size `r₁` in `P \ N(T)`
  set W1 := P.filter (fun v => ∀ t ∈ T, ¬ G.Adj t v) with hW1
  have hW1P : W1 ⊆ P := filter_subset _ _
  have hdegT : ∀ t ∈ T, degIn G P t ≤ k₁ := by
    intro t ht
    have h1 := degIn_add_compl G P t
    have h2 := G.degree_le_maxDegree t
    have h3 := hTdeg t ht
    omega
  have hW1card : (k₁ + 1) * r₁ ≤ W1.card := by
    have hsub : P \ W1 ⊆ T.biUnion (fun t => P.filter (G.Adj t)) := by
      intro v hv
      obtain ⟨hvP, hvW⟩ := mem_sdiff.1 hv
      have : ¬ ∀ t ∈ T, ¬ G.Adj t v := fun h => hvW (mem_filter.2 ⟨hvP, h⟩)
      push Not at this
      obtain ⟨t, ht, hadj⟩ := this
      exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hvP, hadj⟩⟩
    have hb : (T.biUnion (fun t => P.filter (G.Adj t))).card ≤ T.card * k₁ := by
      refine card_biUnion_le.trans ?_
      have := sum_le_card_nsmul T (fun t => (P.filter (G.Adj t)).card) k₁ hdegT
      simpa using this
    have h1 := card_le_card_sdiff_add_card (s := P) (t := W1)
    have h2 := card_le_card hsub
    have h3 : T.card * k₁ + r₁ * k₁ ≤ m * k₁ := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hW1deg : ∀ v ∈ W1, degIn G W1 v ≤ k₁ :=
    fun v hv => (degIn_mono G W1 P hW1P v).trans (hA0 v (hW1P hv))
  obtain ⟨I₁, -, hI₁W, hI₁, hI₁c⟩ := greedy G W1 ∅ k₁ r₁ (empty_subset _)
    (by simp) (by simp) hW1deg hW1card
  -- Lemma 2.2
  obtain ⟨S, hS, hSP, hSPc, hSiso⟩ := lemma_2_2 G k hk hΔ P I₁ I₂ (hI₁W.trans hW1P) hI₂P hI₁ hI₂
    (by rw [hI₁c, hI₂c, hr, hcard]; omega)
  have hTS : T ⊆ S := by
    intro t ht
    apply hSiso t (mem_union_right _ (hTI₂ ht))
    intro w hw
    rcases mem_union.1 hw with hw | hw
    · exact (mem_filter.1 (hI₁W hw)).2 t ht
    · by_cases htw : t = w
      · subst htw
        exact G.irrefl
      · exact hI₂ (mem_coe.2 (hTI₂ ht)) (mem_coe.2 hw) htw
  -- the two remaining parts
  set X := P \ S with hX
  set Y := Pᶜ \ S with hY
  have hXc : X.card = k₁ * m := by
    have := card_sdiff_add_card_inter P S
    rw [inter_comm, hSP, hI₁c, hP1] at this
    rw [hX]
    nlinarith
  have hYc : Y.card = k₂ * m := by
    have := card_sdiff_add_card_inter Pᶜ S
    rw [inter_comm, hSPc, hI₂c, hP2] at this
    rw [hY]
    nlinarith
  have hXdeg : ∀ v ∈ X, degIn G X v + 1 ≤ k₁ := by
    intro v hv
    have hk1 : 1 ≤ k₁ := by
      rcases Nat.eq_zero_or_pos k₁ with h | h
      · have : X.card = 0 := by rw [hXc, h, zero_mul]
        rw [card_eq_zero] at this
        rw [this] at hv
        exact absurd hv (notMem_empty _)
      · exact h
    have hvP : v ∈ P := (mem_sdiff.1 hv).1
    have h2 : 2 ≤ P.card := by
      rw [hP1]
      have : m * 1 ≤ m * k₁ := Nat.mul_le_mul_left _ hk1
      omega
    have := hA1 h2 (by omega) v hvP
    have := degIn_mono G X P sdiff_subset v
    omega
  have hYdeg : ∀ v ∈ Y, degIn G Y v + 1 ≤ k₂ := by
    intro v hv
    obtain ⟨hvP, hvS⟩ := mem_sdiff.1 hv
    have hle := hB1 v hvP
    have hmono := degIn_mono G Y Pᶜ sdiff_subset v
    by_cases heq : degIn G Pᶜ v = k₂
    · have hvD : v ∈ D2 := mem_filter.2 ⟨hvP, heq⟩
      obtain ⟨t, ht, hadj⟩ := hTdom v hvD (fun h => hvS (hTS h))
      have htN : t ∈ Pᶜ.filter (G.Adj v) := mem_filter.2 ⟨hTP ht, hadj⟩
      have hsub : Y.filter (G.Adj v) ⊆ (Pᶜ.filter (G.Adj v)).erase t := by
        intro w hw
        obtain ⟨hwY, hwa⟩ := mem_filter.1 hw
        refine mem_erase.2 ⟨?_, mem_filter.2 ⟨(mem_sdiff.1 hwY).1, hwa⟩⟩
        rintro rfl
        exact (mem_sdiff.1 hwY).2 (hTS ht)
      have h1 := card_le_card hsub
      rw [card_erase_of_mem htN] at h1
      have h2 : 1 ≤ (Pᶜ.filter (G.Adj v)).card := card_pos.2 ⟨t, htN⟩
      unfold degIn at heq ⊢
      omega
    · omega
  obtain ⟨c₁, hc₁, hp₁, hm₁⟩ := IHs k₁ (by omega) X hXc hXdeg
  obtain ⟨c₂, hc₂, hp₂, hm₂⟩ := IHs k₂ (by omega) Y hYc hYdeg
  have hScard : S.card = 1 * m := by
    have := card_sdiff_add_card_inter S P
    rw [sdiff_eq_inter_compl, hSPc, hSP, hI₁c, hI₂c] at this
    omega
  have hcov : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ S := by
    intro v
    by_cases hvS : v ∈ S
    · exact Or.inr (Or.inr hvS)
    · by_cases hvP : v ∈ P
      · exact Or.inl (mem_sdiff.2 ⟨hvP, hvS⟩)
      · exact Or.inr (Or.inl (mem_sdiff.2 ⟨mem_compl.2 hvP, hvS⟩))
  have hXY : Disjoint X Y := by
    rw [disjoint_left]
    intro v hvX hvY
    exact (mem_compl.1 (mem_sdiff.1 hvY).1) (mem_sdiff.1 hvX).1
  obtain ⟨c, hc, hcp, hcm⟩ := combine G m k₁ k₂ 1 le_rfl X Y S hXY sdiff_disjoint sdiff_disjoint
    hcov hS hScard c₁ hc₁ hp₁ hm₁ c₂ hc₂ hp₂ hm₂
  refine ⟨c, fun v => ?_, hcp, fun i hi => hcm i (by omega)⟩
  have := hc v
  omega

end CaseB

section MainInduction

universe u

/-- Theorem 1.1 in the exact form `|V| = k m`, with colors as natural numbers below `k`. -/
theorem exact_nat (k : ℕ) : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ), 0 < k → Fintype.card V = k * m → G.maxDegree ≤ k - 1 →
    ∃ c : V → ℕ, (∀ v, c v < k) ∧ (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ i < k, (univ.filter (fun v => c v = i)).card = m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V _ _ G _ m hk hcard hΔ
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by rw [hcard, mul_zero])
      refine ⟨fun _ => 0, fun _ => hk, fun u => isEmptyElim u, fun i _ => ?_⟩
      rw [univ_eq_empty]
      rfl
    · let e := Fintype.equivFin V
      have hck : Fintype.card V = k := by rw [hcard, mul_one]
      refine ⟨fun v => (e v : ℕ), fun v => ?_, fun u v huv h => ?_, fun i hi => ?_⟩
      · show ((e v : Fin (Fintype.card V)) : ℕ) < k
        have := (e v).2
        omega
      · exact G.ne_of_adj huv (e.injective (Fin.ext h))
      · rw [card_eq_one]
        refine ⟨e.symm ⟨i, by omega⟩, ?_⟩
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          apply e.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext h
        · rintro rfl
          simp
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨fun _ => 0, fun _ => Nat.one_pos, fun u v huv => ?_, fun i hi => ?_⟩
    · exfalso
      have h1 := G.degree_le_maxDegree u
      have h2 : 0 < G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact card_pos.2 ⟨v, (G.mem_neighborFinset u v).2 huv⟩
      omega
    · have : i = 0 := by omega
      subst this
      simp [hcard]
  -- the induction hypothesis on finsets of `V`
  have IHs : ∀ j < k, ∀ s : Finset V, s.card = j * m → (∀ v ∈ s, degIn G s v + 1 ≤ j) →
      Splittable G m s j := by
    intro j hj s hs hdeg
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have : s = ∅ := by rw [← card_eq_zero, hs, zero_mul]
      subst this
      exact ⟨fun _ => 0, fun x => absurd x.2 (notMem_empty _),
        fun u _ _ => absurd u.2 (notMem_empty _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · exact ih j hj (sub G s) m hpos (by rw [Fintype.card_coe, hs])
        (sub_maxDegree_le G s j hdeg)
  -- a maximizing bipartition
  obtain ⟨v0, w0, hvw⟩ : ∃ v w : V, v ≠ w := by
    by_contra h
    push Not at h
    have h1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 h
    have h2 : 2 * 2 ≤ k * m := Nat.mul_le_mul hk2 hm
    omega
  obtain ⟨A, hAmem, hAmax⟩ := exists_max_image
    (univ.powerset.filter (fun B : Finset V => B.Nonempty ∧ Bᶜ.Nonempty)) (potential G m)
    ⟨{v0}, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), singleton_nonempty _,
      ⟨w0, by simp [Ne.symm hvw]⟩⟩⟩
  obtain ⟨-, hA, hAc⟩ := mem_filter.1 hAmem
  have hmax : ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → potential G m B ≤ potential G m A :=
    fun B hB hBc => hAmax B (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hB, hBc⟩)
  have L1 := lemma_2_1_arch G k m hk2 hm hcard hΔ A hA hAc hmax A (Or.inl rfl)
  have L2 := lemma_2_1_arch G k m hk2 hm hcard hΔ A hA hAc hmax Aᶜ (Or.inr rfl)
  have e1 : A.card = m * (A.card / m) + A.card % m := (Nat.div_add_mod _ _).symm
  have e2 : Aᶜ.card = m * (Aᶜ.card / m) + Aᶜ.card % m := (Nat.div_add_mod _ _).symm
  have hr1 : A.card % m < m := Nat.mod_lt _ (by omega)
  have hr2 : Aᶜ.card % m < m := Nat.mod_lt _ (by omega)
  have hsum := card_add_card_compl A
  generalize A.card / m = k₁ at L1 e1
  generalize A.card % m = r₁ at L1 e1 hr1
  generalize Aᶜ.card / m = k₂ at L2 e2
  generalize Aᶜ.card % m = r₂ at L2 e2 hr2
  have hs : m * (k₁ + k₂) + (r₁ + r₂) = m * k := by
    rw [hcard] at hsum
    rw [e1, e2] at hsum
    linarith [mul_comm k m]
  have harith : (r₁ + r₂ = 0 ∧ k₁ + k₂ = k) ∨ (r₁ + r₂ = m ∧ k₁ + k₂ + 1 = k) := by
    rcases Nat.lt_or_ge (k₁ + k₂) k with h | h
    · rcases Nat.lt_or_ge (k₁ + k₂ + 1) k with h2 | h2
      · exfalso
        have : m * (k₁ + k₂ + 2) ≤ m * k := Nat.mul_le_mul_left _ h2
        nlinarith
      · have hk' : k = k₁ + k₂ + 1 := by omega
        right
        refine ⟨?_, hk'.symm⟩
        rw [hk'] at hs
        linarith
    · left
      have h3 : m * k ≤ m * (k₁ + k₂) := Nat.mul_le_mul_left _ h
      have hr0 : r₁ + r₂ = 0 := by linarith
      refine ⟨hr0, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < m)
      linarith
  rcases harith with ⟨hr0, hkk⟩ | ⟨hrm, hkk⟩
  · -- both parts are multiples of `m`
    have hr1z : r₁ = 0 := by omega
    have hr2z : r₂ = 0 := by omega
    have hk1 : 1 ≤ k₁ := by
      by_contra h
      have : A.card = 0 := by rw [e1, hr1z]; simp [show k₁ = 0 by omega]
      exact absurd (card_pos.2 hA) (by omega)
    have hk2' : 1 ≤ k₂ := by
      by_contra h
      have : Aᶜ.card = 0 := by rw [e2, hr2z]; simp [show k₂ = 0 by omega]
      exact absurd (card_pos.2 hAc) (by omega)
    have hXc : A.card = k₁ * m := by rw [e1, hr1z, add_zero, mul_comm]
    have hYc : Aᶜ.card = k₂ * m := by rw [e2, hr2z, add_zero, mul_comm]
    have h2A : 2 ≤ A.card := by
      rw [hXc]
      have : 1 * m ≤ k₁ * m := Nat.mul_le_mul_right _ hk1
      omega
    have h2Ac : 2 ≤ Aᶜ.card := by
      rw [hYc]
      have : 1 * m ≤ k₂ * m := Nat.mul_le_mul_right _ hk2'
      omega
    obtain ⟨c₁, hc₁, hp₁, hm₁⟩ := IHs k₁ (by omega) A hXc (L1.1.2 h2A (by omega))
    obtain ⟨c₂, hc₂, hp₂, hm₂⟩ := IHs k₂ (by omega) Aᶜ hYc (L2.1.2 h2Ac (by omega))
    have hcov : ∀ v, v ∈ A ∨ v ∈ Aᶜ ∨ v ∈ (∅ : Finset V) := by
      intro v
      by_cases hv : v ∈ A
      · exact Or.inl hv
      · exact Or.inr (Or.inl (mem_compl.2 hv))
    obtain ⟨c, hc, hcp, hcm⟩ := combine G m k₁ k₂ 0 (Nat.zero_le _) A Aᶜ ∅ disjoint_compl_right
      (disjoint_empty_right _) (disjoint_empty_right _) hcov (by simp) (by simp)
      c₁ hc₁ hp₁ hm₁ c₂ hc₂ hp₂ hm₂
    refine ⟨c, fun v => ?_, hcp, fun i hi => hcm i (by omega)⟩
    have := hc v
    omega
  · -- the remainders add up to `m`
    rcases le_total r₁ r₂ with h12 | h12
    · exact caseB G k m (by omega) hcard hΔ IHs A k₁ k₂ r₁ r₂ hm e1 e2 hrm h12 hkk
        L1.1.2 L1.1.1 L2.1.1 L2.2
    · have hAA : Aᶜᶜ = A := compl_compl A
      exact caseB G k m (by omega) hcard hΔ IHs Aᶜ k₂ k₁ r₂ r₁ hm e2 (by rw [hAA]; exact e1)
        (by omega) h12 (by omega) L2.1.2 L2.1.1 (by rw [hAA]; exact L1.1.1)
        (by rw [hAA]; exact L1.2)

end MainInduction

theorem theorem_1_1_exact {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k m : ℕ) (hk : 0 < k) (hcard : Fintype.card V = k * m)
    (hΔ : G.maxDegree ≤ k - 1) :
    ∃ c : V → Fin k, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      ∀ i : Fin k, (univ.filter (fun v => c v = i)).card = m := by
  obtain ⟨c, hc, hcp, hcm⟩ := exact_nat k G m hk hcard hΔ
  refine ⟨fun v => ⟨c v, hc v⟩, fun u v huv h => hcp u v huv (congrArg Fin.val h), fun i => ?_⟩
  rw [← hcm i.1 i.2]
  congr 1
  ext v
  simp [Fin.ext_iff]

section Padding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjacency of `G` plus a disjoint clique on `Fin r`. -/
def padAdj (G : SimpleGraph V) (r : ℕ) : V ⊕ Fin r → V ⊕ Fin r → Prop
  | Sum.inl a, Sum.inl b => G.Adj a b
  | Sum.inr i, Sum.inr j => i ≠ j
  | _, _ => False

/-- `G` together with a disjoint clique on `r` new vertices. -/
def pad (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) where
  Adj := padAdj G r
  symm := ⟨by
    rintro (a | i) (b | j) h <;> simp only [padAdj] at h ⊢
    · exact h.symm
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (a | i) h <;> simp only [padAdj] at h
    · exact G.irrefl h
    · exact h rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem card_filter_sum {r : ℕ} (p : V ⊕ Fin r → Prop) [Fintype V] [DecidablePred p] :
    (univ.filter p).card =
      (univ.filter (fun a => p (Sum.inl a))).card + (univ.filter (fun j => p (Sum.inr j))).card := by
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]

end Padding

theorem theorem_1_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) (hΔ : G.maxDegree ≤ k - 1) :
    ∃ c : V → Fin k, IsEquitableColoring G k c := by
  classical
  -- `k m = |V| + r` with `r ≤ k - 1`
  set n := Fintype.card V with hn
  set m := (n + (k - 1)) / k with hm
  have hdm := Nat.div_add_mod (n + (k - 1)) k
  have hlt := Nat.mod_lt (n + (k - 1)) hk
  rw [← hm] at hdm
  generalize (n + (k - 1)) % k = t at hdm hlt
  generalize hM : k * m = M at hdm
  set r := M - n with hr
  have hMn : M = n + r := by omega
  have hrk : r ≤ k - 1 := by omega
  -- the padded graph
  let G' := pad G r
  have hcard : Fintype.card (V ⊕ Fin r) = k * m := by
    rw [Fintype.card_sum, Fintype.card_fin, ← hn, hM, hMn]
  have hΔ' : G'.maxDegree ≤ k - 1 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro (a | i)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G'.neighborFinset (Sum.inl a) ⊆
          (G.neighborFinset a).map Function.Embedding.inl := by
        rintro (b | j) hb
        · rw [SimpleGraph.mem_neighborFinset] at hb
          exact mem_map.2 ⟨b, (G.mem_neighborFinset a b).2 hb, rfl⟩
        · rw [SimpleGraph.mem_neighborFinset] at hb
          exact hb.elim
      have h1 := card_le_card hsub
      rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at h1
      exact h1.trans ((G.degree_le_maxDegree a).trans hΔ)
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G'.neighborFinset (Sum.inr i) ⊆ (univ : Finset (Fin r)).map
          Function.Embedding.inr := by
        rintro (b | j) hb
        · rw [SimpleGraph.mem_neighborFinset] at hb
          exact hb.elim
        · exact mem_map.2 ⟨j, mem_univ _, rfl⟩
      have h1 := card_le_card hsub
      rw [card_map, card_univ, Fintype.card_fin] at h1
      omega
  obtain ⟨c', hc'p, hc'm⟩ := theorem_1_1_exact G' k m hk hcard hΔ'
  refine ⟨fun v => c' (Sum.inl v), fun u v huv => hc'p (Sum.inl u) (Sum.inl v) huv, ?_⟩
  -- each class loses at most one clique vertex
  have hb : ∀ i : Fin k, (univ.filter (fun j : Fin r => c' (Sum.inr j) = i)).card ≤ 1 := by
    intro i
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    have hadj : G'.Adj (Sum.inr a) (Sum.inr b) := hab
    exact hc'p _ _ hadj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have hsplit : ∀ i : Fin k, (univ.filter (fun v : V => c' (Sum.inl v) = i)).card +
      (univ.filter (fun j : Fin r => c' (Sum.inr j) = i)).card = m := by
    intro i
    rw [← hc'm i]
    exact (card_filter_sum (fun w => c' w = i)).symm
  intro i j
  have h1 := hsplit i
  have h2 := hsplit j
  have h3 := hb j
  show (univ.filter (fun v : V => c' (Sum.inl v) = i)).card ≤
    (univ.filter (fun v : V => c' (Sum.inl v) = j)).card + 1
  omega

section Tests

/-- Non-vacuity: the empty graph on 3 vertices with `k = 3` meets the hypotheses of Theorem 1.1. -/
example : (⊥ : SimpleGraph (Fin 3)).maxDegree ≤ 3 - 1 := by
  rw [SimpleGraph.maxDegree_bot_eq_zero]
  omega

/-- A concrete equitable coloring (distinct colors) exists, so the predicate is satisfiable. -/
example : IsEquitableColoring (⊥ : SimpleGraph (Fin 3)) 3 (fun v => v) := by
  unfold IsEquitableColoring
  decide

/-- Negative test: a coloring with one class of size 3 and one empty class is not equitable. -/
example : ¬ IsEquitableColoring (⊥ : SimpleGraph (Fin 3)) 2 (fun _ => 0) := by
  unfold IsEquitableColoring
  decide

/-- Negative test: a coloring that is not proper is rejected. -/
example : ¬ IsEquitableColoring (⊤ : SimpleGraph (Fin 2)) 2 (fun _ => 0) := by
  unfold IsEquitableColoring
  decide

/-- The potential `m e(A, Aᶜ) - |A| |Aᶜ|` on a concrete example: one vertex cut off a 4-cycle-free
empty graph gives `2 * 0 - 1 * 3 = -3`. -/
example : potential (⊥ : SimpleGraph (Fin 4)) 2 {0} = -3 := by
  decide

/-- Non-vacuity of Theorem 1.1 (exact form): `|Fin 6| = 3 * 2`. -/
example : Fintype.card (Fin 6) = 3 * 2 ∧ (⊥ : SimpleGraph (Fin 6)).maxDegree ≤ 3 - 1 := by
  refine ⟨by simp, ?_⟩
  rw [SimpleGraph.maxDegree_bot_eq_zero]
  omega

/-- Theorem 1.1 applied: the complete graph on 3 vertices with `k = 3` has an equitable coloring. -/
example : ∃ c : Fin 3 → Fin 3, IsEquitableColoring (⊤ : SimpleGraph (Fin 3)) 3 c :=
  theorem_1_1 _ 3 (by norm_num) (by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    decide +revert)

/-- Non-vacuity of Lemma 2.2's hypotheses: `I₁ = {0}`, `I₂ = {1}` in the empty graph on `Fin 4`,
with `A = {0}` and `k = 2`. -/
example : ({0} : Finset (Fin 4)) ⊆ {0} ∧ ({1} : Finset (Fin 4)) ⊆ ({0} : Finset (Fin 4))ᶜ ∧
    2 * (({0} : Finset (Fin 4)).card + ({1} : Finset (Fin 4)).card) ≤ Fintype.card (Fin 4) + 1 := by
  decide

end Tests

end DeBiasio2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open DeBiasio2026 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hcard : Fintype.card V = k * m) (hΔ : G.maxDegree ≤ k - 1)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hmax : ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → potential G m B ≤ potential G m A)
    (P : Finset V) (hP : P = A ∨ P = Aᶜ) :
    ((∀ v ∈ P, degIn G P v ≤ P.card / m) ∧
      (2 ≤ P.card → 2 * (P.card % m) ≤ m → ∀ v ∈ P, degIn G P v + 1 ≤ P.card / m)) ∧
    ∀ U ⊆ P, G.IsIndepSet (U : Set V) → (∀ u ∈ U, degIn G P u = P.card / m) →
      U.card ≤ P.card % m := by
  exact DeBiasio2026.lemma_2_1_arch G k m hk hm hcard hΔ A hA hAc hmax P hP
