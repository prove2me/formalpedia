-- Prove2me | solution 1 for ARTreeCover.theorem_17
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:11:55.569402+00:00
-- url     : https://prove2.me/submissions/64fd4eb1-fd92-464b-9d27-4358bf144867

import Mathlib
import Definitions.hex_83.hex_19.Def_ARTreeCover_IsNetworkDecomp

open scoped ENNReal
open ARTreeCover

section Layers
variable {V : Type} [DecidableEq V] (R : V → V → Prop)

private inductive Hops (B : Finset V) (c : V) : V → ℕ → Prop where
  | root (hc : c ∈ B) : Hops B c c 0
  | step {x y : V} {i : ℕ} (h : Hops B c x i) (hy : y ∈ B) (e : R x y) : Hops B c y (i + 1)

omit [DecidableEq V] in
private theorem enlarge {B C : Finset V} (hs : B ⊆ C) {c y : V} {i : ℕ}
    (h : Hops R B c y i) : Hops R C c y i := by
  induction h with
  | root hc => exact .root (hs hc)
  | step _ hy e ih => exact .step ih (hs hy) e

private def Layer (k : ℕ) (S : Finset V) : Prop :=
  ∃ P : Set (Finset V),
    (∀ x ∈ S, ∃ B ∈ P, x ∈ B) ∧
    (∀ B ∈ P, B ⊆ S ∧ ∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) ∧
    (∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, ∀ y ∈ B, R x y → A = B)

private theorem grow (hr : ∀ x, R x x) (U : Finset V) (hU : U.Nonempty)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ B D : Finset V, B.Nonempty ∧ B ⊆ D ∧ D ⊆ U ∧
      (D.card : ℝ) ≤ q * B.card ∧
      (∀ x ∈ B, ∀ y ∈ U, R x y → y ∈ D) ∧
      (∃ c ∈ B, ∀ x ∈ B, ∃ i < k, Hops R B c x i) := by
  classical
  obtain ⟨c, hc⟩ := hU
  by_contra hn
  have aux : ∀ j : ℕ, j ≤ k → ∃ B : Finset V, c ∈ B ∧ B ⊆ U ∧
      (∀ x ∈ B, Hops R B c x j) ∧ q ^ j ≤ B.card ∧ (0 < j → q ^ j < B.card) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨{c}, by simp, Finset.singleton_subset_iff.mpr hc, ?_, by simp, by simp⟩
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact .root (by simp)
    | succ j ih =>
      obtain ⟨B, hB, hBU, hb, hqB, _⟩ := ih (by omega)
      let D := U.filter fun y => ∃ x ∈ B, R x y
      have hD : D ⊆ U := Finset.filter_subset _ _
      have hBD : B ⊆ D := fun x hx => Finset.mem_filter.mpr ⟨hBU hx, x, hx, hr x⟩
      have hbig : q * B.card < D.card := by
        by_contra! hsmall
        exact hn ⟨B, D, ⟨c, hB⟩, hBD, hD, hsmall,
          fun x hx y hy e => Finset.mem_filter.mpr ⟨hy, x, hx, e⟩,
          c, hB, fun x hx => ⟨j, by omega, hb x hx⟩⟩
      have hlt : q ^ (j + 1) < D.card := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left hqB hq.le).trans_lt hbig
      refine ⟨D, hBD hB, hD, ?_, hlt.le, fun _ => hlt⟩
      intro y hy
      obtain ⟨x, hx, he⟩ := (Finset.mem_filter.mp hy).2
      exact .step (enlarge R hBD (hb x hx)) hy he
  obtain ⟨B, _, hBU, _, _, hb⟩ := aux k le_rfl
  exact (hb hk).not_ge ((Nat.cast_le.mpr (Finset.card_le_card hBU)).trans hsize)

private theorem phase (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : 0 < q)
    (U : Finset V) (hsize : (U.card : ℝ) ≤ q ^ k) :
    ∃ S ⊆ U, (U.card : ℝ) ≤ q * S.card ∧ Layer R k S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨∅, by simp, by simp, ∅, by simp⟩
    obtain ⟨B, D, hB, hBD, hDU, hsmall, hboundary, hrad⟩ := grow R hr U hU k hk q hq hsize
    have hlt : U \ D ⊂ U := Finset.sdiff_ssubset hDU (hB.mono hBD)
    obtain ⟨S, hS, hcard, P, hcov, hgood, hsep⟩ := ih (U \ D) hlt
      ((Nat.cast_le.mpr (Finset.card_le_card hlt.1)).trans hsize)
    have dis : Disjoint B S := Finset.disjoint_left.mpr fun _ hb hh =>
      (Finset.mem_sdiff.mp (hS hh)).2 (hBD hb)
    have far : ∀ a ∈ B, ∀ b ∈ S, ¬ R a b := by
      intro a ha b hb he
      obtain ⟨hu, hd⟩ := Finset.mem_sdiff.mp (hS hb)
      exact hd (hboundary a ha b hu he)
    refine ⟨B ∪ S, Finset.union_subset (hBD.trans hDU) (hS.trans hlt.1), ?_, insert B P, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis, Nat.cast_add, mul_add]
      have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hDU)
      push_cast at heq
      linarith
    · intro x hx
      rcases Finset.mem_union.mp hx with hb | ht
      · exact ⟨B, Set.mem_insert _ _, hb⟩
      obtain ⟨C, hc, hm⟩ := hcov x ht
      exact ⟨C, Set.mem_insert_of_mem _ hc, hm⟩
    · intro C hc
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact ⟨Finset.subset_union_left, hrad⟩
      exact ⟨(hgood C hc).1.trans Finset.subset_union_right, (hgood C hc).2⟩
    · intro A ha C hc x hx y hy e
      rcases Set.mem_insert_iff.mp ha with ha' | ha' <;>
        rcases Set.mem_insert_iff.mp hc with hc' | hc'
      · exact ha'.trans hc'.symm
      · exact (far x (ha' ▸ hx) y ((hgood _ hc').1 hy) e).elim
      · exact (far y (hc' ▸ hy) x ((hgood _ ha').1 hx) (hs x y e)).elim
      · exact hsep _ ha' _ hc' _ hx _ hy e

private theorem pow_gap (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a * (a ^ k - b ^ k) ≤ k * a ^ k * (a - b) := by
  have ha := hb.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab k)
      (show 0 ≤ a * (a - b) from mul_nonneg ha (sub_nonneg.mpr hab))
    rw [Nat.cast_succ, pow_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_right ih ha, h]

private theorem decrease (k n m : ℕ) (hk : 0 < k) (hn : 0 < n) (hm : m ≤ n)
    (h : (n : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / k)) * ((n : ℝ) - m)) :
    (k : ℝ) * (m : ℝ) ^ ((1 : ℝ) / k) + 1 ≤ (k : ℝ) * (n : ℝ) ^ ((1 : ℝ) / k) := by
  let a := (n : ℝ) ^ ((1 : ℝ) / k)
  let b := (m : ℝ) ^ ((1 : ℝ) / k)
  have ha : a ^ k = n := by
    unfold a
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hb : b ^ k = m := by
    unfold b
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  have hab : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by positivity)
  have gap := pow_gap a b (by unfold b; positivity) hab k
  rw [ha, hb] at gap
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
  change (n : ℝ) * (k * b + 1) ≤ (n : ℝ) * (k * a)
  change (n : ℝ) ≤ a * (n - (m : ℝ)) at h
  linarith

private theorem layers (hr : ∀ x, R x x) (hs : ∀ x y, R x y → R y x)
    (k : ℕ) (hk : 0 < k) (U : Finset V) :
    ∃ Z : ℕ, (Z : ℝ) ≤ k * (U.card : ℝ) ^ ((1 : ℝ) / k) ∧
      ∃ f : V → ℕ, (∀ x ∈ U, f x < Z) ∧ ∀ i < Z, Layer R k (U.filter fun x => f x = i) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0, by rw [Nat.cast_zero]; positivity, fun _ => 0, by simp⟩
    have hn := Finset.card_pos.mpr hU
    let q := (U.card : ℝ) ^ ((1 : ℝ) / k)
    have hq : 0 < q := by unfold q; positivity
    have hsize : q ^ k = U.card := by
      unfold q
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    obtain ⟨S, hS, hbig, hh⟩ := phase R hr hs k hk q hq U hsize.ge
    have hne : S.Nonempty := by
      by_contra! he
      rw [he, Finset.card_empty, Nat.cast_zero, mul_zero] at hbig
      exact (show (0 : ℝ) < U.card by positivity).not_ge hbig
    have hlt := Finset.sdiff_ssubset hS hne
    obtain ⟨Z, hZ, f, hf, hL⟩ := ih (U \ S) hlt
    refine ⟨Z + 1, ?_, fun x => if x ∈ S then 0 else f x + 1, ?_, ?_⟩
    · have hdiff : (U.card : ℝ) - (U \ S).card = S.card := by
        have heq := congrArg (fun t : ℕ => (t : ℝ)) (Finset.card_sdiff_add_card_eq_card hS)
        push_cast at heq
        linarith
      have hdec := decrease k U.card (U \ S).card hk hn (Finset.card_le_card hlt.1)
        (by rw [hdiff]; exact hbig)
      rw [Nat.cast_succ]
      exact (add_le_add hZ (le_refl 1)).trans hdec
    · intro x hx
      dsimp
      split
      · omega
      next hn => exact Nat.succ_lt_succ (hf x (Finset.mem_sdiff.mpr ⟨hx, hn⟩))
    · intro i hi
      cases i with
      | zero =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = 0) = S := by
          ext x
          by_cases hx : x ∈ S
          · simp [hx, hS hx]
          · simp [hx]
        rw [he]
        exact hh
      | succ i =>
        have he : U.filter (fun x => (if x ∈ S then 0 else f x + 1) = i + 1) =
            (U \ S).filter (fun x => f x = i) := by
          ext x
          by_cases hx : x ∈ S <;> simp [hx]
        rw [he]
        exact hL i (by omega)

end Layers

open SimpleGraph

private theorem closed_walk {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (h : ∀ u v, P u → G.Adj u v → P v) {x y : V} (p : G.Walk x y) (hx : P x) : P y := by
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (h _ _ hx e)

private theorem hop_dist {V : Type} (L : SimpleGraph V) (B : Finset V)
    (U : Set V) (hs : ∀ a ∈ B, a ∈ U) (c : U) {x : V} {j : ℕ}
    (h : Hops (fun a b => L.Adj a b ∨ a = b) B c.val x j) :
    ∃ hx : x ∈ U, (L.induce U).edist c ⟨x, hx⟩ ≤ j := by
  induction h with
  | root _ => exact ⟨c.property, by simp⟩
  | @step a b i _ hb e ih =>
    obtain ⟨ha, hd⟩ := ih
    refine ⟨hs b hb, ?_⟩
    have he : (L.induce U).edist ⟨a, ha⟩ ⟨b, hs b hb⟩ ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq, induce_adj]
      exact e.imp_right Subtype.ext
    rw [Nat.cast_succ]
    exact SimpleGraph.edist_triangle.trans (add_le_add hd he)

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] (L : SimpleGraph V) (k : ℕ), 1 ≤ k →
        ∃ Z : ℕ, (Z : ℝ) ≤ C * k * (Fintype.card V : ℝ) ^ ((1 : ℝ) / k) ∧
          ∃ f : V → Fin Z, IsNetworkDecomp L Z (k - 1) f := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro V _ L k hk
  let R := fun a b => L.Adj a b ∨ a = b
  obtain ⟨Z, hZ, f, hf, hL⟩ := layers R (fun _ => Or.inr rfl)
    (fun _ _ h => h.imp Adj.symm Eq.symm) k hk Finset.univ
  let g : V → Fin Z := fun a => ⟨f a, hf a (Finset.mem_univ _)⟩
  refine ⟨Z, by simpa using hZ, g, ?_⟩
  intro i x
  let U := {v | g v = i}
  let S := Finset.univ.filter fun x => f x = i.val
  have mem : ∀ x, x ∈ S ↔ x ∈ U := by
    intro x
    simp [S, U, g, Fin.ext_iff]
  obtain ⟨P, hcov, hgood, hsep⟩ := hL i.val i.isLt
  obtain ⟨B, hb, hx⟩ := hcov x ((mem _).mpr x.property)
  obtain ⟨hB, c, hc, hdist⟩ := hgood B hb
  have hs : ∀ a ∈ B, a ∈ U := fun _ ha => (mem _).mp (hB ha)
  let z : U := ⟨c, hs c hc⟩
  refine ⟨z, ?_⟩
  intro y hy
  obtain ⟨p⟩ := hy
  have closed : ∀ a b : U, a.val ∈ B → (L.induce U).Adj a b → b.val ∈ B := by
    intro a b ha he
    obtain ⟨C, hC, hbc⟩ := hcov b ((mem _).mpr b.property)
    rw [hsep B hb C hC a ha b hbc (Or.inl he)]
    exact hbc
  have hyB := closed_walk (fun a : U => a.val ∈ B) closed p hx
  obtain ⟨j, hj, hd⟩ := hdist y hyB
  obtain ⟨_, he⟩ := hop_dist L B U hs z hd
  exact he.trans (ENat.natCast_le_natCast.mpr (by omega))
