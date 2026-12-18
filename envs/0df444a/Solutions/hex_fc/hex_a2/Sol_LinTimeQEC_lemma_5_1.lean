-- Prove2me | solution 1 for LinTimeQEC.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:01:12.422463+00:00
-- url     : https://prove2.me/submissions/3fd8cd5e-2dca-4ff3-ad0a-c097a4150d35

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

open LinTimeQEC

namespace L53

variable {n m : ℕ} (G : ZGraph n m)

/-- number of neighbours of `ℓ ∈ L2` in `S1 ∪ S2`. -/
def cnt (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) (ℓ : Fin m) : ℕ :=
  (S1.filter (fun j => G.b j ℓ = true)).card + (S2.filter (fun r => G.d ℓ r = true)).card

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma sum_cnt (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    ∑ ℓ, cnt G S1 S2 ℓ = Δ1 * S1.card + Δ2 * S2.card := by
  obtain ⟨-, -, h1, -, -, h6⟩ := hdeg
  unfold cnt
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ j ∈ S1, ∑ ℓ, (if G.b j ℓ = true then 1 else 0) = Δ1 := by
      intro j _
      rw [← Finset.card_filter]; exact h1 j
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  · simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ r ∈ S2, ∑ ℓ, (if G.d ℓ r = true then 1 else 0) = Δ2 := by
      intro r _
      rw [← Finset.card_filter]; exact h6 r
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma mem_nbr (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) (ℓ : Fin m) :
    ℓ ∈ G.nbrL2 S1 S2 ↔ 0 < cnt G S1 S2 ℓ := by
  unfold ZGraph.nbrL2 cnt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, hj, hb⟩ | ⟨r, hr, hd⟩)
    · have : 0 < (S1.filter (fun j => G.b j ℓ = true)).card :=
        Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hb⟩⟩
      omega
    · have : 0 < (S2.filter (fun r => G.d ℓ r = true)).card :=
        Finset.card_pos.2 ⟨r, Finset.mem_filter.2 ⟨hr, hd⟩⟩
      omega
  · intro h
    by_cases h1 : 0 < (S1.filter (fun j => G.b j ℓ = true)).card
    · obtain ⟨j, hj⟩ := Finset.card_pos.1 h1
      rw [Finset.mem_filter] at hj
      exact Or.inl ⟨j, hj.1, hj.2⟩
    · have h2 : 0 < (S2.filter (fun r => G.d ℓ r = true)).card := by omega
      obtain ⟨r, hr⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hr
      exact Or.inr ⟨r, hr.1, hr.2⟩

/-- `|N(S)| + #{ℓ : cnt ≥ 2} ≤ Σ cnt`. -/
lemma nbr_two_le (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    (G.nbrL2 S1 S2).card + (Finset.univ.filter (fun ℓ => 2 ≤ cnt G S1 S2 ℓ)).card ≤
      ∑ ℓ, cnt G S1 S2 ℓ := by
  have hN : G.nbrL2 S1 S2 = Finset.univ.filter (fun ℓ => 0 < cnt G S1 S2 ℓ) := by
    ext ℓ; simp [mem_nbr]
  rw [hN, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ℓ _
  split_ifs <;> omega

/-- `2|N(S)| ≤ Σ cnt + #{ℓ : cnt = 1}`. -/
lemma nbr_unique (S1 : Finset (Fin n)) (S2 : Finset (Fin m)) :
    2 * (G.nbrL2 S1 S2).card ≤
      ∑ ℓ, cnt G S1 S2 ℓ + (Finset.univ.filter (fun ℓ => cnt G S1 S2 ℓ = 1)).card := by
  have hN : G.nbrL2 S1 S2 = Finset.univ.filter (fun ℓ => 0 < cnt G S1 S2 ℓ) := by
    ext ℓ; simp [mem_nbr]
  rw [hN, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ℓ _
  split_ifs <;> omega


lemma ind_mul (b : Bool) (x : ZMod 2) :
    bitOf b * x = if (b = true ∧ x ≠ 0) then 1 else 0 := by
  rcases zmod2_cases x with h | h <;> cases b <;> simp [bitOf, h]

lemma ind_self (x : ZMod 2) : x = if x ≠ 0 then 1 else 0 := by
  rcases zmod2_cases x with h | h <;> simp [h]

lemma sigma_eq (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m) :
    G.sigmaZ Xx Xq Xz ℓ =
      ((cnt G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ℓ +
        (if Xz ℓ ≠ 0 then 1 else 0) : ℕ) : ZMod 2) := by
  unfold ZGraph.sigmaZ cnt
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ZGraph.D, ZGraph.B, ind_mul]
  rw [Finset.filter_filter, Finset.filter_filter]
  push_cast
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  have e1 : ∀ r, (if G.d ℓ r = true ∧ Xx r ≠ 0 then (1 : ZMod 2) else 0) =
      if Xx r ≠ 0 ∧ G.d ℓ r = true then 1 else 0 := by
    intro r; simp only [and_comm]
  have e2 : ∀ j, (if G.b j ℓ = true ∧ Xq j ≠ 0 then (1 : ZMod 2) else 0) =
      if Xq j ≠ 0 ∧ G.b j ℓ = true then 1 else 0 := by
    intro j; simp only [and_comm]
  simp only [e1, e2]
  conv_lhs => rw [ind_self (Xz ℓ)]
  split_ifs <;> simp <;> ring

lemma sig_one (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m)
    (h : G.sigmaZ Xx Xq Xz ℓ = 1) :
    Xz ℓ ≠ 0 ∨ 0 < cnt G (Finset.univ.filter fun j => Xq j ≠ 0)
      (Finset.univ.filter fun r => Xx r ≠ 0) ℓ := by
  by_contra hc
  push_neg at hc
  rw [sigma_eq] at h
  rw [if_neg (by simpa using hc.1), Nat.le_zero.1 hc.2] at h
  simp at h

lemma sig_zero_even (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) (ℓ : Fin m)
    (h : G.sigmaZ Xx Xq Xz ℓ = 0) (hT : Xz ℓ = 0) :
    Even (cnt G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ℓ) := by
  rw [sigma_eq, if_neg (by simpa using hT), add_zero] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

lemma split_card {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (w : α → ZMod 2) :
    (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1).card = (Finset.univ.filter P).card := by
  have e0 : (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0) =
      (Finset.univ.filter P).filter (fun ℓ => w ℓ = 0) := by
    ext ℓ; simp
  have e1 : (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1) =
      (Finset.univ.filter P).filter (fun ℓ => ¬ (w ℓ = 0)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; decide⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (zmod2_cases (w ℓ)).resolve_left h2⟩
  rw [e0, e1, Finset.card_filter_add_card_filter_not]

lemma tot1 (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) (j : Fin n) :
    (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => G.b j ℓ = true ∧ w ℓ = 1).card = Δ1 := by
  obtain ⟨-, -, h1, -, -, -⟩ := hdeg
  rw [split_card (fun ℓ => G.b j ℓ = true) w, h1 j]

lemma tot2 (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) (r : Fin m) :
    (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 0).card +
      (Finset.univ.filter fun ℓ => G.d ℓ r = true ∧ w ℓ = 1).card = Δ2 := by
  obtain ⟨-, -, -, -, -, h6⟩ := hdeg
  rw [split_card (fun ℓ => G.d ℓ r = true) w, h6 r]


lemma dc {α β : Type} [Fintype α] [Fintype β] (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, (B.filter (fun b => R a b)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

instance decQ1 (w : Fin m → ZMod 2) (j : Fin n) : Decidable (G.qualR1 w j) := by
  unfold ZGraph.qualR1; infer_instance

instance decQ2 (w : Fin m → ZMod 2) (r : Fin m) : Decidable (G.qualR2 w r) := by
  unfold ZGraph.qualR2; infer_instance

lemma U_bound (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2) :
    (Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1).card ≤
      Δ1 * (Finset.univ.filter fun j => Xq j ≠ 0).card +
        Δ2 * (Finset.univ.filter fun r => Xx r ≠ 0).card +
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card := by
  have hsub : (Finset.univ.filter fun ℓ => G.sigmaZ Xx Xq Xz ℓ = 1) ⊆
      G.nbrL2 (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0) ∪
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    rcases sig_one G Xq Xx Xz ℓ hℓ with h | h
    · simp [h]
    · rw [Finset.mem_union, mem_nbr]; left; exact h
  have h2 := nbr_two_le G (Finset.univ.filter fun j => Xq j ≠ 0) (Finset.univ.filter fun r => Xx r ≠ 0)
  rw [sum_cnt G Δ1 Δ2 hdeg] at h2
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

lemma wt_add_le {k : ℕ} (u v : Fin k → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  unfold wt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra hc
  push_neg at hc
  apply hi
  rw [hc.1, hc.2, add_zero]

lemma wt_resid {k : ℕ} (x : Fin k → ZMod 2) (P : Fin k → Prop) [DecidablePred P]
    (y : Fin k → ZMod 2) (hy : ∀ j, y j = if P j then 1 else 0) :
    wt (x + y) = (Finset.univ.filter fun j => x j = 0 ∧ P j).card +
      (Finset.univ.filter fun j => x j ≠ 0 ∧ ¬ P j).card := by
  unfold wt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply, hy]
    rcases zmod2_cases (x j) with h | h <;> by_cases hp : P j <;> simp [h, hp] <;> decide
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h2.1 h1.1

lemma wt_mulVec (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2) (w : Fin m → ZMod 2) :
    (wt (G.A.transpose.mulVec w) : ℝ) ≤ ((n : ℝ) / m * Δ1) * wt w := by
  have hdeg2 := hdeg.2.1
  unfold wt
  have hsub : (Finset.univ.filter fun i => G.A.transpose.mulVec w i ≠ 0) ⊆
      (Finset.univ.filter fun r => w r ≠ 0).biUnion
        (fun r => Finset.univ.filter fun i => G.a i r = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi ⊢
    by_contra hc
    push_neg at hc
    apply hi
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ZGraph.A]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hw : w r = 0
    · rw [hw, mul_zero]
    · have := hc r hw
      simp [bitOf, this]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ((∑ r ∈ Finset.univ.filter (fun r => w r ≠ 0),
      (Finset.univ.filter fun i => G.a i r = true).card : ℕ) : ℝ) =
      (Finset.univ.filter fun r => w r ≠ 0).card * ((n : ℝ) / m * Δ1) := by
    push_cast
    rw [Finset.sum_congr rfl (fun r _ => hdeg2 r), Finset.sum_const, nsmul_eq_mul]
  have h3 : ((Finset.univ.filter fun i => G.A.transpose.mulVec w i ≠ 0).card : ℝ) ≤
      ((∑ r ∈ Finset.univ.filter (fun r => w r ≠ 0),
        (Finset.univ.filter fun i => G.a i r = true).card : ℕ) : ℝ) := by exact_mod_cast h1
  rw [h2] at h3
  linarith

lemma wt_pos {k : ℕ} (x : Fin k → ZMod 2) (hx : x ≠ 0) : 1 ≤ wt x := by
  unfold wt
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

end L53

namespace R51

open L53

variable {n m : ℕ}

lemma resid_eq (G : ZGraph n m) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (s : ZGraph.Alg1State n m) :
    G.alg1Resid (G.sigmaZ Xx Xq Xz) s = G.sigmaZ (Xx + s.1) (Xq + s.2) Xz := by
  unfold ZGraph.alg1Resid ZGraph.sigmaZ
  rw [Matrix.mulVec_add, Matrix.mulVec_add]
  abel

/-- number of unsatisfied checks -/
def unsat (w : Fin m → ZMod 2) : ℕ := (Finset.univ.filter fun ℓ => w ℓ = 1).card

lemma flip_count (w : Fin m → ZMod 2) (P : Fin m → Prop) [DecidablePred P] :
    unsat (fun ℓ => w ℓ + (if P ℓ then 1 else 0)) +
      (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 1).card =
    unsat w + (Finset.univ.filter fun ℓ => P ℓ ∧ w ℓ = 0).card := by
  unfold unsat
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ _
  rcases zmod2_cases (w ℓ) with h | h <;> by_cases hp : P ℓ <;> simp [h, hp] <;> decide

lemma step_dec (G : ZGraph n m) (Δ1 Δ2 : ℕ) (hdeg : G.HasDegrees Δ1 Δ2)
    (σz : Fin m → ZMod 2) (s t : ZGraph.Alg1State n m)
    (h : G.alg1Step σz s t) : unsat (G.alg1Resid σz t) < unsat (G.alg1Resid σz s) := by
  rcases h with ⟨r, hq, rfl⟩ | ⟨j, hq, rfl⟩
  · have e : G.alg1Resid σz (Function.update s.1 r (s.1 r + 1), s.2) =
        fun ℓ => G.alg1Resid σz s ℓ + (if G.d ℓ r = true then 1 else 0) := by
      funext ℓ
      have hu : Function.update s.1 r (s.1 r + 1) = s.1 + Pi.single r 1 := by
        funext r'
        by_cases hr : r' = r
        · subst hr; simp
        · simp [Function.update_of_ne hr, hr]
      have hD : (G.D.mulVec (Pi.single r 1)) ℓ = if G.d ℓ r = true then 1 else 0 := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, ZGraph.D, bitOf]
      simp only [ZGraph.alg1Resid, hu, Matrix.mulVec_add, Pi.add_apply, hD]
      abel
    rw [e]
    have hf := flip_count (G.alg1Resid σz s) (fun ℓ => G.d ℓ r = true)
    unfold ZGraph.qualR2 at hq
    omega
  · have e : G.alg1Resid σz (s.1, Function.update s.2 j (s.2 j + 1)) =
        fun ℓ => G.alg1Resid σz s ℓ + (if G.b j ℓ = true then 1 else 0) := by
      funext ℓ
      have hu : Function.update s.2 j (s.2 j + 1) = s.2 + Pi.single j 1 := by
        funext j'
        by_cases hj : j' = j
        · subst hj; simp
        · simp [Function.update_of_ne hj, hj]
      have hB : (G.B.mulVec (Pi.single j 1)) ℓ = if G.b j ℓ = true then 1 else 0 := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, ZGraph.B, bitOf]
      simp only [ZGraph.alg1Resid, hu, Matrix.mulVec_add, Pi.add_apply, hB]
      abel
    rw [e]
    have hf := flip_count (G.alg1Resid σz s) (fun ℓ => G.b j ℓ = true)
    unfold ZGraph.qualR1 at hq
    omega


lemma key_state {Δ1 Δ2 : ℕ} {η1 η2 ε : ℝ} (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε)
    (Eq : Fin n → ZMod 2) (Ex Xz : Fin m → ZMod 2)
    (h1 : (wt Eq : ℝ) ≤ η1 * n) (h2 : (wt Ex : ℝ) ≤ η2 * m) :
    (1 - 2 * ε) * (Δ1 * (wt Eq : ℝ) + Δ2 * wt Ex) ≤
      (unsat (G.sigmaZ Ex Eq Xz) : ℝ) + wt Xz := by
  set V1 := Finset.univ.filter fun j => Eq j ≠ 0 with hV1
  set V2 := Finset.univ.filter fun r => Ex r ≠ 0 with hV2
  have hexp := G.expands.2 V1 V2 h1 h2
  have hu := nbr_unique G.toZGraph V1 V2
  rw [sum_cnt G.toZGraph Δ1 Δ2 G.degrees] at hu
  have hsub : (Finset.univ.filter fun ℓ => cnt G.toZGraph V1 V2 ℓ = 1) ⊆
      (Finset.univ.filter fun ℓ => G.sigmaZ Ex Eq Xz ℓ = 1) ∪
        (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hz : Xz ℓ = 0
    · left
      rw [sigma_eq]
      have : cnt G.toZGraph V1 V2 ℓ = 1 := hℓ
      simp only [hV1, hV2] at this
      rw [this, if_neg (by simpa using hz)]
      simp
    · right; exact hz
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcR : ((Finset.univ.filter fun ℓ => cnt G.toZGraph V1 V2 ℓ = 1).card : ℝ) ≤
      (unsat (G.sigmaZ Ex Eq Xz) : ℝ) + wt Xz := by
    have : (Finset.univ.filter fun ℓ => cnt G.toZGraph V1 V2 ℓ = 1).card ≤
        unsat (G.sigmaZ Ex Eq Xz) + wt Xz := hc
    exact_mod_cast this
  have huR : 2 * ((G.nbrL2 V1 V2).card : ℝ) ≤ Δ1 * V1.card + Δ2 * V2.card +
      (Finset.univ.filter fun ℓ => cnt G.toZGraph V1 V2 ℓ = 1).card := by exact_mod_cast hu
  have e1 : (wt Eq : ℝ) = V1.card := rfl
  have e2 : (wt Ex : ℝ) = V2.card := rfl
  rw [e1, e2]
  nlinarith

lemma stuck_bound {Δ1 Δ2 : ℕ} (G : ZGraph n m) (hdeg : G.HasDegrees Δ1 Δ2)
    (Eq : Fin n → ZMod 2) (Ex Xz : Fin m → ZMod 2)
    (hst : (∀ r, ¬ G.qualR2 (G.sigmaZ Ex Eq Xz) r) ∧ ∀ j, ¬ G.qualR1 (G.sigmaZ Ex Eq Xz) j) :
    2 * unsat (G.sigmaZ Ex Eq Xz) ≤ Δ1 * wt Eq + Δ2 * wt Ex + 2 * wt Xz := by
  set σ := G.sigmaZ Ex Eq Xz with hσ
  set V1 := Finset.univ.filter fun j => Eq j ≠ 0 with hV1
  set V2 := Finset.univ.filter fun r => Ex r ≠ 0 with hV2
  have hsub : (Finset.univ.filter fun ℓ => σ ℓ = 1) ⊆
      (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0) ∪
      ((V1.biUnion fun f => Finset.univ.filter fun ℓ => G.b f ℓ = true ∧ σ ℓ = 1) ∪
       (V2.biUnion fun f => Finset.univ.filter fun ℓ => G.d ℓ f = true ∧ σ ℓ = 1)) := by
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rcases sig_one G Eq Ex Xz ℓ hℓ with h | h
    · left; exact h
    · right
      have h' : ℓ ∈ G.nbrL2 V1 V2 := (mem_nbr G V1 V2 ℓ).2 h
      simp only [ZGraph.nbrL2, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      rcases h' with ⟨j, hj, hb⟩ | ⟨r, hr, hd⟩
      · left; exact ⟨j, hj, hb, hℓ⟩
      · right; exact ⟨r, hr, hd, hℓ⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (V1.biUnion fun f => Finset.univ.filter fun ℓ => G.b f ℓ = true ∧ σ ℓ = 1)
    (V2.biUnion fun f => Finset.univ.filter fun ℓ => G.d ℓ f = true ∧ σ ℓ = 1)
  have h3 : (V1.biUnion fun f => Finset.univ.filter fun ℓ => G.b f ℓ = true ∧ σ ℓ = 1).card ≤
      ∑ f ∈ V1, (Finset.univ.filter fun ℓ => G.b f ℓ = true ∧ σ ℓ = 1).card := Finset.card_biUnion_le
  have h4 : (V2.biUnion fun f => Finset.univ.filter fun ℓ => G.d ℓ f = true ∧ σ ℓ = 1).card ≤
      ∑ f ∈ V2, (Finset.univ.filter fun ℓ => G.d ℓ f = true ∧ σ ℓ = 1).card := Finset.card_biUnion_le
  have h5 : 2 * ∑ f ∈ V1, (Finset.univ.filter fun ℓ => G.b f ℓ = true ∧ σ ℓ = 1).card ≤ Δ1 * V1.card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    have hq := hst.2 f
    unfold ZGraph.qualR1 at hq
    have := tot1 G Δ1 Δ2 hdeg σ f
    omega
  have h6 : 2 * ∑ f ∈ V2, (Finset.univ.filter fun ℓ => G.d ℓ f = true ∧ σ ℓ = 1).card ≤ Δ2 * V2.card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    have hq := hst.1 f
    unfold ZGraph.qualR2 at hq
    have := tot2 G Δ1 Δ2 hdeg σ f
    omega
  have e0 : unsat σ = (Finset.univ.filter fun ℓ => σ ℓ = 1).card := rfl
  have e1 : wt Eq = V1.card := rfl
  have e2 : wt Ex = V2.card := rfl
  have e3 : wt Xz = (Finset.univ.filter fun ℓ => Xz ℓ ≠ 0).card := rfl
  rw [e0, e1, e2, e3]
  omega

lemma wt_flip {k : ℕ} (v : Fin k → ZMod 2) (i : Fin k) :
    wt (v + Pi.single i (1 : ZMod 2)) ≤ wt v + 1 := by
  unfold wt
  have hsub : (Finset.univ.filter fun j => (v + Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) j ≠ 0) ⊆
      (Finset.univ.filter fun j => v j ≠ 0) ∪ {i} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · right; exact hji
    · left
      rw [Pi.single_eq_of_ne hji, add_zero] at hj
      exact hj
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))


lemma upd_eq {k : ℕ} (v : Fin k → ZMod 2) (i : Fin k) :
    Function.update v i (v i + 1) = v + Pi.single i (1 : ZMod 2) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma run_inv {Δ1 Δ2 : ℕ} {η1 η2 ε : ℝ} (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (hε : ε ≤ 1 / 8)
    (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hI1 : (wt Xq : ℝ) ≤ η1 * n) (hI2 : (wt Xx : ℝ) ≤ η2 * m)
    (M1 : 0 < n → 4 / 3 * ((unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz) / Δ1 + 1 ≤ η1 * n)
    (M2 : 0 < m → 4 / 3 * ((unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz) / Δ2 + 1 ≤ η2 * m)
    (s : ZGraph.Alg1State n m)
    (hs : Relation.ReflTransGen (G.alg1Step (G.sigmaZ Xx Xq Xz)) (0, 0) s) :
    unsat (G.alg1Resid (G.sigmaZ Xx Xq Xz) s) ≤ unsat (G.sigmaZ Xx Xq Xz) ∧
      (wt (Xq + s.2) : ℝ) ≤ η1 * n ∧ (wt (Xx + s.1) : ℝ) ≤ η2 * m := by
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  set σz := G.sigmaZ Xx Xq Xz with hσz
  induction hs with
  | refl =>
    refine ⟨?_, ?_, ?_⟩
    · have : G.alg1Resid σz (0, 0) = σz := by simp [ZGraph.alg1Resid]
      rw [this]
    · simpa using hI1
    · simpa using hI2
  | tail hab hbc ih =>
    rename_i b c
    obtain ⟨hu, hb1, hb2⟩ := ih
    have hdec := step_dec G.toZGraph Δ1 Δ2 G.degrees σz b c hbc
    refine ⟨by omega, ?_⟩
    -- size bound at b
    have hk := key_state G (Xq + b.2) (Xx + b.1) Xz hb1 hb2
    rw [← resid_eq] at hk
    have hu' : ((unsat (G.alg1Resid σz b)) : ℝ) ≤ unsat σz := by exact_mod_cast hu
    have hq0 : (0 : ℝ) ≤ wt (Xq + b.2) := Nat.cast_nonneg _
    have hx0 : (0 : ℝ) ≤ wt (Xx + b.1) := Nat.cast_nonneg _
    have hE : Δ1 * (wt (Xq + b.2) : ℝ) + Δ2 * wt (Xx + b.1) ≤ 4 / 3 * ((unsat σz : ℝ) + wt Xz) := by
      have h34 : (3 / 4 : ℝ) ≤ 1 - 2 * ε := by linarith
      have hE0 : 0 ≤ Δ1 * (wt (Xq + b.2) : ℝ) + Δ2 * wt (Xx + b.1) := by positivity
      nlinarith
    rcases hbc with ⟨r, _, rfl⟩ | ⟨j, _, rfl⟩
    · refine ⟨hb1, ?_⟩
      have hm : 0 < m := Fin.pos r
      have hw : wt (Xx + Function.update b.1 r (b.1 r + 1)) ≤ wt (Xx + b.1) + 1 := by
        rw [upd_eq, ← add_assoc]; exact wt_flip _ _
      have hwR : (wt (Xx + Function.update b.1 r (b.1 r + 1)) : ℝ) ≤ wt (Xx + b.1) + 1 := by
        exact_mod_cast hw
      have h2 : (wt (Xx + b.1) : ℝ) ≤ 4 / 3 * ((unsat σz : ℝ) + wt Xz) / Δ2 := by
        rw [le_div_iff₀ hD2]; nlinarith
      have := M2 hm
      simp only
      linarith
    · refine ⟨?_, hb2⟩
      have hn : 0 < n := Fin.pos j
      have hw : wt (Xq + Function.update b.2 j (b.2 j + 1)) ≤ wt (Xq + b.2) + 1 := by
        rw [upd_eq, ← add_assoc]; exact wt_flip _ _
      have hwR : (wt (Xq + Function.update b.2 j (b.2 j + 1)) : ℝ) ≤ wt (Xq + b.2) + 1 := by
        exact_mod_cast hw
      have h2 : (wt (Xq + b.2) : ℝ) ≤ 4 / 3 * ((unsat σz : ℝ) + wt Xz) / Δ1 := by
        rw [le_div_iff₀ hD1]; nlinarith
      have := M1 hn
      simp only
      linarith

lemma final_run {Δ1 Δ2 : ℕ} {η1 η2 ε : ℝ} (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (hε : ε ≤ 1 / 8)
    (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hI1 : (wt Xq : ℝ) ≤ η1 * n) (hI2 : (wt Xx : ℝ) ≤ η2 * m)
    (M1 : 0 < n → 4 / 3 * ((unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz) / Δ1 + 1 ≤ η1 * n)
    (M2 : 0 < m → 4 / 3 * ((unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz) / Δ2 + 1 ≤ η2 * m)
    (s : ZGraph.Alg1State n m)
    (hs : Relation.ReflTransGen (G.alg1Step (G.sigmaZ Xx Xq Xz)) (0, 0) s)
    (hst : G.alg1Stopped (G.sigmaZ Xx Xq Xz) s) :
    (1 / 4 - ε) * (Δ1 * (wt (Xq + s.2) : ℝ) + Δ2 * wt (Xx + s.1)) ≤ wt Xz := by
  obtain ⟨_, hs1, hs2⟩ := run_inv hΔ1 hΔ2 hε G Xq Xx Xz hI1 hI2 M1 M2 s hs
  have hk := key_state G (Xq + s.2) (Xx + s.1) Xz hs1 hs2
  set σ' := G.sigmaZ (Xx + s.1) (Xq + s.2) Xz with hσ'
  have hres : G.alg1Resid (G.sigmaZ Xx Xq Xz) s = σ' := resid_eq G.toZGraph Xq Xx Xz s
  have hstuck : (∀ r, ¬ G.qualR2 σ' r) ∧ ∀ j, ¬ G.qualR1 σ' j := by
    unfold ZGraph.alg1Stopped at hst
    rw [hres] at hst
    rcases hst with h0 | h
    · constructor
      · intro r hq
        unfold ZGraph.qualR2 at hq
        rw [h0] at hq
        simp at hq
      · intro j hq
        unfold ZGraph.qualR1 at hq
        rw [h0] at hq
        simp at hq
    · exact h
  have hsb := stuck_bound G.toZGraph G.degrees (Xq + s.2) (Xx + s.1) Xz hstuck
  have hsbR : 2 * (unsat σ' : ℝ) ≤ Δ1 * wt (Xq + s.2) + Δ2 * wt (Xx + s.1) + 2 * wt Xz := by
    exact_mod_cast hsb
  have hE0 : 0 ≤ Δ1 * (wt (Xq + s.2) : ℝ) + Δ2 * wt (Xx + s.1) := by positivity
  nlinarith


lemma only_zero (G : ZGraph n m) (s : ZGraph.Alg1State n m)
    (hs : Relation.ReflTransGen (G.alg1Step (G.sigmaZ 0 0 0)) (0, 0) s) : s = (0, 0) := by
  rcases Relation.ReflTransGen.cases_head hs with h | ⟨c, hc, _⟩
  · exact h.symm
  · exfalso
    have h0 : G.alg1Resid (G.sigmaZ 0 0 0) (0, 0) = 0 := by
      simp [ZGraph.alg1Resid, ZGraph.sigmaZ]
    rcases hc with ⟨r, hq, _⟩ | ⟨j, hq, _⟩
    · unfold ZGraph.qualR2 at hq; rw [h0] at hq; simp at hq
    · unfold ZGraph.qualR1 at hq; rw [h0] at hq; simp at hq

lemma seq_core {Δ1 Δ2 : ℕ} {η1 η2 ε : ℝ} (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (hε : ε ≤ 1 / 8)
    (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (hI1 : (wt Xq : ℝ) ≤ η1 * n) (hI2 : (wt Xx : ℝ) ≤ η2 * m)
    (hu1 : ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) → 0 < n →
      4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ1 + 1 ≤ η1 * n)
    (hu2 : ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) → 0 < m →
      4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ2 + 1 ≤ η2 * m)
    (s : ZGraph.Alg1State n m)
    (hs : Relation.ReflTransGen (G.alg1Step (G.sigmaZ Xx Xq Xz)) (0, 0) s)
    (hst : G.alg1Stopped (G.sigmaZ Xx Xq Xz) s) :
    (1 / 4 - ε) * (Δ1 * (wt (Xq + s.2) : ℝ) + Δ2 * wt (Xx + s.1)) ≤ wt Xz := by
  by_cases h0 : Xq = 0 ∧ Xx = 0 ∧ Xz = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    have := only_zero G.toZGraph s hs
    subst this
    have e : wt (0 : Fin n → ZMod 2) = 0 := by simp [wt]
    have e' : wt (0 : Fin m → ZMod 2) = 0 := by simp [wt]
    simp [e, e']
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  have hU := U_bound G.toZGraph Δ1 Δ2 G.degrees Xq Xx Xz
  have hUR : (unsat (G.sigmaZ Xx Xq Xz) : ℝ) ≤ Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + wt Xz := by
    have : unsat (G.sigmaZ Xx Xq Xz) ≤ Δ1 * wt Xq + Δ2 * wt Xx + wt Xz := hU
    exact_mod_cast this
  have hle : (unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz ≤ Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz := by
    linarith
  apply final_run hΔ1 hΔ2 hε G Xq Xx Xz hI1 hI2 _ _ s hs hst
  · intro hn
    have := hu1 h0 hn
    have : 4 / 3 * ((unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz) / Δ1 ≤
        4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ1 := by
      apply div_le_div_of_nonneg_right _ hD1.le; linarith
    linarith
  · intro hm
    have := hu2 h0 hm
    have : 4 / 3 * ((unsat (G.sigmaZ Xx Xq Xz) : ℝ) + wt Xz) / Δ2 ≤
        4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ2 := by
      apply div_le_div_of_nonneg_right _ hD2.le; linarith
    linarith

end R51

open L53 R51 in
lemma out51 {n m Δ1 Δ2 : ℕ} {η1 η2 ε : ℝ} (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (hε : ε ≤ 1 / 8)
    (G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε) (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2)
    (s : ZGraph.Alg1State n m)
    (hE : (1 / 4 - ε) * (Δ1 * (wt (Xq + s.2) : ℝ) + Δ2 * wt (Xx + s.1)) ≤ wt Xz) :
    (wt (G.toZGraph.xRes Xx Xq + (G.toZGraph.A.transpose.mulVec s.1 + s.2)) : ℝ) ≤
      (n : ℝ) / m * Δ1 * (8 * wt Xz / Δ2) + 8 * wt Xz / Δ1 := by
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  have e : G.toZGraph.xRes Xx Xq + (G.toZGraph.A.transpose.mulVec s.1 + s.2) =
      G.toZGraph.A.transpose.mulVec (Xx + s.1) + (Xq + s.2) := by
    simp only [ZGraph.xRes, Matrix.mulVec_add]; abel
  rw [e]
  have h1 := wt_add_le (G.toZGraph.A.transpose.mulVec (Xx + s.1)) (Xq + s.2)
  have h1R : (wt (G.toZGraph.A.transpose.mulVec (Xx + s.1) + (Xq + s.2)) : ℝ) ≤
      wt (G.toZGraph.A.transpose.mulVec (Xx + s.1)) + wt (Xq + s.2) := by exact_mod_cast h1
  have h2 := wt_mulVec G.toZGraph Δ1 Δ2 G.degrees (Xx + s.1)
  have ha0 : (0 : ℝ) ≤ wt (Xq + s.2) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ wt (Xx + s.1) := Nat.cast_nonneg _
  have hE8 : Δ1 * (wt (Xq + s.2) : ℝ) + Δ2 * wt (Xx + s.1) ≤ 8 * wt Xz := by
    have h18 : (1 / 8 : ℝ) ≤ 1 / 4 - ε := by linarith
    have hE0 : 0 ≤ Δ1 * (wt (Xq + s.2) : ℝ) + Δ2 * wt (Xx + s.1) := by positivity
    nlinarith
  have hb : (wt (Xx + s.1) : ℝ) ≤ 8 * wt Xz / Δ2 := by
    rw [le_div_iff₀ hD2]; nlinarith
  have ha : (wt (Xq + s.2) : ℝ) ≤ 8 * wt Xz / Δ1 := by
    rw [le_div_iff₀ hD1]; nlinarith
  have hnm0 : 0 ≤ (n : ℝ) / m * Δ1 := by positivity
  have h3 : (n : ℝ) / m * Δ1 * wt (Xx + s.1) ≤ (n : ℝ) / m * Δ1 * (8 * wt Xz / Δ2) :=
    mul_le_mul_of_nonneg_left hb hnm0
  linarith

open L53 R51 in
set_option maxHeartbeats 4000000 in
theorem solution51 (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε : ε ≤ 1 / 8) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε,
      ∀ (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2),
        (wt Xq : ℝ) < α * n → (wt Xx : ℝ) < β * m → (wt Xz : ℝ) < γ * m →
        ∀ out : Fin n → ZMod 2,
          G.toZGraph.Alg1Output (G.toZGraph.sigmaZ Xx Xq Xz) out →
          (wt (G.toZGraph.xRes Xx Xq + out) : ℝ) ≤
            (n : ℝ) / m * Δ1 * (8 * wt Xz / Δ2) + 8 * wt Xz / Δ1 := by
  have hD1 : (0 : ℝ) < Δ1 := by exact_mod_cast hΔ1
  have hD2 : (0 : ℝ) < Δ2 := by exact_mod_cast hΔ2
  have hD1' : (1 : ℝ) ≤ Δ1 := by exact_mod_cast hΔ1
  have hD2' : (1 : ℝ) ≤ Δ2 := by exact_mod_cast hΔ2
  by_cases hρ : 0 < ρ
  · refine ⟨min (η1 / 8) (η2 / (8 * Δ1 * ρ)),
      min (min (η2 / (8 * Δ2)) (η1 * Δ1 * ρ / (8 * Δ2))) (ρ * η1 / 2),
      min (min (η2 / 16) (η1 * Δ1 * ρ / 16)) (ρ * η1 / 2), by positivity, by positivity,
      by positivity, ?_⟩
    intro n m hnm G Xq Xx Xz hq hx hz out hout
    obtain ⟨s, hs, hst, rfl⟩ := hout
    apply out51 hΔ1 hΔ2 hε G Xq Xx Xz s
    set α := min (η1 / 8) (η2 / (8 * Δ1 * ρ)) with hα
    set β := min (min (η2 / (8 * Δ2)) (η1 * Δ1 * ρ / (8 * Δ2))) (ρ * η1 / 2) with hβ
    set γ := min (min (η2 / 16) (η1 * Δ1 * ρ / 16)) (ρ * η1 / 2) with hγ
    have hα1 : α ≤ η1 / 8 := min_le_left _ _
    have hα2 : α ≤ η2 / (8 * Δ1 * ρ) := min_le_right _ _
    have hβ1 : β ≤ η2 / (8 * Δ2) := le_trans (min_le_left _ _) (min_le_left _ _)
    have hβ2 : β ≤ η1 * Δ1 * ρ / (8 * Δ2) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hβ3 : β ≤ ρ * η1 / 2 := min_le_right _ _
    have hγ1 : γ ≤ η2 / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hγ2 : γ ≤ η1 * Δ1 * ρ / 16 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hγ3 : γ ≤ ρ * η1 / 2 := min_le_right _ _
    have hα0 : 0 < α := by positivity
    have hβ0 : 0 < β := by positivity
    have hγ0 : 0 < γ := by positivity
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hq0 : (0 : ℝ) ≤ wt Xq := Nat.cast_nonneg _
    have hx0 : (0 : ℝ) ≤ wt Xx := Nat.cast_nonneg _
    have hz0 : (0 : ℝ) ≤ wt Xz := Nat.cast_nonneg _
    -- key products
    have kα1 : α * n ≤ η1 / 8 * n := mul_le_mul_of_nonneg_right hα1 hn0
    have kα2 : Δ1 * (α * n) ≤ η2 / 8 * m := by
      have : Δ1 * (α * n) = (Δ1 * ρ * α) * m := by rw [hnm]; ring
      rw [this]
      have h' : Δ1 * ρ * α ≤ η2 / 8 := by
        have := mul_le_mul_of_nonneg_left hα2 (by positivity : (0 : ℝ) ≤ Δ1 * ρ)
        calc Δ1 * ρ * α ≤ Δ1 * ρ * (η2 / (8 * Δ1 * ρ)) := this
          _ = η2 / 8 := by field_simp
      exact mul_le_mul_of_nonneg_right h' hm0
    have kβ1 : Δ2 * (β * m) ≤ η2 / 8 * m := by
      have h' : Δ2 * β ≤ η2 / 8 := by
        have := mul_le_mul_of_nonneg_left hβ1 hD2.le
        calc Δ2 * β ≤ Δ2 * (η2 / (8 * Δ2)) := this
          _ = η2 / 8 := by field_simp
      nlinarith
    have kβ2 : Δ2 * (β * m) ≤ η1 * Δ1 / 8 * n := by
      have h' : Δ2 * β ≤ η1 * Δ1 * ρ / 8 := by
        have := mul_le_mul_of_nonneg_left hβ2 hD2.le
        calc Δ2 * β ≤ Δ2 * (η1 * Δ1 * ρ / (8 * Δ2)) := this
          _ = η1 * Δ1 * ρ / 8 := by field_simp
      have : η1 * Δ1 / 8 * n = η1 * Δ1 * ρ / 8 * m := by rw [hnm]; ring
      rw [this]; nlinarith
    have kγ1 : 2 * (γ * m) ≤ η2 / 8 * m := by nlinarith
    have kγ2 : 2 * (γ * m) ≤ η1 * Δ1 / 8 * n := by
      have : η1 * Δ1 / 8 * n = η1 * Δ1 * ρ / 8 * m := by rw [hnm]; ring
      rw [this]; nlinarith
    have kβ3 : β * m ≤ η1 / 2 * n := by
      have : η1 / 2 * n = ρ * η1 / 2 * m := by rw [hnm]; ring
      rw [this]; nlinarith
    have kγ3 : γ * m ≤ η1 / 2 * n := by
      have : η1 / 2 * n = ρ * η1 / 2 * m := by rw [hnm]; ring
      rw [this]; nlinarith
    have kβ4 : β * m ≤ η2 / 8 * m := by
      have : β ≤ η2 / 8 := le_trans hβ1 (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
      nlinarith
    have kγ4 : γ * m ≤ η2 / 8 * m := by nlinarith
    have kα3 : α * n ≤ η2 / 8 * m := by
      have : α * n ≤ Δ1 * (α * n) := by nlinarith
      linarith
    -- the sum S
    have hS2 : Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz ≤ 3 / 8 * η2 * m := by
      have h1 : Δ1 * (wt Xq : ℝ) ≤ Δ1 * (α * n) := mul_le_mul_of_nonneg_left hq.le hD1.le
      have h2 : Δ2 * (wt Xx : ℝ) ≤ Δ2 * (β * m) := mul_le_mul_of_nonneg_left hx.le hD2.le
      linarith
    have hS1 : Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz ≤ 3 / 8 * η1 * Δ1 * n := by
      have h1 : Δ1 * (wt Xq : ℝ) ≤ Δ1 * (α * n) := mul_le_mul_of_nonneg_left hq.le hD1.le
      have h1' : Δ1 * (α * n) ≤ Δ1 * (η1 / 8 * n) := mul_le_mul_of_nonneg_left kα1 hD1.le
      have h2 : Δ2 * (wt Xx : ℝ) ≤ Δ2 * (β * m) := mul_le_mul_of_nonneg_left hx.le hD2.le
      nlinarith
    -- largeness
    have hlarge : ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) → 1 ≤ η1 / 2 * n ∧ 1 ≤ η2 / 2 * m := by
      intro h
      by_cases h1 : Xq = 0
      · by_cases h2 : Xx = 0
        · have h3 : Xz ≠ 0 := fun h3 => h ⟨h1, h2, h3⟩
          have := wt_pos Xz h3
          have hw : (1 : ℝ) ≤ wt Xz := by exact_mod_cast this
          constructor <;> nlinarith
        · have := wt_pos Xx h2
          have hw : (1 : ℝ) ≤ wt Xx := by exact_mod_cast this
          constructor <;> nlinarith
      · have := wt_pos Xq h1
        have hw : (1 : ℝ) ≤ wt Xq := by exact_mod_cast this
        constructor <;> nlinarith
    apply seq_core hΔ1 hΔ2 hε G Xq Xx Xz (by nlinarith) (by nlinarith) _ _ s hs hst
    · intro h _
      obtain ⟨l1, _⟩ := hlarge h
      have : 4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ1 ≤ η1 / 2 * n := by
        rw [div_le_iff₀ hD1]; nlinarith
      linarith
    · intro h _
      obtain ⟨_, l2⟩ := hlarge h
      have : 4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ2 ≤ η2 / 2 * m := by
        rw [div_le_iff₀ hD2]; nlinarith
      linarith
  · push_neg at hρ
    refine ⟨1, η2 / (8 * Δ2), η2 / 16, one_pos, by positivity, by positivity, ?_⟩
    intro n m hnm G Xq Xx Xz hq hx hz out hout
    obtain ⟨s, hs, hst, rfl⟩ := hout
    apply out51 hΔ1 hΔ2 hε G Xq Xx Xz s
    have hn : n = 0 := by
      have : (n : ℝ) ≤ 0 := by rw [hnm]; exact mul_nonpos_of_nonpos_of_nonneg hρ (Nat.cast_nonneg m)
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    subst hn
    have hq0 : wt Xq = 0 := by simp [wt]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hx0 : (0 : ℝ) ≤ wt Xx := Nat.cast_nonneg _
    have hz0 : (0 : ℝ) ≤ wt Xz := Nat.cast_nonneg _
    have kβ : Δ2 * (wt Xx : ℝ) ≤ η2 / 8 * m := by
      have : Δ2 * (wt Xx : ℝ) ≤ Δ2 * (η2 / (8 * Δ2) * m) := mul_le_mul_of_nonneg_left hx.le hD2.le
      have e : Δ2 * (η2 / (8 * Δ2) * m) = η2 / 8 * m := by field_simp
      linarith
    have hlarge : ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) → 1 ≤ η2 / 2 * m := by
      intro h
      have h1 : Xq = 0 := funext (fun i => i.elim0)
      by_cases h2 : Xx = 0
      · have h3 : Xz ≠ 0 := fun h3 => h ⟨h1, h2, h3⟩
        have := wt_pos Xz h3
        have hw : (1 : ℝ) ≤ wt Xz := by exact_mod_cast this
        nlinarith
      · have := wt_pos Xx h2
        have hw : (1 : ℝ) ≤ wt Xx := by exact_mod_cast this
        have : (wt Xx : ℝ) ≤ Δ2 * wt Xx := by nlinarith
        nlinarith
    apply seq_core hΔ1 hΔ2 hε G Xq Xx Xz (by rw [hq0]; simp) _ _ _ s hs hst
    · have : (wt Xx : ℝ) ≤ Δ2 * wt Xx := by nlinarith
      nlinarith
    · intro _ hn; exact absurd hn (lt_irrefl 0)
    · intro h _
      have l2 := hlarge h
      have : 4 / 3 * (Δ1 * (wt Xq : ℝ) + Δ2 * wt Xx + 2 * wt Xz) / Δ2 ≤ η2 / 2 * m := by
        rw [div_le_iff₀ hD2, hq0]; push_cast; nlinarith
      linarith

/-- **Lemma 5.1** (arXiv:2603.04543v2, p. 25). Consider the quantum error-reduction code built
from an `(n, m, Δ1, Δ2, η1, η2, ε, ε)` lossless Z-graph with `ε ≤ 1/8`. There are constants
`α, β, γ > 0` (depending only on `n/m = ρ`, `Δ1`, `Δ2`, `η1`, `η2`, `ε`) such that whenever the X
errors satisfy `|Xq| < αn` (69), `|Xx| < βm` (70), `|Xz| < γm` (71), every run of the sequential
error-reduction algorithm for X errors (Algorithm 1, stopping rule corrected) on
`σz = D·Xx + B·Xq + Xz` outputs `X̃Res` with
`|XRes + X̃Res| ≤ (n/m) Δ1 · 8|Xz|/Δ2 + 8|Xz|/Δ1` (72). -/
theorem solution (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε : ε ≤ 1 / 8) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε,
      ∀ (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2),
        (wt Xq : ℝ) < α * n → (wt Xx : ℝ) < β * m → (wt Xz : ℝ) < γ * m →
        ∀ out : Fin n → ZMod 2,
          G.toZGraph.Alg1Output (G.toZGraph.sigmaZ Xx Xq Xz) out →
          (wt (G.toZGraph.xRes Xx Xq + out) : ℝ) ≤
            (n : ℝ) / m * Δ1 * (8 * wt Xz / Δ2) + 8 * wt Xz / Δ1 :=
  solution51 Δ1 Δ2 hΔ1 hΔ2 η1 η2 ε ρ hη1 hη2 hε
