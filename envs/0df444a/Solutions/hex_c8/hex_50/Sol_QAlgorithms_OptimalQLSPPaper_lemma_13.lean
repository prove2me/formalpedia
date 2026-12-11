-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T20:26:22.535831+00:00
-- url     : https://prove2.me/submissions/43235d19-2c6c-4448-bb1e-4335daf94f70

import Mathlib
import Definitions.hex_56.hex_b7.Def_QAlgorithms_OptimalQLSPPaper_HistorySystem
import Definitions.hex_fb.hex_6a.Def_QAlgorithms_OptimalQLSPPaper_SearchParity

set_option autoImplicit false

open scoped Matrix
open QAlgorithms QAlgorithms.OptimalQLSPPaper

namespace Lemma13Proof

private def eVec {α : Type*} [DecidableEq α] (q : α) : α → ℂ :=
  fun p => if p = q then 1 else 0

private lemma mulVec_eVec {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (q : α) :
    M *ᵥ eVec q = fun p => M p q := by
  ext p
  simp [Matrix.mulVec, dotProduct, eVec]

private lemma kronecker_apply_prod {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ)
    (x : l × n) (y : m × p) :
    Matrix.kronecker A B x y = A x.1 y.1 * B x.2 y.2 := rfl

private lemma lrDomain_existsUnique {D : ℕ} {z : Fin D → Bool} (hz : z ∈ lrDomain D) :
    ∃ σ : Fin D, ∀ j : Fin D, z j = true ↔ j = σ := by
  rw [lrDomain, Finset.mem_filter] at hz
  obtain ⟨σ, hσ⟩ := Finset.card_eq_one.mp hz.2
  refine ⟨σ, fun j => ?_⟩
  have hmem := Finset.ext_iff.mp hσ j
  simpa [Finset.mem_filter, Finset.mem_singleton] using hmem

private lemma lrValue_eq_decide {D : ℕ} {z : Fin D → Bool} {σ : Fin D}
    (hσ : ∀ j : Fin D, z j = true ↔ j = σ) :
    lrValue z = decide (D / 2 ≤ σ.val) := by
  unfold lrValue
  by_cases h : D / 2 ≤ σ.val
  · have hex : ∃ j : Fin D, z j = true ∧ D / 2 ≤ j.val := ⟨σ, (hσ σ).mpr rfl, h⟩
    simp [hex, h]
  · have hnex : ¬ ∃ j : Fin D, z j = true ∧ D / 2 ≤ j.val := by
      rintro ⟨j, hj1, hj2⟩
      rw [(hσ j).mp hj1] at hj2
      exact h hj2
    simp [hnex, h]

private lemma shift_kron_mulVec {D : ℕ} (hD : 2 ≤ D) {z : Fin D → Bool} {σ : Fin D}
    (hσ : ∀ j : Fin D, z j = true ↔ j = σ) (k : Fin D) (a : Bool) :
    Matrix.kronecker (shiftFromString z) (1 : Matrix Bool Bool ℂ) *ᵥ eVec (k, a) =
      eVec (k + σ, a) := by
  have : NeZero D := ⟨by omega⟩
  rw [mulVec_eVec]
  ext ⟨r, b⟩
  rw [kronecker_apply_prod]
  simp only [shiftFromString, Matrix.of_apply, Matrix.one_apply, eVec, Prod.mk.injEq]
  have hz : z (r - k) = true ↔ r = k + σ := by
    rw [hσ (r - k), sub_eq_iff_eq_add, add_comm]
  have hzs : z σ = true := (hσ σ).mpr rfl
  by_cases hr : r = k + σ <;> by_cases hb : b = a <;> simp [hz, hzs, hr, hb]

private lemma msbGate_mulVec {D : ℕ} (k : Fin D) (a : Bool) :
    msbGate D *ᵥ eVec (k, a) = eVec (k, xor a (decide (D / 2 ≤ k.val))) := by
  rw [mulVec_eVec]
  ext ⟨r, b⟩
  simp only [msbGate, Matrix.of_apply, eVec, Prod.mk.injEq]

private lemma shiftConj_kron_mulVec {D : ℕ} (hD : 2 ≤ D) {z : Fin D → Bool} {σ : Fin D}
    (hσ : ∀ j : Fin D, z j = true ↔ j = σ) (a : Bool) :
    Matrix.kronecker (shiftFromString z)ᴴ (1 : Matrix Bool Bool ℂ) *ᵥ eVec (σ, a) =
      eVec (⟨0, by omega⟩, a) := by
  have : NeZero D := ⟨by omega⟩
  rw [mulVec_eVec]
  ext ⟨r, b⟩
  rw [kronecker_apply_prod]
  simp only [Matrix.conjTranspose_apply, shiftFromString, Matrix.of_apply, Matrix.one_apply,
    eVec, Prod.mk.injEq]
  have hz : z (σ - r) = true ↔ r = ⟨0, by omega⟩ := by
    rw [hσ (σ - r), sub_eq_iff_eq_add]
    change σ = σ + r ↔ r = (0 : Fin D)
    rw [eq_comm, add_eq_left]
  have hzs : z σ = true := (hσ σ).mpr rfl
  by_cases hr : r = ⟨0, by omega⟩ <;> by_cases hb : b = a <;> simp [hz, hzs, hr, hb]

private lemma frdBlock_mulVec {R D : ℕ} (hD : 2 ≤ D) {y : Fin R × Fin D → Bool}
    (hy : y ∈ frdDomain R D) (r : ℕ) (hr : r < R) (a : Bool) :
    frdGates y ⟨3 * r + 2, by omega⟩ *ᵥ
      (frdGates y ⟨3 * r + 1, by omega⟩ *ᵥ
        (frdGates y ⟨3 * r, by omega⟩ *ᵥ eVec (⟨0, by omega⟩, a))) =
      eVec (⟨0, by omega⟩, xor a (lrValue fun j => y (⟨r, hr⟩, j))) := by
  have : NeZero D := ⟨by omega⟩
  rw [frdDomain, Finset.mem_filter] at hy
  obtain ⟨σ, hσ⟩ := lrDomain_existsUnique (hy.2 ⟨r, hr⟩)
  have hval := lrValue_eq_decide hσ
  have hg0 : frdGates y ⟨3 * r, by omega⟩ =
      Matrix.kronecker (shiftFromString fun j => y (⟨r, hr⟩, j)) 1 := by
    unfold frdGates
    have hdiv : (⟨(3 * r) / 3, by omega⟩ : Fin R) = ⟨r, hr⟩ := by
      apply Fin.ext; dsimp; omega
    have hmod : (3 * r) % 3 = 0 := by omega
    rw [if_pos hmod, hdiv]
  have hg1 : frdGates y ⟨3 * r + 1, by omega⟩ = msbGate D := by
    unfold frdGates
    dsimp
    rw [if_neg (by omega), if_pos (by omega)]
  have hg2 : frdGates y ⟨3 * r + 2, by omega⟩ =
      Matrix.kronecker (shiftFromString fun j => y (⟨r, hr⟩, j))ᴴ 1 := by
    unfold frdGates
    dsimp
    have hdiv : (⟨(3 * r + 2) / 3, by omega⟩ : Fin R) = ⟨r, hr⟩ := by
      apply Fin.ext; dsimp; omega
    rw [if_neg (by omega), if_neg (by omega), hdiv]
  have hzero : (⟨0, by omega⟩ : Fin D) + σ = σ := zero_add σ
  rw [hg0, hg1, hg2, shift_kron_mulVec hD hσ, hzero, msbGate_mulVec, ← hval,
    shiftConj_kron_mulVec hD hσ]

private lemma list_take_succ_eq_append {α : Type*} (l : List α) (k : ℕ) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]] := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons a t => rfl
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons a t =>
      simp only [List.length_cons] at hk
      dsimp [List.take]
      rw [ih t (by omega)]

private lemma frdGates_prefix_foldl {R D : ℕ} (hD : 2 ≤ D) {y : Fin R × Fin D → Bool}
    (hy : y ∈ frdDomain R D) (r : ℕ) (hr : r ≤ R) :
    ((List.ofFn (frdGates y)).take (3 * r)).foldl (fun v g => g *ᵥ v)
        (eVec (⟨0, by omega⟩, false)) =
      eVec (⟨0, by omega⟩,
        ((List.finRange R).take r).foldl (fun acc i => xor acc (lrValue fun j => y (i, j))) false) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ R := by omega
    have hrlt : r < R := by omega
    have hlenG : (List.ofFn (frdGates y)).length = 3 * R := List.length_ofFn
    have hlenF : (List.finRange R).length = R := List.length_finRange
    have ht0 := list_take_succ_eq_append (List.ofFn (frdGates y)) (3 * r) (by omega)
    have ht1 := list_take_succ_eq_append (List.ofFn (frdGates y)) (3 * r + 1) (by omega)
    have ht2 := list_take_succ_eq_append (List.ofFn (frdGates y)) (3 * r + 2) (by omega)
    have htF := list_take_succ_eq_append (List.finRange R) r (by omega)
    have h3 : 3 * (r + 1) = 3 * r + 2 + 1 := by omega
    rw [h3, ht2, ht1, ht0, htF]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn,
      List.getElem_finRange]
    rw [ih hr']
    exact frdBlock_mulVec hD hy r hrlt _

private lemma finRotate_ne_self {n : ℕ} (hn : 1 < n) (t : Fin n) : finRotate n t ≠ t := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_apply, Fin.val_add, Fin.val_one'] at hv
  have ht := t.isLt
  have hmod1 : 1 % n = 1 := Nat.mod_eq_of_lt hn
  rw [hmod1] at hv
  by_cases h1 : t.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · have heq : t.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv; omega

private lemma finRotate_symm_ne_self {n : ℕ} (hn : 1 < n) (t : Fin n) :
    (finRotate n).symm t ≠ t := by
  intro h
  have h2 := congrArg (finRotate n) h
  rw [Equiv.apply_symm_apply] at h2
  exact finRotate_ne_self hn t h2.symm

private def isMsbStep (R : ℕ) (t : Fin (3 * (3 * R))) : Bool :=
  decide ((t.val < 3 * R ∧ t.val % 3 = 1) ∨
    (2 * (3 * R) ≤ t.val ∧ (3 * (3 * R) - 1 - t.val) % 3 = 1))

private def targetBool (R D : ℕ) (t : Fin (3 * (3 * R))) (j : Fin D) (a : Bool) : Bool :=
  if isMsbStep R t then xor a (decide (D / 2 ≤ j.val)) else a

private lemma xor_eq_iff_eq_xor (a b c : Bool) : a = xor b c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

private lemma stageGate_frdGates_nz_bool {R D : ℕ} (y : Fin R × Fin D → Bool)
    (t : Fin (3 * (3 * R))) (p q : Fin D × Bool)
    (hne : stageGate (frdGates y) t p q ≠ 0) :
    q.2 = targetBool R D t p.1 p.2 ∧ p.2 = targetBool R D t q.1 q.2 := by
  unfold stageGate at hne
  split_ifs at hne with ht1 ht2
  · have hnot2 : ¬ 2 * (3 * R) ≤ t.val := by omega
    unfold frdGates at hne
    split_ifs at hne with hm0 hm1
    · have himsb : isMsbStep R t = false := by
        unfold isMsbStep; simp [ht1, hm0, hnot2]
      rw [kronecker_apply_prod] at hne
      simp only [Matrix.one_apply, mul_ne_zero_iff] at hne
      have hpq : p.2 = q.2 := by
        by_contra h
        have hne2 := hne.2
        simp [h] at hne2
      simp [targetBool, himsb, hpq]
    · have himsb : isMsbStep R t = true := by
        unfold isMsbStep; simp [ht1, hm1]
      simp only [msbGate, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hne
      rcases hne with ⟨hpq1, hpq2⟩
      have hq2 : q.2 = xor p.2 (decide (D / 2 ≤ p.1.val)) := by
        rw [hpq1]; exact (xor_eq_iff_eq_xor p.2 q.2 _).mp hpq2
      simp only [targetBool, himsb, ↓reduceIte]
      exact ⟨hq2, by rw [hpq2]⟩
    · have himsb : isMsbStep R t = false := by
        unfold isMsbStep; simp [ht1, hm1, hnot2]
      rw [kronecker_apply_prod] at hne
      simp only [Matrix.one_apply, mul_ne_zero_iff] at hne
      have hpq : p.2 = q.2 := by
        by_contra h
        have hne2 := hne.2
        simp [h] at hne2
      simp [targetBool, himsb, hpq]
  · have himsb : isMsbStep R t = false := by
      unfold isMsbStep; simp [ht1]; omega
    simp only [Matrix.one_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
    have hpq : p.2 = q.2 := congrArg Prod.snd hne
    simp [targetBool, himsb, hpq]
  · have hge2 : 2 * (3 * R) ≤ t.val := by omega
    rw [Matrix.conjTranspose_apply] at hne
    have hne' : frdGates y ⟨3 * (3 * R) - 1 - t.val, by have := t.isLt; omega⟩ q p ≠ 0 := by
      intro h
      rw [h, star_zero] at hne
      exact hne rfl
    set g : ℕ := 3 * (3 * R) - 1 - t.val
    unfold frdGates at hne'
    split_ifs at hne' with hm0 hm1
    · have himsb : isMsbStep R t = false := by
        unfold isMsbStep; simp [ht1, hm0]
      rw [kronecker_apply_prod] at hne'
      simp only [Matrix.one_apply, mul_ne_zero_iff] at hne'
      have hpq : p.2 = q.2 := by
        by_contra h
        have hne2 := hne'.2
        simp [Ne.symm h] at hne2
      simp [targetBool, himsb, hpq]
    · have himsb : isMsbStep R t = true := by
        unfold isMsbStep; simp [hge2, hm1]
      simp only [msbGate, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not] at hne'
      rcases hne' with ⟨hqp1, hqp2⟩
      have hp2 : p.2 = xor q.2 (decide (D / 2 ≤ q.1.val)) := by
        rw [hqp1]; exact (xor_eq_iff_eq_xor q.2 p.2 _).mp hqp2
      simp only [targetBool, himsb, ↓reduceIte]
      exact ⟨by rw [hqp2], hp2⟩
    · have himsb : isMsbStep R t = false := by
        unfold isMsbStep; simp [ht1, hm1]
      rw [kronecker_apply_prod] at hne'
      simp only [Matrix.one_apply, mul_ne_zero_iff] at hne'
      have hpq : p.2 = q.2 := by
        by_contra h
        have hne2 := hne'.2
        simp [Ne.symm h] at hne2
      simp [targetBool, himsb, hpq]

private lemma historyA_offdiag_imp {R D : ℕ} (y : Fin R × Fin D → Bool) (kappa : ℝ)
    {p q : Fin (3 * (3 * R)) × (Fin D × Bool)}
    (hpq : p ≠ q) (hne : historyA (frdGates y) kappa p q ≠ 0) :
    p.1 = finRotate (3 * (3 * R)) q.1 ∧ stageGate (frdGates y) q.1 p.2 q.2 ≠ 0 := by
  unfold historyA at hne
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    if_neg hpq, zero_sub, mul_neg, neg_ne_zero, mul_ne_zero_iff] at hne
  have hU : historyU (frdGates y) p q ≠ 0 := hne.2.2
  unfold historyU at hU
  simp only [Matrix.of_apply] at hU
  by_cases hrot : p.1 = finRotate (3 * (3 * R)) q.1
  · rw [if_pos hrot] at hU
    exact ⟨hrot, hU⟩
  · rw [if_neg hrot] at hU
    exact False.elim (hU rfl)

private def rowLoc (R D : ℕ) (p : Fin (3 * (3 * R)) × (Fin D × Bool)) (l : Fin (D + 1)) :
    Fin (3 * (3 * R)) × (Fin D × Bool) :=
  if h : l.val < D then
    let tq := (finRotate (3 * (3 * R))).symm p.1
    (tq, (⟨l.val, h⟩, targetBool R D tq p.2.1 p.2.2))
  else p

private def colLoc (R D : ℕ) (p : Fin (3 * (3 * R)) × (Fin D × Bool)) (l : Fin (D + 1)) :
    Fin (3 * (3 * R)) × (Fin D × Bool) :=
  if h : l.val < D then
    let tq := finRotate (3 * (3 * R)) p.1
    (tq, (⟨l.val, h⟩, targetBool R D p.1 p.2.1 p.2.2))
  else p

private lemma rowLoc_injective {R D : ℕ} (hR : 0 < R)
    (p : Fin (3 * (3 * R)) × (Fin D × Bool)) :
    Function.Injective (rowLoc R D p) := by
  intro l1 l2 h
  unfold rowLoc at h
  split_ifs at h with h1 h2
  · exact Fin.ext (by simpa using congrArg (fun x => x.2.1.val) h)
  · exfalso
    exact finRotate_symm_ne_self (by omega) p.1 (congrArg Prod.fst h)
  · exfalso
    exact finRotate_symm_ne_self (by omega) p.1 (congrArg Prod.fst h).symm
  · exact Fin.ext (by omega)

private lemma colLoc_injective {R D : ℕ} (hR : 0 < R)
    (p : Fin (3 * (3 * R)) × (Fin D × Bool)) :
    Function.Injective (colLoc R D p) := by
  intro l1 l2 h
  unfold colLoc at h
  split_ifs at h with h1 h2
  · exact Fin.ext (by simpa using congrArg (fun x => x.2.1.val) h)
  · exfalso
    exact finRotate_ne_self (by omega) p.1 (congrArg Prod.fst h)
  · exfalso
    exact finRotate_ne_self (by omega) p.1 (congrArg Prod.fst h).symm
  · exact Fin.ext (by omega)

private lemma historyA_eq_of_stageGate_eq {R D : ℕ} {y y' : Fin R × Fin D → Bool}
    (kappa : ℝ) {p q : Fin (3 * (3 * R)) × (Fin D × Bool)}
    (hrot : p.1 = finRotate (3 * (3 * R)) q.1)
    (hstage : stageGate (frdGates y) q.1 p.2 q.2 = stageGate (frdGates y') q.1 p.2 q.2) :
    historyA (frdGates y) kappa p q = historyA (frdGates y') kappa p q := by
  simp only [historyA, Matrix.smul_apply, Matrix.sub_apply, historyU, Matrix.of_apply,
    if_pos hrot, hstage]

private lemma kronecker_shift_entry {D : ℕ} (y y' : Fin D → Bool) (p q : Fin D × Bool)
    (h : y (p.1 - q.1) = y' (p.1 - q.1)) :
    Matrix.kronecker (shiftFromString y) (1 : Matrix Bool Bool ℂ) p q =
      Matrix.kronecker (shiftFromString y') (1 : Matrix Bool Bool ℂ) p q := by
  change (if y (p.1 - q.1) = true then (1 : ℂ) else 0) * (1 : Matrix Bool Bool ℂ) p.2 q.2 =
    (if y' (p.1 - q.1) = true then (1 : ℂ) else 0) * (1 : Matrix Bool Bool ℂ) p.2 q.2
  rw [h]

private lemma kronecker_shiftConj_entry {D : ℕ} (y y' : Fin D → Bool) (p q : Fin D × Bool)
    (h : y (q.1 - p.1) = y' (q.1 - p.1)) :
    Matrix.kronecker (shiftFromString y)ᴴ (1 : Matrix Bool Bool ℂ) p q =
      Matrix.kronecker (shiftFromString y')ᴴ (1 : Matrix Bool Bool ℂ) p q := by
  change star (if y (q.1 - p.1) = true then (1 : ℂ) else 0) * (1 : Matrix Bool Bool ℂ) p.2 q.2 =
    star (if y' (q.1 - p.1) = true then (1 : ℂ) else 0) * (1 : Matrix Bool Bool ℂ) p.2 q.2
  rw [h]

private lemma frdGates_case0 {R D : ℕ} (y : Fin R × Fin D → Bool) {g : Fin (3 * R)}
    (hm : g.val % 3 = 0) :
    frdGates y g = Matrix.kronecker (shiftFromString fun j => y (⟨g.val / 3, by omega⟩, j)) 1 := by
  unfold frdGates; exact if_pos hm

private lemma frdGates_case1 {R D : ℕ} (y : Fin R × Fin D → Bool) {g : Fin (3 * R)}
    (hm0 : g.val % 3 ≠ 0) (hm1 : g.val % 3 = 1) :
    frdGates y g = msbGate D := by
  unfold frdGates; rw [if_neg hm0, if_pos hm1]

private lemma frdGates_case2 {R D : ℕ} (y : Fin R × Fin D → Bool) {g : Fin (3 * R)}
    (hm0 : g.val % 3 ≠ 0) (hm1 : g.val % 3 ≠ 1) :
    frdGates y g = Matrix.kronecker (shiftFromString fun j => y (⟨g.val / 3, by omega⟩, j))ᴴ 1 := by
  unfold frdGates; rw [if_neg hm0, if_neg hm1]

private lemma historyA_entry_dep {R D : ℕ} (kappa : ℝ)
    (p q : Fin (3 * (3 * R)) × (Fin D × Bool)) :
    ∃ k : Option (Fin R × Fin D), ∀ y y' : Fin R × Fin D → Bool,
      (∀ k0, k = some k0 → y k0 = y' k0) →
        historyA (frdGates y) kappa p q = historyA (frdGates y') kappa p q := by
  by_cases hrot : p.1 = finRotate (3 * (3 * R)) q.1
  · by_cases ht1 : q.1.val < 3 * R
    · let g : Fin (3 * R) := ⟨q.1.val, ht1⟩
      let i : Fin R := ⟨g.val / 3, by omega⟩
      by_cases hm0 : g.val % 3 = 0
      · refine ⟨some (i, p.2.1 - q.2.1), fun y y' hy => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
        have hybit : y (i, p.2.1 - q.2.1) = y' (i, p.2.1 - q.2.1) := hy _ rfl
        unfold stageGate
        rw [dif_pos ht1, dif_pos ht1, frdGates_case0 y hm0, frdGates_case0 y' hm0]
        exact kronecker_shift_entry _ _ p.2 q.2 hybit
      · by_cases hm1 : g.val % 3 = 1
        · refine ⟨none, fun y y' _ => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
          unfold stageGate
          rw [dif_pos ht1, dif_pos ht1, frdGates_case1 y hm0 hm1, frdGates_case1 y' hm0 hm1]
        · refine ⟨some (i, q.2.1 - p.2.1), fun y y' hy => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
          have hybit : y (i, q.2.1 - p.2.1) = y' (i, q.2.1 - p.2.1) := hy _ rfl
          unfold stageGate
          rw [dif_pos ht1, dif_pos ht1, frdGates_case2 y hm0 hm1, frdGates_case2 y' hm0 hm1]
          exact kronecker_shiftConj_entry _ _ p.2 q.2 hybit
    · by_cases ht2 : q.1.val < 2 * (3 * R)
      · refine ⟨none, fun y y' _ => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
        unfold stageGate
        rw [dif_neg ht1, dif_pos ht2, dif_neg ht1, dif_pos ht2]
      · let g : Fin (3 * R) := ⟨3 * (3 * R) - 1 - q.1.val, by have := q.1.isLt; omega⟩
        let i : Fin R := ⟨g.val / 3, by omega⟩
        by_cases hm0 : g.val % 3 = 0
        · refine ⟨some (i, q.2.1 - p.2.1), fun y y' hy => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
          have hybit : y (i, q.2.1 - p.2.1) = y' (i, q.2.1 - p.2.1) := hy _ rfl
          unfold stageGate
          rw [dif_neg ht1, dif_neg ht2, dif_neg ht1, dif_neg ht2]
          simp only [Matrix.conjTranspose_apply]
          rw [frdGates_case0 y hm0, frdGates_case0 y' hm0]
          exact congrArg star (kronecker_shift_entry _ _ q.2 p.2 hybit)
        · by_cases hm1 : g.val % 3 = 1
          · refine ⟨none, fun y y' _ => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
            unfold stageGate
            rw [dif_neg ht1, dif_neg ht2, dif_neg ht1, dif_neg ht2]
            simp only [Matrix.conjTranspose_apply]
            rw [frdGates_case1 y hm0 hm1, frdGates_case1 y' hm0 hm1]
          · refine ⟨some (i, p.2.1 - q.2.1), fun y y' hy => historyA_eq_of_stageGate_eq kappa hrot ?_⟩
            have hybit : y (i, p.2.1 - q.2.1) = y' (i, p.2.1 - q.2.1) := hy _ rfl
            unfold stageGate
            rw [dif_neg ht1, dif_neg ht2, dif_neg ht1, dif_neg ht2]
            simp only [Matrix.conjTranspose_apply]
            rw [frdGates_case2 y hm0 hm1, frdGates_case2 y' hm0 hm1]
            exact congrArg star (kronecker_shiftConj_entry _ _ q.2 p.2 hybit)
  · refine ⟨none, fun y y' _ => ?_⟩
    simp only [historyA, Matrix.smul_apply, Matrix.sub_apply, historyU, Matrix.of_apply,
      if_neg hrot]

end Lemma13Proof

theorem solution (R D : ℕ) (hR : 0 < R) (hD : 2 ≤ D) (hDeven : Even D) (kappa : ℝ) :
    (∀ y ∈ frdDomain R D,
      circuitApply (frdGates y) (fun p : Fin D × Bool => if p = (⟨0, by omega⟩, false) then 1 else 0) =
        fun p => if p = (⟨0, by omega⟩, frdValue y) then 1 else 0) ∧
    (∃ ν : Fin (3 * (3 * R)) × (Fin D × Bool) → Fin (D + 1) → Fin (3 * (3 * R)) × (Fin D × Bool),
      ∀ y ∈ frdDomain R D, (∀ p, Function.Injective (ν p)) ∧
        ∀ p q, historyA (frdGates y) kappa p q ≠ 0 → ∃ l, ν p l = q) ∧
    (∃ νcol : Fin (3 * (3 * R)) × (Fin D × Bool) → Fin (D + 1) → Fin (3 * (3 * R)) × (Fin D × Bool),
      ∀ y ∈ frdDomain R D, (∀ p, Function.Injective (νcol p)) ∧
        ∀ p q, historyA (frdGates y) kappa q p ≠ 0 → ∃ l, νcol p l = q) ∧
    ∀ p q, ∃ k : Option (Fin R × Fin D), ∀ y y' : Fin R × Fin D → Bool,
      (∀ k0, k = some k0 → y k0 = y' k0) →
        historyA (frdGates y) kappa p q = historyA (frdGates y') kappa p q := by
  have _ := hDeven
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have hpre := Lemma13Proof.frdGates_prefix_foldl hD hy R (le_refl R)
    have hlenG : (List.ofFn (frdGates y)).length ≤ 3 * R := by rw [List.length_ofFn]
    have hlenF : (List.finRange R).length ≤ R := by rw [List.length_finRange]
    rw [List.take_of_length_le hlenG, List.take_of_length_le hlenF] at hpre
    exact hpre
  · refine ⟨Lemma13Proof.rowLoc R D, fun y _ => ⟨Lemma13Proof.rowLoc_injective hR, ?_⟩⟩
    intro p q hne
    by_cases hpq : p = q
    · refine ⟨⟨D, Nat.lt_succ_self D⟩, ?_⟩
      simp [Lemma13Proof.rowLoc, hpq]
    · obtain ⟨hrot, hstage⟩ := Lemma13Proof.historyA_offdiag_imp y kappa hpq hne
      have hq1 : q.1 = (finRotate (3 * (3 * R))).symm p.1 := by
        rw [hrot, Equiv.symm_apply_apply]
      have hbool := (Lemma13Proof.stageGate_frdGates_nz_bool y q.1 p.2 q.2 hstage).1
      refine ⟨⟨q.2.1.val, Nat.lt_succ_of_lt q.2.1.isLt⟩, ?_⟩
      have hlt : q.2.1.val < D := q.2.1.isLt
      simp only [Lemma13Proof.rowLoc, hlt, ↓reduceDIte]
      refine Prod.ext hq1.symm (Prod.ext rfl ?_)
      rw [← hq1, ← hbool]
  · refine ⟨Lemma13Proof.colLoc R D, fun y _ => ⟨Lemma13Proof.colLoc_injective hR, ?_⟩⟩
    intro p q hne
    by_cases hqp : q = p
    · refine ⟨⟨D, Nat.lt_succ_self D⟩, ?_⟩
      simp [Lemma13Proof.colLoc, hqp]
    · obtain ⟨hrot, hstage⟩ := Lemma13Proof.historyA_offdiag_imp y kappa hqp hne
      have hbool := (Lemma13Proof.stageGate_frdGates_nz_bool y p.1 q.2 p.2 hstage).2
      refine ⟨⟨q.2.1.val, Nat.lt_succ_of_lt q.2.1.isLt⟩, ?_⟩
      have hlt : q.2.1.val < D := q.2.1.isLt
      simp only [Lemma13Proof.colLoc, hlt, ↓reduceDIte]
      refine Prod.ext hrot.symm (Prod.ext rfl hbool.symm)
  · exact Lemma13Proof.historyA_entry_dep kappa
