-- Prove2me | solution 1 for BddExp3SUM.coefficient_cap
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-28T21:26:15.043001+00:00
-- url     : https://prove2.me/submissions/fa4d8689-d656-4c1d-8252-30f40ddc8e8a

import Mathlib
import Definitions.hex_b0.hex_c2.Def_BddExp3SUM_Instance
import Definitions.hex_6f.hex_12.Def_BddExp3SUM_Hash
import Definitions.hex_ec.hex_3d.Def_BddExp3SUM_CoefficientSampler

namespace Sol_BX

open BddExp3SUM

/-- Bits as `Fin (2^C)`. -/
def bitsEquiv (C : ℕ) : (Fin C → Bool) ≃ Fin (2 ^ C) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma bitsEquiv_val {C : ℕ} (b : Fin C → Bool) :
    ((bitsEquiv C b : Fin (2 ^ C)) : ℕ) = attemptValue b := by
  simp only [bitsEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, attemptValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [Equiv.arrowCongr_apply, h] <;> rfl

lemma card_acc {C M : ℕ} (hM : M ≤ 2 ^ C) :
    (Finset.univ.filter fun b : Fin C → Bool => attemptValue b < M).card = M := by
  rw [← Fintype.card_subtype]
  refine Eq.trans ?_ (Fintype.card_fin_lt_of_le hM)
  exact Fintype.card_congr ((bitsEquiv C).subtypeEquiv (p := fun b => attemptValue b < M)
    (q := fun i : Fin (2 ^ C) => (i : ℕ) < M) (by intro b; simp [bitsEquiv_val]))

lemma card_acc_eq {C M : ℕ} [NeZero M] (hM : M ≤ 2 ^ C) (x : ZMod M) :
    (Finset.univ.filter fun b : Fin C → Bool =>
      attemptValue b < M ∧ (attemptValue b : ZMod M) = x).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(bitsEquiv C).symm ⟨x.val, lt_of_lt_of_le (ZMod.val_lt x) hM⟩, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [Equiv.eq_symm_apply, Fin.ext_iff, bitsEquiv_val]
  constructor
  · rintro ⟨h1, rfl⟩
    show attemptValue b = ((attemptValue b : ZMod M)).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1]
  · intro h
    simp only [h, ZMod.natCast_zmod_val, and_true]
    exact ZMod.val_lt x

/-- Accepted values of a list of attempts. -/
def accL (M C : ℕ) (l : List (Fin C → Bool)) : List (ZMod M) :=
  (l.filter fun b => decide (attemptValue b < M)).map fun b => (attemptValue b : ZMod M)

lemma accL_nil (M C : ℕ) : accL M C [] = [] := rfl

lemma accL_cons (M C : ℕ) (b : Fin C → Bool) (l : List (Fin C → Bool)) :
    accL M C (b :: l) =
      if attemptValue b < M then (attemptValue b : ZMod M) :: accL M C l else accL M C l := by
  unfold accL
  by_cases h : attemptValue b < M <;> simp [h]

/-- Counting sequences of length `n` whose list satisfies `Q`. -/
noncomputable def cnt {X : Type*} [Fintype X] (n : ℕ) (Q : List X → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Fin n → X => Q (List.ofFn a)).card

lemma cnt_eq {X : Type*} [Fintype X] (n : ℕ) (Q : List X → Prop)
    [DecidablePred fun a : Fin n → X => Q (List.ofFn a)] :
    cnt n Q = (Finset.univ.filter fun a : Fin n → X => Q (List.ofFn a)).card := by
  unfold cnt; congr

lemma cnt_congr {X : Type*} [Fintype X] (n : ℕ) {Q Q' : List X → Prop} (h : ∀ l, Q l ↔ Q' l) :
    cnt n Q = cnt n Q' := by
  have : Q = Q' := funext fun l => propext (h l)
  subst this; rfl

lemma cnt_false {X : Type*} [Fintype X] (n : ℕ) : cnt (X := X) n (fun _ => False) = 0 := by
  classical
  rw [cnt_eq]; simp

lemma cnt_succ {X : Type*} [Fintype X] (n : ℕ) (Q : List X → Prop) :
    cnt (n + 1) Q = ∑ b : X, cnt n (fun l => Q (b :: l)) := by
  classical
  simp only [cnt_eq, Finset.card_filter]
  rw [← Fintype.sum_prod_type' (fun b (a : Fin n → X) => if Q (b :: List.ofFn a) then 1 else 0)]
  rw [← (Fin.consEquiv (fun _ => X)).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

lemma length_filter_ofFn {X : Type*} : ∀ (n : ℕ) (a : Fin n → X) (p : X → Bool),
    ((List.ofFn a).filter p).length = (Finset.univ.filter fun i => p (a i) = true).card
  | 0, a, p => by simp
  | n + 1, a, p => by
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, ← length_filter_ofFn n,
      List.ofFn_succ, List.filter_cons]
    cases p (a 0) <;> simp; omega


lemma cnt_step {C M : ℕ} [NeZero M] (hM : M ≤ 2 ^ C) (n : ℕ) (x : ZMod M) (u : List (ZMod M)) :
    cnt (n + 1) (fun l => x :: u <+: accL M C l) =
      (2 ^ C - M) * cnt (X := Fin C → Bool) n (fun l => x :: u <+: accL M C l) +
        cnt (X := Fin C → Bool) n (fun l => u <+: accL M C l) := by
  classical
  rw [cnt_succ]
  have hterm : ∀ b : Fin C → Bool, cnt n (fun l => x :: u <+: accL M C (b :: l)) =
      (if attemptValue b < M ∧ (attemptValue b : ZMod M) = x then
        cnt (X := Fin C → Bool) n (fun l => u <+: accL M C l) else 0) +
      (if ¬ attemptValue b < M then
        cnt (X := Fin C → Bool) n (fun l => x :: u <+: accL M C l) else 0) := by
    intro b
    by_cases h1 : attemptValue b < M
    · simp only [accL_cons, h1, if_true, not_true_eq_false, if_false, true_and, add_zero,
        List.cons_prefix_cons]
      by_cases h2 : (attemptValue b : ZMod M) = x
      · simp only [h2, true_and, if_true]
      · simp only [h2, if_false]
        rw [← cnt_false (X := Fin C → Bool) n]
        exact cnt_congr n fun l => by simp [Ne.symm h2]
    · simp [accL_cons, h1]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, card_acc_eq hM x, one_mul]
  rw [add_comm]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun b : Fin C → Bool => attemptValue b < M)
  rw [card_acc hM, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [← h]; simp

lemma cnt_prefix {C M : ℕ} [NeZero M] (hM : M ≤ 2 ^ C) (n : ℕ) :
    ∀ w w' : List (ZMod M), w.length = w'.length →
      cnt (X := Fin C → Bool) n (fun l => w <+: accL M C l) =
        cnt (X := Fin C → Bool) n (fun l => w' <+: accL M C l) := by
  induction n with
  | zero =>
    intro w w' h
    match w, w' with
    | [], [] => rfl
    | x :: u, x' :: u' =>
      rw [cnt_eq, cnt_eq]
      simp [accL_nil]
    | [], _ :: _ => simp at h
    | _ :: _, [] => simp at h
  | succ n ih =>
    intro w w' h
    match w, w' with
    | [], [] => rfl
    | x :: u, x' :: u' =>
      rw [cnt_step hM, cnt_step hM, ih (x :: u) (x' :: u') h,
        ih u u' (by simpa using h)]
    | [], _ :: _ => simp at h
    | _ :: _, [] => simp at h

lemma firstCoeffs_eq_some_iff {β : Type*} (l : List β) (t : ℕ) (w : Fin t → β) :
    firstCoeffs l t = some w ↔ List.ofFn w <+: l := by
  unfold firstCoeffs
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      rw [List.prefix_iff_eq_take]
      apply List.ext_getElem
      · simp [h]
      · intro i h1 h2; simp
    · intro hp
      funext i
      rw [← hp.getElem (by simp), List.getElem_ofFn]
  · simp only [false_iff]
    intro hp
    exact h (by simpa using hp.length_le)


lemma uniformProb_eq {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω := by
  unfold uniformProb; congr

lemma length_accepted {M c T : ℕ} (a : Fin T → Fin c → Bool) :
    (accepted M a).length = (Finset.univ.filter fun i => attemptValue (a i) < M).card := by
  unfold accepted; rw [List.length_map, length_filter_ofFn]; simp

section Main

variable {M c : ℕ} [NeZero M] (hM : M ≤ 2 ^ c)
include hM

lemma card_fc (T t : ℕ) (w : Fin t → ZMod M) :
    (Finset.univ.filter fun a : Fin T → Fin c → Bool =>
      firstCoeffs (accepted M a) t = some w).card =
      cnt (X := Fin c → Bool) T (fun l => List.ofFn (0 : Fin t → ZMod M) <+: accL M c l) := by
  classical
  calc _ = cnt (X := Fin c → Bool) T (fun l => firstCoeffs (accL M c l) t = some w) :=
        (cnt_eq _ _).symm
    _ = cnt (X := Fin c → Bool) T (fun l => List.ofFn w <+: accL M c l) :=
        cnt_congr _ fun l => firstCoeffs_eq_some_iff _ _ _
    _ = _ := cnt_prefix hM T _ _ (by simp)

lemma card_E (T t : ℕ) (E : Finset (Fin t → ZMod M)) :
    (Finset.univ.filter fun a : Fin T → Fin c → Bool =>
      ∃ w ∈ E, firstCoeffs (accepted M a) t = some w).card =
      E.card * cnt (X := Fin c → Bool) T
        (fun l => List.ofFn (0 : Fin t → ZMod M) <+: accL M c l) := by
  classical
  have h : (Finset.univ.filter fun a : Fin T → Fin c → Bool =>
      ∃ w ∈ E, firstCoeffs (accepted M a) t = some w) =
      E.biUnion fun w => Finset.univ.filter fun a : Fin T → Fin c → Bool =>
        firstCoeffs (accepted M a) t = some w := by
    ext a; simp
  rw [h, Finset.card_biUnion, Finset.sum_const_nat (fun w _ => card_fc hM T t w)]
  intro w _ w' _ hne
  exact Finset.disjoint_filter.2 fun a _ h1 h2 => hne (Option.some_injective _ (h1.symm.trans h2))

lemma card_some (T t : ℕ) :
    (Finset.univ.filter fun a : Fin T → Fin c → Bool => t ≤ (accepted M a).length).card =
      M ^ t * cnt (X := Fin c → Bool) T
        (fun l => List.ofFn (0 : Fin t → ZMod M) <+: accL M c l) := by
  classical
  have h := card_E hM T t Finset.univ
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold firstCoeffs
  split_ifs with h' <;> simp [h']

end Main

lemma pow_C_le {M : ℕ} (hM : 2 ≤ M) : 2 ^ C M ≤ 2 * M := by
  have hpos : 0 < C M := Nat.clog_pos (by norm_num) hM
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := M) (by omega)
  have : C M = (Nat.clog 2 M).pred + 1 := by
    simp only [C] at hpos ⊢; exact (Nat.succ_pred_eq_of_pos hpos).symm
  rw [this, pow_succ]
  omega

lemma num_bound (t : ℕ) (ht : 1 ≤ t) : 12 * (3 / 2 : ℝ) ^ (24 * t) ≤ 2 ^ (23 * t + 1) := by
  rw [pow_mul (3 / 2 : ℝ) 24 t, pow_succ (2 : ℝ) (23 * t), pow_mul (2 : ℝ) 23 t]
  have key : ∀ (y z : ℝ), 0 ≤ y → y * 6 ≤ z → y ≤ z → ∀ s, 1 ≤ s → y ^ s * 6 ≤ z ^ s := by
    intro y z hy h6 hyz s hs
    induction s, hs using Nat.le_induction with
    | base => simpa using h6
    | succ s hs ih =>
      rw [pow_succ y, pow_succ z]
      have h0 : 0 ≤ y ^ s := by positivity
      nlinarith
  have := key ((3 / 2 : ℝ) ^ 24) ((2 : ℝ) ^ 23) (by positivity) (by norm_num) (by norm_num) t ht
  linarith


/-- Weight `2^{[rejected]}` of one attempt. -/
noncomputable def gw (M : ℕ) {c : ℕ} (b : Fin c → Bool) : ℝ := if attemptValue b < M then 1 else 2

lemma gw_nonneg (M : ℕ) {c : ℕ} (b : Fin c → Bool) : 0 ≤ gw M b := by
  unfold gw; split_ifs <;> norm_num

lemma abort_bound {M c : ℕ} (hM : M ≤ 2 ^ c) (hM2 : 2 ^ c ≤ 2 * M) (t : ℕ) :
    uniformProb (fun a : Fin (24 * t) → Fin c → Bool => (accepted M a).length < t) ≤ 1 / 12 := by
  classical
  rw [uniformProb_eq]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  set A := (Finset.univ.filter fun a : Fin (24 * t) → Fin c → Bool =>
    (accepted M a).length < t).card with hAdef
  have hcardT : (Fintype.card (Fin (24 * t) → Fin c → Bool) : ℝ) = ((2 : ℝ) ^ c) ^ (24 * t) := by
    simp
  have hsumg : ∑ b : Fin c → Bool, gw M b = (M : ℝ) + 2 * ((2 : ℝ) ^ c - M) := by
    simp only [gw, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, card_acc hM]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun b : Fin c → Bool => attemptValue b < M)
    rw [card_acc hM, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    have : ((Finset.univ.filter fun b : Fin c → Bool => ¬ attemptValue b < M).card : ℝ) =
        2 ^ c - M := by
      rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, h]; simp
    rw [this]; ring
  have hpt : ∀ a : Fin (24 * t) → Fin c → Bool, (accepted M a).length < t →
      (2 : ℝ) ^ (23 * t + 1) ≤ ∏ i, gw M (a i) := by
    intro a ha
    rw [length_accepted] at ha
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => attemptValue (a i) < M)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [gw, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hA : (A : ℝ) * 2 ^ (23 * t + 1) ≤ (3 / 2 : ℝ) ^ (24 * t) * ((2 : ℝ) ^ c) ^ (24 * t) := by
    calc (A : ℝ) * 2 ^ (23 * t + 1) = ∑ a ∈ Finset.univ.filter (fun a : Fin (24 * t) → Fin c → Bool =>
            (accepted M a).length < t), (2 : ℝ) ^ (23 * t + 1) := by
          simp [A]
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (24 * t) → Fin c → Bool =>
            (accepted M a).length < t), ∏ i, gw M (a i) :=
          Finset.sum_le_sum fun a ha => hpt a (Finset.mem_filter.1 ha).2
      _ ≤ ∑ a : Fin (24 * t) → Fin c → Bool, ∏ i, gw M (a i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.filter_subset _ _
          · intro a _ _
            exact Finset.prod_nonneg fun i _ => gw_nonneg M (a i)
      _ = ∏ _i : Fin (24 * t), ∑ b : Fin c → Bool, gw M b := (Fintype.prod_sum (fun (_ : Fin (24 * t)) (b : Fin c → Bool) => gw M b)).symm
      _ = ((M : ℝ) + 2 * ((2 : ℝ) ^ c - M)) ^ (24 * t) := by
          rw [Finset.prod_const, hsumg, Finset.card_univ, Fintype.card_fin]
      _ ≤ ((3 / 2 : ℝ) * 2 ^ c) ^ (24 * t) := by
          have h1 : (M : ℝ) ≤ 2 ^ c := by exact_mod_cast hM
          have h2 : ((2 ^ c : ℕ) : ℝ) ≤ 2 * M := by exact_mod_cast hM2
          push_cast at h2
          apply pow_le_pow_left₀ <;> linarith
      _ = _ := mul_pow _ _ _
  have hnum := num_bound t ht
  have hT : (0 : ℝ) < ((2 : ℝ) ^ c) ^ (24 * t) := by positivity
  rw [hcardT, div_le_iff₀ hT]
  have h2 : (0 : ℝ) < 2 ^ (23 * t + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hnum hT.le]

end Sol_BX

open BddExp3SUM in
theorem solution {M : ℕ} [NeZero M] (hM : 2 ≤ M) (t : ℕ) :
    (2 : ℝ) ^ C M / M ≤ 2 ∧
    uniformProb (fun a : Fin (24 * t) → Fin (C M) → Bool => (accepted M a).length < t) ≤ 1 / 12 ∧
    ∀ E : Finset (Fin t → ZMod M),
      (E.card : ℝ) / (M : ℝ) ^ t - 1 / 12 ≤
        uniformProb (fun a : Fin (24 * t) → Fin (C M) → Bool =>
          ∃ w ∈ E, firstCoeffs (accepted M a) t = some w) := by
  have hM2 := Sol_BX.pow_C_le hM
  have hM1 : M ≤ 2 ^ C M := Nat.le_pow_clog (by norm_num) M
  have hab := Sol_BX.abort_bound hM1 hM2 t
  refine ⟨?_, hab, ?_⟩
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    rw [div_le_iff₀ hMpos]
    exact_mod_cast hM2
  · intro E
    classical
    rw [Sol_BX.uniformProb_eq] at hab ⊢
    rw [Sol_BX.card_E hM1]
    set f := Sol_BX.cnt (X := Fin (C M) → Bool) (24 * t)
      (fun l => List.ofFn (0 : Fin t → ZMod M) <+: Sol_BX.accL M (C M) l)
    set A := (Finset.univ.filter fun a : Fin (24 * t) → Fin (C M) → Bool =>
      (accepted M a).length < t).card
    set T := Fintype.card (Fin (24 * t) → Fin (C M) → Bool)
    have hsum : M ^ t * f + A = T := by
      have h0 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun a : Fin (24 * t) → Fin (C M) → Bool => t ≤ (accepted M a).length)
      rw [Finset.card_univ, Sol_BX.card_some hM1] at h0
      refine Eq.trans ?_ h0
      congr 1
      simp only [A]
      congr 1
      ext a; simp
    have hsumR : (M : ℝ) ^ t * f + A = T := by exact_mod_cast hsum
    have hTpos : (0 : ℝ) < T := by
      have : 0 < T := Fintype.card_pos
      exact_mod_cast this
    have hMt : (0 : ℝ) < (M : ℝ) ^ t := by
      have : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      positivity
    have he : (E.card : ℝ) ≤ (M : ℝ) ^ t := by
      have := Finset.card_le_univ E
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      exact_mod_cast this
    have hx1 : (E.card : ℝ) / (M : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ he hMt.le
    have hq : (0 : ℝ) ≤ A / T := by positivity
    have heq : ((E.card * f : ℕ) : ℝ) / T = (E.card : ℝ) / (M : ℝ) ^ t * (1 - A / T) := by
      have : (1 : ℝ) - A / T = (M : ℝ) ^ t * f / T := by
        rw [eq_div_iff hTpos.ne', sub_mul, div_mul_cancel₀ _ hTpos.ne', one_mul, ← hsumR]; ring
      rw [this]; push_cast; field_simp
    rw [heq]
    nlinarith [mul_nonneg hq (sub_nonneg.2 hx1)]
