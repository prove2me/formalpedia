-- Prove2me | solution 1 for SimpleOmega94.single_clock_speedup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:48:24.298233+00:00
-- url     : https://prove2.me/submissions/73d23f28-1abe-4780-b37f-e83ae80f0075

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_6d.hex_a7.Thm_SimpleOmega94_speedup_bucketing
import Theorems.hex_b4.hex_38.Thm_SimpleOmega94_speedup_cell_eval
import Theorems.hex_49.hex_73.Thm_SimpleOmega94_speedup_ram
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SingleClockSpeedup

/-! ## Part 1: Universal trivalent realization and `netVol` witness -/

private lemma card_filter_le_two {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (a b : α) (h : ∀ x, P x → x = a ∨ x = b) :
    (Finset.univ.filter P).card ≤ 2 := by
  calc (Finset.univ.filter P).card ≤ ({a, b} : Finset α).card :=
        Finset.card_le_card fun x hx => by
          rcases h x (Finset.mem_filter.mp hx).2 with rfl | rfl <;> simp
    _ ≤ 2 := Finset.card_le_two

private lemma card_filter_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (a : α) (h : ∀ x, P x → x = a) :
    (Finset.univ.filter P).card ≤ 1 := by
  calc (Finset.univ.filter P).card ≤ ({a} : Finset α).card :=
        Finset.card_le_card fun x hx => by
          rw [h x (Finset.mem_filter.mp hx).2]; simp
    _ = 1 := Finset.card_singleton a

private inductive TrivE (n M : ℕ) where
  | p (j : Fin (M + 1))
  | s (k : Fin M) (i : Fin (n + 1))
  | xL (k : Fin M) (i : Fin n)
  | xT (k : Fin M) (i : Fin n)
  | padI (r : Fin 2)
  | padE (r : Fin 2)
  | padV (k : Fin M) (r : Fin 2)
deriving DecidableEq

private inductive TrivV (n M : ℕ) where
  | init
  | endV
  | pref (k : Fin M)
  | val (k : Fin M)
  | copy (k : Fin M) (i : Fin n)
  | chk (k : Fin M) (i : Fin n)
deriving DecidableEq

private def trivEEquivSum (n M : ℕ) :
    TrivE n M ≃
      Fin (M + 1) ⊕ (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin n) ⊕ (Fin M × Fin n) ⊕
      Fin 2 ⊕ Fin 2 ⊕ (Fin M × Fin 2) where
  toFun
    | .p j => Sum.inl j
    | .s k i => Sum.inr (Sum.inl (k, i))
    | .xL k i => Sum.inr (Sum.inr (Sum.inl (k, i)))
    | .xT k i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i))))
    | .padI r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))
    | .padE r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))
    | .padV k r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, r))))))
  invFun
    | Sum.inl j => .p j
    | Sum.inr (Sum.inl (k, i)) => .s k i
    | Sum.inr (Sum.inr (Sum.inl (k, i))) => .xL k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))) => .xT k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))) => .padI r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) => .padE r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, r)))))) => .padV k r
  left_inv e := by cases e <;> rfl
  right_inv s := by rcases s with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ <;> rfl

private def trivVEquivSum (n M : ℕ) :
    TrivV n M ≃
      Unit ⊕ Unit ⊕ Fin M ⊕ Fin M ⊕ (Fin M × Fin n) ⊕ (Fin M × Fin n) where
  toFun
    | .init => Sum.inl ()
    | .endV => Sum.inr (Sum.inl ())
    | .pref k => Sum.inr (Sum.inr (Sum.inl k))
    | .val k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .copy k i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))))
    | .chk k i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, i)))))
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl ()) => .endV
    | Sum.inr (Sum.inr (Sum.inl k)) => .pref k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .val k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i))))) => .copy k i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, i))))) => .chk k i
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | ⟨⟩ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private instance (n M : ℕ) : Fintype (TrivE n M) :=
  Fintype.ofEquiv _ (trivEEquivSum n M).symm

private instance (n M : ℕ) : Fintype (TrivV n M) :=
  Fintype.ofEquiv _ (trivVEquivSum n M).symm

private def trivWire {n M : ℕ} (v : TrivV n M) (p : Fin 3) : TrivE n M ⊕ Fin n :=
  match v with
  | .init =>
      match p.1 with
      | 0 => Sum.inl (.p 0)
      | 1 => Sum.inl (.padI 0)
      | _ => Sum.inl (.padI 1)
  | .endV =>
      match p.1 with
      | 0 => Sum.inl (.p (Fin.last M))
      | 1 => Sum.inl (.padE 0)
      | _ => Sum.inl (.padE 1)
  | .pref k =>
      match p.1 with
      | 0 => Sum.inl (.p k.castSucc)
      | 1 => Sum.inl (.s k 0)
      | _ => Sum.inl (.p k.succ)
  | .val k =>
      match p.1 with
      | 0 => Sum.inl (.s k (Fin.last n))
      | 1 => Sum.inl (.padV k 0)
      | _ => Sum.inl (.padV k 1)
  | .copy k i =>
      match p.1 with
      | 0 => if _h : k.1 = 0 then Sum.inr i else Sum.inl (.xL ⟨k.1 - 1, by omega⟩ i)
      | 1 => Sum.inl (.xL k i)
      | _ => Sum.inl (.xT k i)
  | .chk k i =>
      match p.1 with
      | 0 => Sum.inl (.s k i.castSucc)
      | 1 => Sum.inl (.s k i.succ)
      | _ => Sum.inl (.xT k i)

private def trivTab {K : Type} [Field K] {n M : ℕ}
    (enum : Fin M ≃ (Fin n → Bool)) (U : (Fin n → Bool) → K)
    (v : TrivV n M) (a : Fin 3 → Bool) : K :=
  match v with
  | .init => if a 0 = false ∧ a 1 = false ∧ a 2 = false then 1 else 0
  | .endV => if a 0 = true ∧ a 1 = false ∧ a 2 = false then 1 else 0
  | .pref _ =>
      if (a 0 = false ∧ a 1 = false ∧ a 2 = false) ∨
         (a 0 = false ∧ a 1 = true ∧ a 2 = true) ∨
         (a 0 = true ∧ a 1 = false ∧ a 2 = true) then 1 else 0
  | .val k => if a 1 = false ∧ a 2 = false then (if a 0 = true then U (enum k) else 1) else 0
  | .copy _ _ => if a 0 = a 1 ∧ a 0 = a 2 then 1 else 0
  | .chk k i => if a 0 = a 1 ∧ (a 0 = true → a 2 = enum k i) then 1 else 0

private lemma trivWire_int_endpoints {n M : ℕ} (e : TrivE n M) :
    ∃ a b : TrivV n M × Fin 3, ∀ v p, trivWire v p = Sum.inl e → (v, p) = a ∨ (v, p) = b := by
  cases e with
  | p j =>
    refine ⟨if h : j.1 = 0 then (.init, 0) else (.pref ⟨j.1 - 1, by omega⟩, 2),
            if h : j.1 = M then (.endV, 0) else (.pref ⟨j.1, by omega⟩, 0), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · left; simp
    · right; simp
    · rename_i k0; right; have hne : k0.castSucc.1 ≠ M := by simp; omega
      rw [dif_neg hne]; simp
    · rename_i k0; left; have hne : k0.succ.1 ≠ 0 := by simp
      rw [dif_neg hne]; simp
    · rename_i k' _; by_cases hk0 : k'.1 = 0 <;> (simp only [hk0, ↓reduceDIte] at h; cases h)
  | s k i =>
    refine ⟨if h : i.1 = 0 then (.pref k, 1) else (.chk k ⟨i.1 - 1, by omega⟩, 1),
            if h : i.1 = n then (.val k, 0) else (.chk k ⟨i.1, by omega⟩, 0), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · left; simp
    · right; simp
    · rename_i k' _; by_cases hk0 : k'.1 = 0 <;> (simp only [hk0, ↓reduceDIte] at h; cases h)
    · rename_i i0; right; have hne : i0.castSucc.1 ≠ n := by simp; omega
      rw [dif_neg hne]; simp
    · rename_i i0; left; have hne : i0.succ.1 ≠ 0 := by simp
      rw [dif_neg hne]; simp
  | xL k i =>
    refine ⟨(.copy k i, 1), if h : k.1 + 1 < M then (.copy ⟨k.1 + 1, h⟩ i, 0) else (.copy k i, 1), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · rename_i k' i'
      by_cases hk0 : k'.1 = 0
      · rw [dif_pos hk0] at h; cases h
      · rw [dif_neg hk0] at h; cases h
        right; have hlt : k'.1 - 1 + 1 < M := by omega
        rw [dif_pos hlt]; congr 2; ext; simp; omega
    · left; rfl
  | xT k i =>
    refine ⟨(.copy k i, 2), (.chk k i, 2), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · rename_i k' _; by_cases hk0 : k'.1 = 0 <;> (simp only [hk0, ↓reduceDIte] at h; cases h)
    · left; rfl
    · right; rfl
  | padI r =>
    refine ⟨(.init, 1), (.init, 2), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · left; rfl
    · right; rfl
    · rename_i k' _; by_cases hk0 : k'.1 = 0 <;> (simp only [hk0, ↓reduceDIte] at h; cases h)
  | padE r =>
    refine ⟨(.endV, 1), (.endV, 2), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · left; rfl
    · right; rfl
    · rename_i k' _; by_cases hk0 : k'.1 = 0 <;> (simp only [hk0, ↓reduceDIte] at h; cases h)
  | padV k r =>
    refine ⟨(.val k, 1), (.val k, 2), fun v p h => ?_⟩
    cases v <;> fin_cases p <;> simp only [trivWire] at h
    all_goals try cases h
    · left; rfl
    · right; rfl
    · rename_i k' _; by_cases hk0 : k'.1 = 0 <;> (simp only [hk0, ↓reduceDIte] at h; cases h)

private lemma trivWire_ext_endpoint {n M : ℕ} (hM : 0 < M) (b : Fin n) :
    ∀ v p, trivWire (n := n) (M := M) v p = Sum.inr b → (v, p) = (.copy ⟨0, hM⟩ b, 0) := by
  intro v p h
  cases v <;> fin_cases p <;> simp only [trivWire] at h
  all_goals try cases h
  rename_i k' i'
  by_cases hk0 : k'.1 = 0
  · rw [dif_pos hk0] at h; cases h
    congr 2; ext; exact hk0
  · rw [dif_neg hk0] at h; cases h

private lemma triv_prod_eval {K : Type} [Field K] {n M : ℕ} (_hM : 0 < M)
    (enum : Fin M ≃ (Fin n → Bool)) (U : (Fin n → Bool) → K) (x : Fin n → Bool) :
    (∑ aE : TrivE n M → Bool,
      ∏ v : TrivV n M, trivTab enum U v fun p => Sum.elim aE x (trivWire v p)) = U x := by
  let kStar : Fin M := enum.symm x
  let a0 : TrivE n M → Bool := fun e =>
    match e with
    | .p j => decide (kStar.1 < j.1)
    | .s k _ => decide (k = kStar)
    | .xL _ i => x i
    | .xT _ i => x i
    | .padI _ => false
    | .padE _ => false
    | .padV _ _ => false
  have hFactor : ∀ aE : TrivE n M → Bool,
      (∏ v : TrivV n M, trivTab enum U v fun p => Sum.elim aE x (trivWire v p)) =
      trivTab enum U .init (fun p => Sum.elim aE x (trivWire .init p)) *
      trivTab enum U .endV (fun p => Sum.elim aE x (trivWire .endV p)) *
      (∏ k : Fin M, trivTab enum U (.pref k) (fun p => Sum.elim aE x (trivWire (.pref k) p))) *
      (∏ k : Fin M, trivTab enum U (.val k) (fun p => Sum.elim aE x (trivWire (.val k) p))) *
      (∏ ki : Fin M × Fin n, trivTab enum U (.copy ki.1 ki.2) (fun p => Sum.elim aE x (trivWire (.copy ki.1 ki.2) p))) *
      (∏ ki : Fin M × Fin n, trivTab enum U (.chk ki.1 ki.2) (fun p => Sum.elim aE x (trivWire (.chk ki.1 ki.2) p))) := by
    intro aE
    rw [Fintype.prod_equiv (trivVEquivSum n M) _
      (fun s => trivTab enum U ((trivVEquivSum n M).symm s) fun p => Sum.elim aE x (trivWire ((trivVEquivSum n M).symm s) p))
      (fun v => by simp)]
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, trivVEquivSum, Equiv.coe_fn_symm_mk]
    ring
  rw [Finset.sum_eq_single a0]
  · rw [hFactor a0]
    have hInit0 : trivTab enum U .init (fun p => Sum.elim a0 x (trivWire .init p)) = 1 := by
      simp [trivTab, trivWire, a0]
    have hEnd0 : trivTab enum U .endV (fun p => Sum.elim a0 x (trivWire .endV p)) = 1 := by
      simp [trivTab, trivWire, a0, kStar.2]
    have hPref0 : (∏ k : Fin M, trivTab enum U (.pref k) (fun p => Sum.elim a0 x (trivWire (.pref k) p))) = 1 := by
      refine Finset.prod_eq_one fun k _ => ?_
      dsimp only [trivTab, trivWire, a0]
      by_cases hlt : k.1 < kStar.1
      · have hne : k ≠ kStar := fun h => by subst h; omega
        have h1 : ¬ kStar.1 < k.1 := by omega
        have h2 : ¬ kStar.1 < k.1 + 1 := by omega
        simp [hne, h1, h2]
      · by_cases heq : k = kStar
        · subst heq; simp
        · have hgt : kStar.1 < k.1 := by have : k.1 ≠ kStar.1 := fun h => heq (Fin.ext h); omega
          have h2 : kStar.1 < k.1 + 1 := by omega
          simp [heq, hgt, h2]
    have hVal0 : (∏ k : Fin M, trivTab enum U (.val k) (fun p => Sum.elim a0 x (trivWire (.val k) p))) = U x := by
      rw [Finset.prod_eq_single kStar]
      · simp [trivTab, trivWire, a0, kStar]
      · intro k _ hne; simp [trivTab, trivWire, a0, hne]
      · intro h; exact absurd (Finset.mem_univ kStar) h
    have hCopy0 : (∏ ki : Fin M × Fin n, trivTab enum U (.copy ki.1 ki.2) (fun p => Sum.elim a0 x (trivWire (.copy ki.1 ki.2) p))) = 1 := by
      refine Finset.prod_eq_one fun ⟨k, i⟩ _ => ?_
      dsimp only [trivTab, trivWire]
      by_cases hk0 : k.1 = 0 <;> simp [hk0, a0]
    have hChk0 : (∏ ki : Fin M × Fin n, trivTab enum U (.chk ki.1 ki.2) (fun p => Sum.elim a0 x (trivWire (.chk ki.1 ki.2) p))) = 1 := by
      refine Finset.prod_eq_one fun ⟨k, i⟩ _ => ?_
      dsimp only [trivTab, trivWire, a0]
      by_cases heq : k = kStar
      · subst heq; simp [kStar]
      · simp [heq]
    rw [hInit0, hEnd0, hPref0, hVal0, hCopy0, hChk0]; ring
  · intro aE _ hne
    by_contra hnz
    apply hne
    have hAll : ∀ v : TrivV n M, trivTab enum U v (fun p => Sum.elim aE x (trivWire v p)) ≠ 0 :=
      fun v hv => hnz (Finset.prod_eq_zero (Finset.mem_univ v) hv)
    have hInitCond : aE (.p 0) = false ∧ aE (.padI 0) = false ∧ aE (.padI 1) = false := by
      have h := hAll .init; dsimp only [trivTab, trivWire] at h; split_ifs at h with hc
      · exact hc
      · exact absurd rfl h
    have hEndCond : aE (.p (Fin.last M)) = true ∧ aE (.padE 0) = false ∧ aE (.padE 1) = false := by
      have h := hAll .endV; dsimp only [trivTab, trivWire] at h; split_ifs at h with hc
      · exact hc
      · exact absurd rfl h
    have hValPad : ∀ k : Fin M, aE (.padV k 0) = false ∧ aE (.padV k 1) = false := by
      intro k; have h := hAll (.val k); simp only [trivTab, trivWire, Fin.val_zero, Fin.val_one, Fin.val_two, Sum.elim_inl] at h
      by_cases hc : aE (.padV k 0) = false ∧ aE (.padV k 1) = false
      · exact hc
      · rw [if_neg hc] at h; exact absurd rfl h
    have hPrefRule : ∀ k : Fin M,
        (aE (.p k.castSucc) = false ∧ aE (.s k 0) = false ∧ aE (.p k.succ) = false) ∨
        (aE (.p k.castSucc) = false ∧ aE (.s k 0) = true ∧ aE (.p k.succ) = true) ∨
        (aE (.p k.castSucc) = true ∧ aE (.s k 0) = false ∧ aE (.p k.succ) = true) := by
      intro k; have h := hAll (.pref k); simp only [trivTab, trivWire, Fin.val_zero, Fin.val_one, Fin.val_two, Sum.elim_inl] at h
      split_ifs at h with hc
      · exact hc
      · exact absurd rfl h
    have hExT : ∃ j : ℕ, ∃ hj : j ≤ M, aE (.p ⟨j, Nat.lt_succ_of_le hj⟩) = true := ⟨M, le_refl M, hEndCond.1⟩
    let j1 : ℕ := Nat.find hExT
    obtain ⟨hj1Le, hPj1⟩ := Nat.find_spec hExT
    have hj1Pos : 1 ≤ j1 := by
      by_contra hlt; push Not at hlt
      have hj0 : j1 = 0 := by omega
      have hFin0 : (⟨j1, Nat.lt_succ_of_le hj1Le⟩ : Fin (M + 1)) = 0 := Fin.ext hj0
      have : aE (.p 0) = true := hFin0 ▸ hPj1
      rw [hInitCond.1] at this; exact Bool.false_ne_true this
    let k0 : Fin M := ⟨j1 - 1, by omega⟩
    have hPtrue : ∀ j : ℕ, (hj : j ≤ M) → j1 ≤ j → aE (.p ⟨j, Nat.lt_succ_of_le hj⟩) = true := by
      intro j hj hle
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => simpa using hPj1
      | succ d ih =>
        have hprev := ih (by omega) (by omega)
        rcases hPrefRule ⟨j1 + d, by omega⟩ with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h1⟩
        · have : aE (.p ⟨j1 + d, by omega⟩) = false := h0
          rw [hprev] at this; exact Bool.noConfusion this
        · have : aE (.p ⟨j1 + d, by omega⟩) = false := h0
          rw [hprev] at this; exact Bool.noConfusion this
        · exact h1
    have hPeq : ∀ j : Fin (M + 1), aE (.p j) = decide (k0.1 < j.1) := by
      intro j
      by_cases hlt : k0.1 < j.1
      · rw [decide_eq_true hlt]; exact hPtrue j.1 (by omega) (by have : k0.1 = j1 - 1 := rfl; omega)
      · rw [decide_eq_false hlt]
        have hmin := Nat.find_min hExT (show j.1 < j1 by have : k0.1 = j1 - 1 := rfl; omega)
        push Not at hmin
        have hne := hmin (by omega)
        cases hb : aE (.p j)
        · rfl
        · exact absurd hb hne
    have hS0 : ∀ k : Fin M, aE (.s k 0) = decide (k = k0) := by
      intro k
      have h1 := hPeq k.castSucc
      have h2 := hPeq k.succ
      rcases hPrefRule k with ⟨hp0, hs, hp1⟩ | ⟨hp0, hs, hp1⟩ | ⟨hp0, hs, hp1⟩
      · have hne : k ≠ k0 := by intro heq; subst heq; rw [h2] at hp1; simp [k0] at hp1
        rw [hs, decide_eq_false hne]
      · have hle1 : ¬ k0.1 < k.1 := by rw [h1] at hp0; simpa using hp0
        have hlt2 : k0.1 < k.1 + 1 := by rw [h2] at hp1; simpa using hp1
        have heq : k = k0 := Fin.ext (by omega)
        rw [hs, decide_eq_true heq]
      · have hgt : k0.1 < k.1 := by rw [h1] at hp0; simpa using hp0
        have hne : k ≠ k0 := fun heq => by subst heq; omega
        rw [hs, decide_eq_false hne]
    have hSall : ∀ (k : Fin M) (i : Fin (n + 1)), aE (.s k i) = decide (k = k0) := by
      intro k ⟨i, hi⟩
      induction i with
      | zero => exact hS0 k
      | succ i ih =>
        have hchk := hAll (.chk k ⟨i, by omega⟩)
        simp only [trivTab, trivWire, Fin.val_zero, Fin.val_one, Fin.val_two, Sum.elim_inl] at hchk
        split_ifs at hchk with h
        · have hEq : (⟨i, by omega⟩ : Fin n).succ = ⟨i + 1, hi⟩ := rfl
          rw [← hEq, ← h.1]; exact ih (by omega)
        · exact absurd rfl hchk
    have hXall : ∀ (k : Fin M) (i : Fin n), aE (.xL k i) = x i ∧ aE (.xT k i) = x i := by
      intro ⟨k, hk⟩ i
      induction k with
      | zero =>
        have hcp := hAll (.copy ⟨0, hk⟩ i)
        simp only [trivTab, trivWire, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] at hcp
        split_ifs at hcp with h
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact absurd rfl hcp
      | succ k ih =>
        have hprev := (ih (by omega)).1
        have hcp := hAll (.copy ⟨k + 1, hk⟩ i)
        simp only [trivTab, trivWire, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.succ_ne_zero, ↓reduceDIte, Sum.elim_inl] at hcp
        split_ifs at hcp with h
        · exact ⟨h.1.symm.trans hprev, h.2.symm.trans hprev⟩
        · exact absurd rfl hcp
    have hk0Eq : k0 = kStar := by
      apply enum.injective
      rw [Equiv.apply_symm_apply]
      funext i
      have hchk := hAll (.chk k0 i)
      simp only [trivTab, trivWire, Fin.val_zero, Fin.val_one, Fin.val_two, Sum.elim_inl] at hchk
      split_ifs at hchk with h
      · have hs : aE (.s k0 i.castSucc) = true := by rw [hSall k0 i.castSucc]; simp
        have hxt := (hXall k0 i).2
        rw [← hxt]; exact (h.2 hs).symm
      · exact absurd rfl hchk
    funext e
    cases e with
    | p j => rw [hPeq j, hk0Eq]
    | s k i => rw [hSall k i, hk0Eq]
    | xL k i => exact (hXall k i).1
    | xT k i => exact (hXall k i).2
    | padI r => fin_cases r; exact hInitCond.2.1; exact hInitCond.2.2
    | padE r => fin_cases r; exact hEndCond.2.1; exact hEndCond.2.2
    | padV k r => fin_cases r; exact (hValPad k).1; exact (hValPad k).2
  · intro h; exact absurd (Finset.mem_univ a0) h

/-- Every Boolean-indexed tensor `U : (Fin n → Bool) → K` is computed by some trivalent
`TensorNet K n`. -/
private lemma exists_trivalent_net (K : Type) [Field K] (n : ℕ) (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U := by
  let M : ℕ := 2 ^ n
  have hMpos : 0 < M := Nat.two_pow_pos n
  let enum : Fin M ≃ (Fin n → Bool) :=
    ((Fintype.equivFin (Fin n → Bool)).trans
      (finCongr (by dsimp only [M]; simp [Fintype.card_bool, Fintype.card_fin]))).symm
  let eEquiv : TrivE n M ≃ Fin (Fintype.card (TrivE n M)) := Fintype.equivFin (TrivE n M)
  let vEquiv : TrivV n M ≃ Fin (Fintype.card (TrivV n M)) := Fintype.equivFin (TrivV n M)
  let wireF : Fin (Fintype.card (TrivV n M)) → Fin 3 → Fin (Fintype.card (TrivE n M)) ⊕ Fin n :=
    fun v p => Sum.map eEquiv id (trivWire (vEquiv.symm v) p)
  have hInt : ∀ e : Fin (Fintype.card (TrivE n M)),
      (Finset.univ.filter fun vp : Σ _v : Fin (Fintype.card (TrivV n M)), Fin 3 =>
        wireF vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    obtain ⟨a, b, hab⟩ := trivWire_int_endpoints (eEquiv.symm e)
    refine card_filter_le_two _ ⟨vEquiv a.1, a.2⟩ ⟨vEquiv b.1, b.2⟩ fun ⟨v1, p1⟩ hvp => ?_
    have hvw : trivWire (vEquiv.symm v1) p1 = Sum.inl (eEquiv.symm e) := by
      dsimp only [wireF] at hvp
      cases hw : trivWire (vEquiv.symm v1) p1 with
      | inl e' =>
        rw [hw] at hvp; simp only [Sum.map_inl, Sum.inl.injEq] at hvp
        exact congrArg Sum.inl (by rw [← hvp, Equiv.symm_apply_apply])
      | inr _ => rw [hw] at hvp; simp at hvp
    rcases hab (vEquiv.symm v1) p1 hvw with h1 | h2
    · left; rcases a with ⟨va, pa⟩; simp only [Prod.mk.injEq] at h1
      exact Sigma.ext ((vEquiv.symm_apply_eq).mp h1.1) (heq_of_eq h1.2)
    · right; rcases b with ⟨vb, pb⟩; simp only [Prod.mk.injEq] at h2
      exact Sigma.ext ((vEquiv.symm_apply_eq).mp h2.1) (heq_of_eq h2.2)
  have hExt : ∀ b : Fin n,
      (Finset.univ.filter fun vp : Σ _v : Fin (Fintype.card (TrivV n M)), Fin 3 =>
        wireF vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    refine card_filter_le_one _ ⟨vEquiv (.copy ⟨0, hMpos⟩ b), 0⟩ fun ⟨v1, p1⟩ hvp => ?_
    have hvw : trivWire (vEquiv.symm v1) p1 = Sum.inr b := by
      dsimp only [wireF] at hvp
      cases hw : trivWire (vEquiv.symm v1) p1 with
      | inl _ => rw [hw] at hvp; simp at hvp
      | inr b' => rw [hw] at hvp; simpa using hvp
    have h1 := trivWire_ext_endpoint hMpos b (vEquiv.symm v1) p1 hvw
    simp only [Prod.mk.injEq] at h1
    exact Sigma.ext ((vEquiv.symm_apply_eq).mp h1.1) (heq_of_eq h1.2)
  let N : TensorNet K n :=
    { numVerts := Fintype.card (TrivV n M)
      numIntEdges := Fintype.card (TrivE n M)
      deg := fun _ => 3
      wire := wireF
      int_deg_le_two := hInt
      ext_deg_le_one := hExt
      table := fun v a => trivTab enum U (vEquiv.symm v) a }
  refine ⟨N, fun _ => le_refl 3, funext fun x => ?_⟩
  have hEvalEq : N.eval x =
      ∑ aE : TrivE n M → Bool,
        ∏ v : TrivV n M, trivTab enum U v fun p => Sum.elim aE x (trivWire v p) := by
    unfold TensorNet.eval
    refine Fintype.sum_equiv (Equiv.arrowCongr eEquiv.symm (Equiv.refl Bool)) _ _ fun assign => ?_
    refine Fintype.prod_equiv vEquiv.symm _ _ fun v => ?_
    dsimp only [N, wireF, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm]
    congr 1; funext p
    cases trivWire (vEquiv.symm v) p <;> simp
  rw [hEvalEq, triv_prod_eval hMpos enum U x]

/-- Extract a trivalent `TensorNet` witness whose size is at most `V` from `netVol K U ≤ V`. -/
private lemma netVol_witness {K : Type} [Field K] {n : ℕ} (U : (Fin n → Bool) → K) {V : ℕ}
    (hV : netVol K U ≤ V) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧
      N.numVerts ≤ V ∧ N.numIntEdges ≤ V ∧ N.size ≤ V := by
  let S : Set ℕ := { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s }
  have hne : S.Nonempty := by
    obtain ⟨N, hT, hE⟩ := exists_trivalent_net K n U
    exact ⟨N.size, N, hT, hE, rfl⟩
  obtain ⟨N, hT, hE, hSz⟩ := Nat.sInf_mem hne
  have hSzLe : N.size ≤ V := hSz.symm ▸ hV
  have hdef : N.size = N.numVerts + N.numIntEdges + n := rfl
  exact ⟨N, hT, hE, by omega, by omega, hSzLe⟩

/-! ## Part 2: Elementary `ℕ` / `ℝ` arithmetic and cardinality helpers -/

private lemma rpow_two_pow_div (a b : ℕ) (hb : 0 < b) :
    ((2 ^ (a * b) : ℕ) : ℝ) ^ ((1 : ℝ) / (b : ℝ)) = ((2 ^ a : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (a * b),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, mul_assoc, mul_one_div_cancel hb0, mul_one, Real.rpow_natCast,
      Nat.cast_pow, Nat.cast_ofNat]

private lemma rpow_two_pow_one_add_div (a b : ℕ) (hb : 0 < b) :
    ((2 ^ (a * b) : ℕ) : ℝ) ^ (1 + (1 : ℝ) / (b : ℝ)) = ((2 ^ (a * b + a) : ℕ) : ℝ) := by
  rw [Real.rpow_add (by positivity : (0 : ℝ) < ((2 ^ (a * b) : ℕ) : ℝ)),
      Real.rpow_one, rpow_two_pow_div a b hb, ← Nat.cast_mul, ← pow_add]

private lemma nat_le_of_cast_le_rpow_two {j k : ℕ} (h : (j : ℝ) ≤ (2 : ℝ) ^ (k : ℝ)) :
    j ≤ 2 ^ k := by
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

private lemma nat_le_of_cast_le_mul {x a b : ℕ} (h : (x : ℝ) ≤ (a : ℝ) * (b : ℝ)) :
    x ≤ a * b := by
  rw [← Nat.cast_mul] at h
  exact_mod_cast h

private lemma exists_pow_mul_le_two_pow (K d : ℕ) :
    ∃ q₀ : ℕ, ∀ q, q₀ ≤ q → K * q ^ d ≤ 2 ^ q := by
  let B : ℕ := 2 * d + 2
  refine ⟨B * (K * B ^ d + 1), fun q hq => ?_⟩
  let n : ℕ := q / B
  have hBpos : 0 < B := by dsimp only [B]; omega
  have hnGe : K * B ^ d + 1 ≤ n := (Nat.le_div_iff_mul_le hBpos).mpr (by simpa [mul_comm] using hq)
  have hKB : K * B ^ d ≤ 2 ^ n := le_trans (by omega) (le_of_lt Nat.lt_two_pow_self)
  have hqLe : q ≤ B * 2 ^ n := by
    have h1 : q < B * (n + 1) := by
      have hdm := Nat.div_add_mod q B
      have hmd := Nat.mod_lt q hBpos
      dsimp only [n] at *; rw [mul_add, mul_one]; omega
    have h2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact le_trans (le_of_lt h1) (Nat.mul_le_mul_left B h2)
  have hqd : q ^ d ≤ B ^ d * 2 ^ (n * d) := by
    calc q ^ d ≤ (B * 2 ^ n) ^ d := Nat.pow_le_pow_left hqLe d
      _ = B ^ d * (2 ^ n) ^ d := mul_pow B (2 ^ n) d
      _ = B ^ d * 2 ^ (n * d) := by rw [← pow_mul]
  calc K * q ^ d ≤ K * (B ^ d * 2 ^ (n * d)) := Nat.mul_le_mul_left K hqd
    _ = (K * B ^ d) * 2 ^ (n * d) := by ring
    _ ≤ 2 ^ n * 2 ^ (n * d) := Nat.mul_le_mul_right _ hKB
    _ = 2 ^ (n + n * d) := by rw [← pow_add]
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) (by
        have hnd : n + n * d ≤ B * n := by
          calc n + n * d = n * (d + 1) := by ring
            _ ≤ n * B := Nat.mul_le_mul_left n (by dsimp only [B]; omega)
            _ = B * n := mul_comm _ _
        exact le_trans hnd (Nat.mul_div_le q B))

private lemma bitsToNat_injective {m : ℕ} : Function.Injective (@bitsToNat m) := by
  induction m with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ m ih =>
    intro a b hab
    have ha : bitsToNat a = bitsToNat (fun i : Fin m => a i.castSucc) +
        if a (Fin.last m) then 2 ^ m else 0 := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hb : bitsToNat b = bitsToNat (fun i : Fin m => b i.castSucc) +
        if b (Fin.last m) then 2 ^ m else 0 := by
      unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
    have hltA := bitsToNat_lt (fun i : Fin m => a i.castSucc)
    have hltB := bitsToNat_lt (fun i : Fin m => b i.castSucc)
    rw [ha, hb] at hab
    have hlast : a (Fin.last m) = b (Fin.last m) := by
      cases h1 : a (Fin.last m) <;> cases h2 : b (Fin.last m) <;> (simp_all; try omega)
    have hinit : (fun i : Fin m => a i.castSucc) = (fun i : Fin m => b i.castSucc) := by
      apply ih; rw [hlast] at hab; omega
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hinit j) i

private lemma localDeg_le_sum_width {H numEdges u : ℕ}
    (src dst : Fin numEdges → Fin H)
    (localDeg : Fin H → ℕ)
    (localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool)
    (localPort_valid : ∀ v p',
      let info := localPort v p'
      (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
    (hInj : ∀ v : Fin H, Function.Injective (localPort v)) (v : Fin H) :
    localDeg v ≤
      (∑ _e ∈ Finset.univ.filter (fun e => src e = v), u) +
      (∑ _e ∈ Finset.univ.filter (fun e => dst e = v), u) := by
  let f : Fin (localDeg v) →
      ({ e : Fin numEdges // src e = v } × Fin u) ⊕
      ({ e : Fin numEdges // dst e = v } × Fin u) := fun p' =>
    if h : (localPort v p').2.2 = false then
      Sum.inl (⟨(localPort v p').1, (localPort_valid v p').1 h⟩, (localPort v p').2.1)
    else
      Sum.inr (⟨(localPort v p').1, (localPort_valid v p').2 (Bool.eq_true_of_not_eq_false h)⟩,
        (localPort v p').2.1)
  have hf : Function.Injective f := by
    intro p1 p2 h12
    apply hInj v
    dsimp only [f] at h12
    by_cases hb1 : (localPort v p1).2.2 = false <;> by_cases hb2 : (localPort v p2).2.2 = false
    · rw [dif_pos hb1, dif_pos hb2] at h12
      simp only [Sum.inl.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h12
      rcases h1 : localPort v p1 with ⟨e1, k1, b1⟩
      rcases h2 : localPort v p2 with ⟨e2, k2, b2⟩
      simp only [h1, h2] at h12 hb1 hb2
      rcases h12 with ⟨rfl, rfl⟩; subst hb1; subst hb2; rfl
    · rw [dif_pos hb1, dif_neg hb2] at h12; simp at h12
    · rw [dif_neg hb1, dif_pos hb2] at h12; simp at h12
    · rw [dif_neg hb1, dif_neg hb2] at h12
      simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h12
      rcases h1 : localPort v p1 with ⟨e1, k1, b1⟩
      rcases h2 : localPort v p2 with ⟨e2, k2, b2⟩
      simp only [h1, h2] at h12 hb1 hb2
      have hb1' : b1 = true := by cases b1 <;> simp_all
      have hb2' : b2 = true := by cases b2 <;> simp_all
      rcases h12 with ⟨rfl, rfl⟩; subst hb1'; subst hb2'; rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype] at hcard
  simpa [Finset.sum_const, smul_eq_mul] using hcard

private lemma sum_div_le_div_sum {α : Type*} (s : Finset α) (f : α → ℕ) (w : ℕ) (hw : 0 < w) :
    (∑ a ∈ s, f a / w) ≤ (∑ a ∈ s, f a) / w := by
  refine (Nat.le_div_iff_mul_le hw).mpr ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by rw [mul_comm]; exact Nat.mul_div_le (f a) w

private lemma div_ceil_le_div_add_one (a w : ℕ) (hw : 1 ≤ w) :
    (a + w - 1) / w ≤ a / w + 1 := by
  have hw0 : 0 < w := by omega
  have h1 : a + w - 1 < (a / w + 2) * w := by
    have hdm := Nat.div_add_mod a w
    have hmd := Nat.mod_lt a hw0
    have : (a / w + 2) * w = w * (a / w) + w + w := by ring
    omega
  have h2 : (a + w - 1) / w < a / w + 2 := (Nat.div_lt_iff_lt_mul hw0).mpr h1
  omega

private lemma sum_bitsToNat_mul_lt_bound (μ S R : ℕ) (hS : 1 ≤ S) :
    (∑ x : Fin μ → Bool, if bitsToNat x * S < R then S else 0) ≤ R + S := by
  let F : Finset (Fin μ → Bool) := Finset.univ.filter fun x => bitsToNat x * S < R
  have hEq : (∑ x : Fin μ → Bool, if bitsToNat x * S < R then S else 0) = F.card * S := by
    rw [← Finset.sum_filter]; simp [F, Finset.sum_const, smul_eq_mul]
  rw [hEq]
  have hCard : F.card ≤ R / S + 1 := by
    calc F.card = (F.image bitsToNat).card :=
          (Finset.card_image_of_injective F bitsToNat_injective).symm
      _ ≤ (Finset.range (R / S + 1)).card := Finset.card_le_card fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hlt : bitsToNat x * S < R := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_range]
          have hle : bitsToNat x ≤ R / S :=
            (Nat.le_div_iff_mul_le (by omega : 0 < S)).mpr (le_of_lt hlt)
          omega
      _ = R / S + 1 := Finset.card_range _
  calc F.card * S ≤ (R / S + 1) * S := Nat.mul_le_mul_right S hCard
    _ = (R / S) * S + S := by ring
    _ ≤ R + S := Nat.add_le_add_right (Nat.div_mul_le_self R S) S

/-- Packet-count and attachment-count sum bounds for a fixed halving-pass branch `ι`. -/
private lemma sum_cellPktLen_le
    {H μ w S R nC nO_bnd C_max O_max W_max : ℕ}
    (hH_pos : 1 ≤ H) (hw : 1 ≤ w) (hS : 1 ≤ S)
    (outerW : Fin nO_bnd → ℕ)
    (cellOfOrig : Fin H → (Fin μ → Bool) → Fin nC)
    (nO nA nI nT : Fin nC → ℕ)
    (origList : ∀ c : Fin nC, Fin (nO c) → Fin H × (Fin μ → Bool))
    (att : ∀ c : Fin nC, Fin (nT c) → Fin 7 → ℕ)
    (_hNC : nC ≤ C_max) (hNO : nO_bnd ≤ O_max)
    (hSumOW : (∑ b : Fin nO_bnd, outerW b) ≤ W_max)
    (hOuterFan : ∀ b : Fin nO_bnd,
      (Finset.univ.filter fun cj : Σ c : Fin nC, Fin (nT c) =>
        att cj.1 cj.2 5 = 1 ∧ att cj.1 cj.2 6 = b.1).card ≤ 2)
    (hUniq : ∀ (v₀ : Fin H) (x₀ : Fin μ → Bool),
      ∃! q : Fin (nO (cellOfOrig v₀ x₀)), origList (cellOfOrig v₀ x₀) q = (v₀, x₀))
    (hBack : ∀ (c : Fin nC) (q : Fin (nO c)),
      cellOfOrig (origList c q).1 (origList c q).2 = c)
    (hAuxSum : (∑ c : Fin nC, nA c) ≤ O_max)
    (hIntAttSum : (∑ c : Fin nC, (nI c + nT c)) ≤ O_max)
    (hAtt5 : ∀ (c : Fin nC) (j' : Fin (nT c)), att c j' 5 ≤ 1 ∧ (att c j' 5 = 1 → att c j' 6 < nO_bnd)) :
    (∑ c : Fin nC,
      ((∑ q : Fin (nO c), (1 + if (origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * S < R then S else 0)) +
       nA c + nI c +
       (∑ j' : Fin (nT c),
         if att c j' 5 = 0 then 1
         else let b := att c j' 6
              let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
              (aw + w - 1) / w))) ≤
      H * 2 ^ μ + R + S + 5 * O_max + 2 * (W_max / w) ∧
    (∑ c : Fin nC, nT c) ≤ O_max := by
  have hNT : (∑ c : Fin nC, nT c) ≤ O_max :=
    le_trans (Finset.sum_le_sum fun c _ => Nat.le_add_left _ _) hIntAttSum
  have hNI : (∑ c : Fin nC, nI c) ≤ O_max :=
    le_trans (Finset.sum_le_sum fun c _ => Nat.le_add_right _ _) hIntAttSum
  let eOrig : (Σ c : Fin nC, Fin (nO c)) ≃ Fin H × (Fin μ → Bool) :=
    { toFun := fun cq => origList cq.1 cq.2
      invFun := fun vx => ⟨cellOfOrig vx.1 vx.2, Classical.choose (hUniq vx.1 vx.2)⟩
      left_inv := fun ⟨c, q⟩ => by
        let v0 := (origList c q).1
        let x0 := (origList c q).2
        have h1 : ∀ (c' : Fin nC) (hc' : c' = cellOfOrig v0 x0) (q1 : Fin (nO c')),
            origList c' q1 = (v0, x0) →
            (⟨cellOfOrig v0 x0, Classical.choose (hUniq v0 x0)⟩ : Σ c : Fin nC, Fin (nO c)) = ⟨c', q1⟩ := by
          intro c' hc' q1 hq1
          subst hc'
          congr 1
          exact ((hUniq v0 x0).unique hq1 (Classical.choose_spec (hUniq v0 x0)).1).symm
        exact h1 c (hBack c q).symm q rfl
      right_inv := fun ⟨v, x⟩ => (Classical.choose_spec (hUniq v x)).1 }
  have hOrigSum :
      (∑ c : Fin nC, ∑ q : Fin (nO c),
        (1 + if (origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * S < R then S else 0)) ≤
      H * 2 ^ μ + R + S := by
    let gO : Fin H × (Fin μ → Bool) → ℕ := fun vx =>
      1 + if vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R then S else 0
    have hSig : (∑ c : Fin nC, ∑ q : Fin (nO c),
        (1 + if (origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * S < R then S else 0)) =
        ∑ cq : Σ c : Fin nC, Fin (nO c), gO (eOrig cq) := (Fintype.sum_sigma (fun cq => gO (eOrig cq))).symm
    rw [hSig, Fintype.sum_equiv eOrig _ gO (fun _ => rfl)]
    dsimp only [gO]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [Fintype.sum_prod_type]
    have hV0 : (∑ v : Fin H, ∑ x : Fin μ → Bool, if v.1 = 0 ∧ bitsToNat x * S < R then S else 0) =
        ∑ x : Fin μ → Bool, if bitsToNat x * S < R then S else 0 := by
      rw [Finset.sum_eq_single (⟨0, hH_pos⟩ : Fin H)]
      · refine Finset.sum_congr rfl fun x _ => by simp
      · intro v _ hne
        refine Finset.sum_eq_zero fun x _ => by
          have hv0 : v.1 ≠ 0 := fun h => hne (Fin.ext h)
          simp [hv0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hV0]
    have hBnd := sum_bitsToNat_mul_lt_bound μ S R hS
    omega
  have hAttSum :
      (∑ c : Fin nC, ∑ j' : Fin (nT c),
        if att c j' 5 = 0 then 1
        else let b := att c j' 6
             let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
             (aw + w - 1) / w) ≤ 3 * O_max + 2 * (W_max / w) := by
    let g : (Σ c : Fin nC, Fin (nT c)) → ℕ := fun cj =>
      if att cj.1 cj.2 5 = 0 then 1
      else let b := att cj.1 cj.2 6
           let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
           (aw + w - 1) / w
    have hSig : (∑ c : Fin nC, ∑ j' : Fin (nT c),
        if att c j' 5 = 0 then 1
        else let b := att c j' 6
             let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
             (aw + w - 1) / w) = ∑ cj : Σ c : Fin nC, Fin (nT c), g cj := (Fintype.sum_sigma g).symm
    rw [hSig]
    have hSplit : (∑ cj : Σ c : Fin nC, Fin (nT c), g cj) =
        (∑ cj ∈ Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => att cj.1 cj.2 5 = 0), g cj) +
        (∑ cj ∈ Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => ¬ att cj.1 cj.2 5 = 0), g cj) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hSplit]
    have hPart0 :
        (∑ cj ∈ Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => att cj.1 cj.2 5 = 0), g cj) ≤ O_max := by
      have h1 : (∑ cj ∈ Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => att cj.1 cj.2 5 = 0), g cj) ≤
          ∑ _cj : Σ c : Fin nC, Fin (nT c), 1 := by
        calc _ = ∑ _cj ∈ Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => att cj.1 cj.2 5 = 0), 1 :=
              Finset.sum_congr rfl fun cj hcj => by simp [g, (Finset.mem_filter.mp hcj).2]
          _ ≤ ∑ _cj : Σ c : Fin nC, Fin (nT c), 1 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : (∑ _cj : Σ c : Fin nC, Fin (nT c), (1 : ℕ)) = ∑ c : Fin nC, nT c := by
        rw [Fintype.sum_sigma]; simp
      omega
    have hPart1 :
        (∑ cj ∈ Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => ¬ att cj.1 cj.2 5 = 0), g cj) ≤
        2 * O_max + 2 * (W_max / w) := by
      let S1 := Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) => ¬ att cj.1 cj.2 5 = 0)
      have hMap : ∀ cj ∈ S1, att cj.1 cj.2 6 ∈ Finset.range nO_bnd := fun cj hcj => by
        have hne0 : att cj.1 cj.2 5 ≠ 0 := (Finset.mem_filter.mp hcj).2
        have h5 := hAtt5 cj.1 cj.2
        have h51 : att cj.1 cj.2 5 = 1 := by omega
        exact Finset.mem_range.mpr (h5.2 h51)
      rw [← Finset.sum_fiberwise_of_maps_to hMap]
      have hRangeEq : (∑ b ∈ Finset.range nO_bnd,
            ∑ cj ∈ S1.filter (fun cj => att cj.1 cj.2 6 = b), g cj) =
          ∑ b : Fin nO_bnd, ∑ cj ∈ S1.filter (fun cj => att cj.1 cj.2 6 = b.1), g cj := by
        rw [Fin.sum_univ_eq_sum_range (fun b => ∑ cj ∈ S1.filter (fun cj => att cj.1 cj.2 6 = b), g cj)]
      rw [hRangeEq]
      calc (∑ b : Fin nO_bnd, ∑ cj ∈ S1.filter (fun cj => att cj.1 cj.2 6 = b.1), g cj)
          ≤ ∑ b : Fin nO_bnd, 2 * (outerW b / w + 1) := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hSub : S1.filter (fun cj => att cj.1 cj.2 6 = b.1) ⊆
                Finset.univ.filter (fun cj : Σ c : Fin nC, Fin (nT c) =>
                  att cj.1 cj.2 5 = 1 ∧ att cj.1 cj.2 6 = b.1) := by
              intro cj hcj
              rcases Finset.mem_filter.mp hcj with ⟨hInS1, h6⟩
              have hne0 : att cj.1 cj.2 5 ≠ 0 := (Finset.mem_filter.mp hInS1).2
              have h5 := (hAtt5 cj.1 cj.2).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h6⟩
            calc (∑ cj ∈ S1.filter (fun cj => att cj.1 cj.2 6 = b.1), g cj)
                ≤ ∑ _cj ∈ S1.filter (fun cj => att cj.1 cj.2 6 = b.1), (outerW b / w + 1) := by
                  refine Finset.sum_le_sum fun cj hcj => ?_
                  rcases Finset.mem_filter.mp hcj with ⟨hInS1, h6⟩
                  have hne0 : att cj.1 cj.2 5 ≠ 0 := (Finset.mem_filter.mp hInS1).2
                  dsimp only [g]; rw [if_neg hne0]
                  have hb : att cj.1 cj.2 6 < nO_bnd := h6.symm ▸ b.2
                  rw [dif_pos hb]
                  have hFinEq : (⟨att cj.1 cj.2 6, hb⟩ : Fin nO_bnd) = b := Fin.ext h6
                  rw [hFinEq]; exact div_ceil_le_div_add_one (outerW b) w hw
              _ = (S1.filter (fun cj => att cj.1 cj.2 6 = b.1)).card * (outerW b / w + 1) := by
                  simp [Finset.sum_const, smul_eq_mul]
              _ ≤ 2 * (outerW b / w + 1) :=
                  Nat.mul_le_mul_right _ (le_trans (Finset.card_le_card hSub) (hOuterFan b))
        _ = 2 * (∑ b : Fin nO_bnd, outerW b / w) + 2 * nO_bnd := by
            simp only [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm _ 2]
        _ ≤ 2 * (W_max / w) + 2 * O_max := by
            have h1 := sum_div_le_div_sum Finset.univ outerW w (by omega)
            have h2 := Nat.div_le_div_right (c := w) hSumOW
            omega
        _ = 2 * O_max + 2 * (W_max / w) := by ring
    omega
  refine ⟨?_, hNT⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

/-! ## Part 3: Modular parameter choice & cost-bound lemmas (keeps `solution` tiny and fast) -/

private structure SpeedParams where
  L_cb : ℕ
  K_t : ℕ
  K_ξ : ℕ
  P_fix : ℕ
  q : ℕ
  m : ℕ
  ℓ : ℕ
  r_exp : ℕ
  R : ℕ
  T : ℕ
  s_exp : ℕ
  S : ℕ
  t : ℕ
  u_unit : ℕ
  ν : ℕ
  μ : ℕ
  N_b : ℕ
  w : ℕ
  ϱ : ℕ
  r : ℕ

private structure SpeedSpec (p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ : ℕ) (P : SpeedParams) : Prop where
  hLcb_eq : P.L_cb = Nat.clog 2 (max C b_star + 2)
  hKt_eq : P.K_t = 200 * C * P.L_cb
  hKξ_eq : P.K_ξ = 200 * P.K_t * (C_ram + 10)
  hm_def : P.m = P.q * P.K_ξ
  hℓ_def : P.ℓ = 2 ^ P.m
  hrexp_def : P.r_exp = 2 * 2 ^ P.q + 10
  hR_def : P.R = 2 ^ P.r_exp
  hT_def : P.T = P.R * P.ℓ
  hsexp_def : P.s_exp = P.m / 20
  hS_def : P.S = 2 ^ P.s_exp
  ht_def : P.t = P.m / P.K_t
  huunit_def : P.u_unit = b_star ^ (C * P.t)
  hν_def : P.ν = Nat.clog 2 (P.R + 2 * P.T + 1)
  hμ_def : P.μ = P.ν - P.s_exp
  hNb_def : P.N_b = 2 ^ P.μ
  hw_def : P.w = 4 * P.ν + 100
  hϱ_def : P.ϱ = Nat.clog 2 (3 * C ^ P.t) + 1
  hr_def : P.r = 2 ^ P.ϱ
  hLcb2 : 2 ≤ P.L_cb
  hKt_ge : 800 ≤ P.K_t
  hKξ_ge : 1600000 ≤ P.K_ξ
  hq100 : 100 ≤ P.q
  hPf1 : 1 ≤ P.P_fix
  hPf_sim : C_sim ≤ P.P_fix
  hPf_bkt : C_bkt ≤ P.P_fix
  hPf_ce : C_ce ≤ P.P_fix
  hPf_ram : C_ram ≤ P.P_fix
  hPf_C : C ≤ P.P_fix
  hPf_prog : progLen + 1 ≤ P.P_fix
  hPf_p : p + 10 ≤ P.P_fix
  hPf_l0 : ℓ₀ + 10 ≤ P.P_fix
  hPf_Kξ : P.K_ξ ≤ P.P_fix
  hPf_Lcb : P.L_cb + 4 ≤ P.P_fix
  hPf12_le : 10000 * P.P_fix ^ 12 ≤ 2 ^ P.q
  hPf_le_2q : P.P_fix ≤ 2 ^ P.q
  hm_eq_s : P.m = 20 * P.s_exp
  hm_eq_t : P.m = P.K_t * P.t
  ht_eq : P.t = P.q * (200 * (C_ram + 10))
  ht1 : 1 ≤ P.t
  h4Kt_div_m : P.m = (P.q * (50 * (C_ram + 10))) * (4 * P.K_t)
  ht4_eq : P.q * (50 * (C_ram + 10)) = P.t / 4
  ht4_le_m200 : P.t / 4 ≤ P.m / 200
  hm_ge_q : 1600000 * P.q ≤ P.m
  hm_lt_2q : 20 * P.m < 2 ^ P.q
  hT6 : 6 ≤ P.T
  hT20 : 100 ≤ P.T
  hν_ge : P.r_exp + P.m + 1 ≤ P.ν
  hν_le : P.ν ≤ P.r_exp + P.m + 2
  h2ν_le : 2 ^ P.ν ≤ 4 * P.T
  hν_lt_4q : P.ν ≤ 4 * 2 ^ P.q
  hw_le_20q : P.w ≤ 20 * 2 ^ P.q
  h20q_le_2m200 : 20 * 2 ^ P.q ≤ 2 ^ (P.m / 200)
  hCt_le : C ^ P.t ≤ 2 ^ (P.m / 200)
  hC2t_le : C ^ (2 * P.t) ≤ 2 ^ (P.m / 100)
  huUnit_le : P.u_unit ≤ 2 ^ (P.m / 200)
  hr_le : P.r ≤ 8 * 2 ^ (P.m / 200)
  hrCt_le_Nb : P.r ^ (C * P.t) ≤ P.N_b
  hsν : P.s_exp < P.ν
  hμ_ge_2q : 2 * 2 ^ P.q ≤ P.μ
  hRw : P.R ≤ 2 ^ P.w
  hℓ_ge_ℓ₀ : ℓ₀ ≤ P.ℓ
  h2m_lt_2w : 2 ^ P.m < 2 ^ P.w
  h10w_le_ℓ : 10 * P.w ≤ P.ℓ
  hNb_le : P.N_b * P.S ≤ 4 * P.T
  hT_lt_w : 100 * P.T < 2 ^ P.w
  h2p_lt_w : 2 * p < 2 ^ P.w

private lemma choose_speed_params_aux
    (p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ : ℕ)
    (_hp2 : 2 ≤ p) (hb_star : 2 ≤ b_star) (hC2 : 2 ≤ C) (hCram1 : 1 ≤ C_ram)
    (hCsim1 : 1 ≤ C_sim) (_hCbkt1 : 1 ≤ C_bkt) (_hCce1 : 1 ≤ C_ce)
    (L_cb K_t K_ξ P_fix q_poly q m ℓ r_exp R T s_exp S t u_unit ν μ N_b w ϱ r : ℕ)
    (hLcb_eq : L_cb = Nat.clog 2 (max C b_star + 2))
    (hKt_eq : K_t = 200 * C * L_cb)
    (hKξ_eq : K_ξ = 200 * K_t * (C_ram + 10))
    (hPf_eq : P_fix =
      max (max (max C_sim C_bkt) (max C_ce C_ram))
        (max (max C (progLen + 1)) (max (max (p + 10) (ℓ₀ + 10)) (max K_ξ (L_cb + 4)))))
    (hq_poly : ∀ n, q_poly ≤ n → 10000 * P_fix ^ 12 * n ^ 12 ≤ 2 ^ n)
    (hq_eq : q = max q_poly 100)
    (hm_def : m = q * K_ξ)
    (hℓ_def : ℓ = 2 ^ m)
    (hrexp_def : r_exp = 2 * 2 ^ q + 10)
    (hR_def : R = 2 ^ r_exp)
    (hT_def : T = R * ℓ)
    (hsexp_def : s_exp = m / 20)
    (hS_def : S = 2 ^ s_exp)
    (ht_def : t = m / K_t)
    (huunit_def : u_unit = b_star ^ (C * t))
    (hν_def : ν = Nat.clog 2 (R + 2 * T + 1))
    (hμ_def : μ = ν - s_exp)
    (hNb_def : N_b = 2 ^ μ)
    (hw_def : w = 4 * ν + 100)
    (hϱ_def : ϱ = Nat.clog 2 (3 * C ^ t) + 1)
    (hr_def : r = 2 ^ ϱ) :
    SpeedSpec p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀
      ⟨L_cb, K_t, K_ξ, P_fix, q, m, ℓ, r_exp, R, T, s_exp, S, t, u_unit, ν, μ, N_b, w, ϱ, r⟩ := by
  have hLcb2 : 2 ≤ L_cb := by
    rw [hLcb_eq]
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using (show 2 < max C b_star + 2 by omega))
  have hC_le_pow : C ≤ 2 ^ L_cb := by
    rw [hLcb_eq]
    exact le_trans (le_trans (le_max_left C b_star) (by omega)) (Nat.le_pow_clog (by decide) _)
  have hBstar_le_pow : b_star ≤ 2 ^ L_cb := by
    rw [hLcb_eq]
    exact le_trans (le_trans (le_max_right C b_star) (by omega)) (Nat.le_pow_clog (by decide) _)
  have hKt_ge : 800 ≤ K_t := by
    rw [hKt_eq]
    calc 800 = 200 * 2 * 2 := rfl
      _ ≤ 200 * C * L_cb := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hC2) hLcb2
  have hKξ_ge : 1600000 ≤ K_ξ := by
    rw [hKξ_eq]
    calc 1600000 = 200 * 800 * 10 := rfl
      _ ≤ 200 * K_t * (C_ram + 10) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hKt_ge) (by omega)
  have hPf_sim : C_sim ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hPf_bkt : C_bkt ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hPf_ce : C_ce ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hPf_ram : C_ram ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hPf_C : C ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hPf_prog : progLen + 1 ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hPf_p : p + 10 ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPf_l0 : ℓ₀ + 10 ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPf_Kξ : K_ξ ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPf_Lcb : L_cb + 4 ≤ P_fix := by rw [hPf_eq]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hPf1 : 1 ≤ P_fix := le_trans hCsim1 hPf_sim
  have hq100 : 100 ≤ q := by rw [hq_eq]; exact le_max_right _ _
  have hPowBig : 10000 * (P_fix ^ 12 * q ^ 12) ≤ 2 ^ q := by
    rw [← mul_assoc]; exact hq_poly q (by rw [hq_eq]; exact le_max_left _ _)
  have hPf12_le : 10000 * P_fix ^ 12 ≤ 2 ^ q :=
    le_trans (Nat.le_mul_of_pos_right (10000 * P_fix ^ 12) (Nat.pow_pos (n := 12) (by omega : 0 < q)))
      (by rw [mul_assoc]; exact hPowBig)
  have hPf_le_2q : P_fix ≤ 2 ^ q :=
    le_trans (Nat.le_self_pow (by decide : 12 ≠ 0) P_fix) (by omega)
  have hm_eq_s : m = 20 * s_exp := by
    have h1 : m = 20 * (q * (10 * K_t * (C_ram + 10))) := by rw [hm_def, hKξ_eq]; ring
    rw [hsexp_def, h1, Nat.mul_div_right _ (by decide)]
  have hm_eq_t : m = K_t * t := by
    have h1 : m = K_t * (q * (200 * (C_ram + 10))) := by rw [hm_def, hKξ_eq]; ring
    rw [ht_def, h1, Nat.mul_div_right _ (by omega)]
  have ht_eq : t = q * (200 * (C_ram + 10)) := by
    have h1 : m = K_t * (q * (200 * (C_ram + 10))) := by rw [hm_def, hKξ_eq]; ring
    rw [ht_def, h1, Nat.mul_div_right _ (by omega)]
  have ht1 : 1 ≤ t := by rw [ht_eq]; exact Nat.mul_pos (by omega) (by omega)
  have h4Kt_div_m : m = (q * (50 * (C_ram + 10))) * (4 * K_t) := by rw [hm_def, hKξ_eq]; ring
  have ht4_eq : q * (50 * (C_ram + 10)) = t / 4 := by
    rw [ht_eq, show q * (200 * (C_ram + 10)) = 4 * (q * (50 * (C_ram + 10))) by ring,
      Nat.mul_div_right _ (by decide)]
  have ht4_le_m200 : t / 4 ≤ m / 200 := by
    have h800 : 800 * t ≤ m := le_trans (Nat.mul_le_mul_right t hKt_ge) (le_of_eq hm_eq_t.symm)
    have : t ≤ m / 800 := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact h800)
    omega
  have hm_ge_q : 1600000 * q ≤ m := by
    rw [hm_def]
    calc 1600000 * q = q * 1600000 := mul_comm _ _
      _ ≤ q * K_ξ := Nat.mul_le_mul_left q hKξ_ge
  have hm_lt_2q : 20 * m < 2 ^ q := by
    have h1 : 20 * m ≤ 20 * P_fix * q := by
      calc 20 * m = 20 * K_ξ * q := by rw [hm_def]; ring
        _ ≤ 20 * P_fix * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 20 hPf_Kξ)
    have h4 : 20 * P_fix * q ≤ 20 * (P_fix ^ 12 * q ^ 12) := by
      calc 20 * P_fix * q = 20 * (P_fix * q) := by ring
        _ ≤ 20 * (P_fix ^ 12 * q ^ 12) := Nat.mul_le_mul_left 20 (Nat.mul_le_mul (Nat.le_self_pow (by decide) P_fix) (Nat.le_self_pow (by decide) q))
    have h5 : 1 ≤ P_fix ^ 12 * q ^ 12 := Nat.mul_pos (Nat.pow_pos hPf1) (Nat.pow_pos (by omega))
    omega
  have hT_eq : T = 2 ^ (r_exp + m) := by rw [hT_def, hR_def, hℓ_def, ← pow_add]
  have hT20 : 100 ≤ T := by
    rw [hT_eq]
    have : 2 ^ 7 ≤ 2 ^ (r_exp + m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hν_ge : r_exp + m + 1 ≤ ν := by
    rw [hν_def]
    refine (Nat.lt_clog_iff_pow_lt (by decide)).mpr ?_
    rw [← hT_eq]
    exact Nat.lt_succ_of_le (Nat.le_add_left_of_le (Nat.le_mul_of_pos_left T (by decide)))
  have hν_le : ν ≤ r_exp + m + 2 := by
    rw [hν_def]
    refine Nat.clog_le_of_le_pow ?_
    have h4T : 2 ^ (r_exp + m + 2) = 4 * T := by rw [pow_succ, pow_succ, hT_eq]; ring
    have hRT : R ≤ T := by rw [hT_def, hℓ_def]; exact Nat.le_mul_of_pos_right R (Nat.two_pow_pos m)
    omega
  have h2ν_le : 2 ^ ν ≤ 4 * T := by
    calc 2 ^ ν ≤ 2 ^ (r_exp + m + 2) := Nat.pow_le_pow_right (by decide) hν_le
      _ = 4 * T := by rw [pow_succ, pow_succ, hT_eq]; ring
  have hν_lt_4q : ν ≤ 4 * 2 ^ q := by omega
  have hw_le_20q : w ≤ 20 * 2 ^ q := by omega
  have h20q_le_2m200 : 20 * 2 ^ q ≤ 2 ^ (m / 200) := by
    calc 20 * 2 ^ q ≤ 2 ^ 5 * 2 ^ q := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (q + 5) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ (m / 200) := Nat.pow_le_pow_right (by decide) (by omega)
  have hLcb_t_le : L_cb * t ≤ m / 200 := by
    have h1 : 200 * (L_cb * t) ≤ m := by
      calc 200 * (L_cb * t) ≤ 200 * (C * (L_cb * t)) := Nat.mul_le_mul_left 200 (Nat.le_mul_of_pos_left _ (by omega))
        _ = K_t * t := by rw [hKt_eq]; ring
        _ = m := hm_eq_t.symm
    omega
  have hCt_le : C ^ t ≤ 2 ^ (m / 200) := by
    calc C ^ t ≤ (2 ^ L_cb) ^ t := Nat.pow_le_pow_left hC_le_pow t
      _ = 2 ^ (L_cb * t) := by rw [← pow_mul]
      _ ≤ 2 ^ (m / 200) := Nat.pow_le_pow_right (by decide) hLcb_t_le
  have hC2t_le : C ^ (2 * t) ≤ 2 ^ (m / 100) := by
    calc C ^ (2 * t) = (C ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ (m / 200)) ^ 2 := Nat.pow_le_pow_left hCt_le 2
      _ = 2 ^ (2 * (m / 200)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (m / 100) := Nat.pow_le_pow_right (by decide) (by omega)
  have huUnit_le : u_unit ≤ 2 ^ (m / 200) := by
    have h1 : L_cb * (C * t) = m / 200 := by
      have : 200 * (L_cb * (C * t)) = m := by
        calc 200 * (L_cb * (C * t)) = K_t * t := by rw [hKt_eq]; ring
          _ = m := hm_eq_t.symm
      omega
    calc u_unit = b_star ^ (C * t) := huunit_def
      _ ≤ (2 ^ L_cb) ^ (C * t) := Nat.pow_le_pow_left hBstar_le_pow _
      _ = 2 ^ (L_cb * (C * t)) := by rw [← pow_mul]
      _ = 2 ^ (m / 200) := by rw [h1]
  have hϱ_le : ϱ ≤ L_cb * t + 3 := by
    have h3Ct : 3 * C ^ t ≤ 2 ^ (L_cb * t + 2) := by
      calc 3 * C ^ t ≤ 4 * (2 ^ L_cb) ^ t := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hC_le_pow t)
        _ = 2 ^ 2 * 2 ^ (L_cb * t) := by rw [← pow_mul]; ring
        _ = 2 ^ (L_cb * t + 2) := by rw [← pow_add, add_comm]
    have := Nat.clog_le_of_le_pow h3Ct; omega
  have hr_le : r ≤ 8 * 2 ^ (m / 200) := by
    calc r = 2 ^ ϱ := hr_def
      _ ≤ 2 ^ (L_cb * t + 3) := Nat.pow_le_pow_right (by decide) hϱ_le
      _ = 8 * 2 ^ (L_cb * t) := by rw [pow_add]; ring
      _ ≤ 8 * 2 ^ (m / 200) := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hLcb_t_le)
  have hsν : s_exp < ν := by omega
  have hμ_ge_2q : 2 * 2 ^ q ≤ μ := by omega
  have hrCt_le_Nb : r ^ (C * t) ≤ N_b := by
    rw [hNb_def, show r ^ (C * t) = 2 ^ (ϱ * (C * t)) by rw [hr_def, ← pow_mul]]
    refine Nat.pow_le_pow_right (by decide) ?_
    have ht_le_m : t ≤ m := by rw [ht_def]; exact Nat.div_le_self m K_t
    have h1 : ϱ ≤ (L_cb + 3) * m := by
      have hA : L_cb * t + 3 ≤ L_cb * m + 3 * m :=
        Nat.add_le_add (Nat.mul_le_mul_left L_cb ht_le_m) (by omega)
      have hB : L_cb * m + 3 * m = (L_cb + 3) * m := by ring
      omega
    have h2 : ϱ * (C * t) ≤ (L_cb + 4) * C * m ^ 2 := by
      calc ϱ * (C * t) ≤ ((L_cb + 3) * m) * (C * m) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left C ht_le_m)
        _ = (L_cb + 3) * C * m ^ 2 := by ring
        _ ≤ (L_cb + 4) * C * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (by omega))
    have h3 : (L_cb + 4) * C * m ^ 2 ≤ P_fix ^ 4 * q ^ 2 := by
      have hm2 : m ^ 2 = K_ξ ^ 2 * q ^ 2 := by rw [hm_def]; ring
      rw [hm2]
      have hA : (L_cb + 4) * C * K_ξ ^ 2 ≤ P_fix ^ 4 := by
        calc _ ≤ P_fix * P_fix * P_fix ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hPf_Lcb hPf_C) (Nat.pow_le_pow_left hPf_Kξ 2)
          _ = P_fix ^ 4 := by ring
      calc (L_cb + 4) * C * (K_ξ ^ 2 * q ^ 2) = ((L_cb + 4) * C * K_ξ ^ 2) * q ^ 2 := by ring
        _ ≤ P_fix ^ 4 * q ^ 2 := Nat.mul_le_mul_right _ hA
    have h4 : P_fix ^ 4 * q ^ 2 ≤ P_fix ^ 12 * q ^ 12 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hPf1 (by decide)) (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have hRw : R ≤ 2 ^ w := by rw [hR_def]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hℓ_ge_ℓ₀ : ℓ₀ ≤ ℓ := by
    rw [hℓ_def]
    exact le_trans (le_trans (by omega : ℓ₀ ≤ P_fix) hPf_le_2q) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2m_lt_2w : 2 ^ m < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h10w_le_ℓ : 10 * w ≤ ℓ := by
    rw [hℓ_def]
    calc 10 * w ≤ 200 * 2 ^ q := by omega
      _ ≤ 2 ^ 8 * 2 ^ q := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (q + 8) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hNb_le : N_b * S ≤ 4 * T := by
    have : N_b * S = 2 ^ ν := by rw [hNb_def, hS_def, hμ_def, ← pow_add, Nat.sub_add_cancel (le_of_lt hsν)]
    rw [this]; exact h2ν_le
  have hT_lt_w : 100 * T < 2 ^ w := by
    have hT_le_sum : T ≤ R + 2 * T + 1 := Nat.le_succ_of_le (Nat.le_add_left_of_le (Nat.le_mul_of_pos_left T (by decide)))
    have hT_le_2ν : T ≤ 2 ^ ν := by rw [hν_def]; exact le_trans hT_le_sum (Nat.le_pow_clog (by decide) _)
    calc 100 * T ≤ 128 * 2 ^ ν := Nat.mul_le_mul (by decide) hT_le_2ν
      _ = 2 ^ (ν + 7) := by rw [pow_add]; ring
      _ < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2p_lt_w : 2 * p < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_trans (by omega : 2 * p ≤ 2 * P_fix)
      (le_trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 12 ≠ 0) P_fix)) (by omega : 2 * P_fix ^ 12 ≤ 2 ^ q)))
      (Nat.pow_le_pow_right (by decide) (by omega))) h2m_lt_2w
  exact ⟨hLcb_eq, hKt_eq, hKξ_eq, hm_def, hℓ_def, hrexp_def, hR_def, hT_def, hsexp_def, hS_def,
     ht_def, huunit_def, hν_def, hμ_def, hNb_def, hw_def, hϱ_def, hr_def,
     hLcb2, hKt_ge, hKξ_ge, hq100, hPf1, hPf_sim, hPf_bkt, hPf_ce, hPf_ram, hPf_C, hPf_prog,
     hPf_p, hPf_l0, hPf_Kξ, hPf_Lcb, hPf12_le, hPf_le_2q, hm_eq_s, hm_eq_t, ht_eq, ht1,
     h4Kt_div_m, ht4_eq, ht4_le_m200, hm_ge_q, hm_lt_2q, le_trans (by decide) hT20, hT20, hν_ge, hν_le, h2ν_le,
     hν_lt_4q, hw_le_20q, h20q_le_2m200, hCt_le, hC2t_le, huUnit_le, hr_le, hrCt_le_Nb, hsν,
     hμ_ge_2q, hRw, hℓ_ge_ℓ₀, h2m_lt_2w, h10w_le_ℓ, hNb_le, hT_lt_w, h2p_lt_w⟩

private lemma choose_speed_params
    (p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ : ℕ)
    (hp2 : 2 ≤ p) (hb_star : 2 ≤ b_star) (hC2 : 2 ≤ C) (hCram1 : 1 ≤ C_ram)
    (hCsim1 : 1 ≤ C_sim) (hCbkt1 : 1 ≤ C_bkt) (hCce1 : 1 ≤ C_ce) :
    ∃ P : SpeedParams, SpeedSpec p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ P := by
  let L_cb : ℕ := Nat.clog 2 (max C b_star + 2)
  let K_t : ℕ := 200 * C * L_cb
  let K_ξ : ℕ := 200 * K_t * (C_ram + 10)
  let P_fix : ℕ :=
    max (max (max C_sim C_bkt) (max C_ce C_ram))
      (max (max C (progLen + 1)) (max (max (p + 10) (ℓ₀ + 10)) (max K_ξ (L_cb + 4))))
  obtain ⟨q_poly, hq_poly⟩ := exists_pow_mul_le_two_pow (10000 * P_fix ^ 12) 12
  let q : ℕ := max q_poly 100
  let m : ℕ := q * K_ξ
  let ℓ : ℕ := 2 ^ m
  let r_exp : ℕ := 2 * 2 ^ q + 10
  let R : ℕ := 2 ^ r_exp
  let T : ℕ := R * ℓ
  let s_exp : ℕ := m / 20
  let S : ℕ := 2 ^ s_exp
  let t : ℕ := m / K_t
  let u_unit : ℕ := b_star ^ (C * t)
  let ν : ℕ := Nat.clog 2 (R + 2 * T + 1)
  let μ : ℕ := ν - s_exp
  let N_b : ℕ := 2 ^ μ
  let w : ℕ := 4 * ν + 100
  let ϱ : ℕ := Nat.clog 2 (3 * C ^ t) + 1
  let r : ℕ := 2 ^ ϱ
  exact ⟨⟨L_cb, K_t, K_ξ, P_fix, q, m, ℓ, r_exp, R, T, s_exp, S, t, u_unit, ν, μ, N_b, w, ϱ, r⟩,
    choose_speed_params_aux p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀
      hp2 hb_star hC2 hCram1 hCsim1 hCbkt1 hCce1
      L_cb K_t K_ξ P_fix q_poly q m ℓ r_exp R T s_exp S t u_unit ν μ N_b w ϱ r
      rfl rfl rfl rfl hq_poly rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

private structure SpeedPre (p C C_ce : ℕ) (P : SpeedParams)
    (H numEdges u nV_r nE_r g_tab numAuxTypes : ℕ) : Prop where
  hE_q : numEdges ≤ 2 ^ (2 * P.q + 3)
  hE_le_2m200 : numEdges ≤ 2 ^ (P.m / 200)
  hH_le_2m200 : H ≤ 2 ^ (P.m / 200)
  hu_S : u ≤ P.S * 2 ^ (9 * P.q + 62)
  hB_le_m15 : 3 * u ≤ 2 ^ (P.m / 15)
  hH_lt : H < 2 ^ P.w
  hE_lt : numEdges < 2 ^ P.w
  hB_lt : 3 * u < 2 ^ P.w
  hu_lt : u < 2 ^ P.w
  ht_lt : P.t < 2 ^ P.w
  hϱ_lt : P.ϱ < 2 ^ P.w
  hNA_lt : numAuxTypes < 2 ^ P.w
  hCB_lt : C * (3 * u) < 2 ^ P.w
  hMW_lt : max 1 (C ^ P.t * (3 * u)) < 2 ^ P.w
  h2MW_lt : 2 * max 1 (C ^ P.t * (3 * u)) < 2 ^ P.w
  h3Ct_lt : 3 * C ^ P.t < 2 ^ P.w
  hCtB_lt : C ^ P.t * (3 * u) < 2 ^ P.w
  hVol_ok : C_ce * ((P.ℓ / (10 * P.w) + 1) ^ 3 *
    (max nV_r (max (2 * u) (C * (3 * u) ^ 2)) + max nE_r (C * (3 * u) ^ 2) +
     max (3 * u) (C * (3 * u)) + max 1 (C ^ P.t * (3 * u)) + H + P.S + numAuxTypes +
     g_tab + P.w + Nat.log2 p + 1) ^ 4 + P.ℓ + 1) ≤ P.ℓ ^ 5
  hCellCap : 3 * C ^ P.t * (1 + P.S) + 3 * C ^ P.t + 3 * C ^ P.t + 3 * C ^ P.t * (C ^ P.t * (3 * u) + 1) ≤
    P.ℓ / (10 * P.w)

private lemma speed_u_vol_bounds
    {p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ H numEdges u nV_r nE_r g_tab numAuxTypes : ℕ}
    (hp2 : 2 ≤ p) {P : SpeedParams} (hS : SpeedSpec p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ P)
    (hH_le_E : H ≤ numEdges) (hE_le : numEdges ≤ C_bkt * (P.μ + 1))
    (hu_le : u ≤ C_bkt * (progLen + 1) * P.S * (P.w + P.ν + 1) ^ 4 + 2 * P.u_unit)
    (hnVr_le : nV_r ≤ C_bkt * (progLen + 1) * P.S * (P.w + P.ν + 1) ^ 4)
    (hnEr_le : nE_r ≤ C_bkt * (progLen + 1) * P.S * (P.w + P.ν + 1) ^ 4)
    (hgtab_le : g_tab ≤ C_bkt * (progLen + 1) ^ 2 * (P.w + P.ν + 1) ^ 8)
    (hNumAux_le : numAuxTypes ≤ C * P.t) :
    SpeedPre p C C_ce P H numEdges u nV_r nE_r g_tab numAuxTypes := by
  let B : ℕ := 3 * u
  let M_W : ℕ := max 1 (C ^ P.t * B)
  have hConstPow : C_bkt * (progLen + 1) ^ 2 * (4 * 2 ^ P.q + 20 * 2 ^ P.q + 1) ^ 8 ≤ 2 ^ (9 * P.q + 60) := by
    have h1 : 4 * 2 ^ P.q + 20 * 2 ^ P.q + 1 ≤ 32 * 2 ^ P.q := by
      have := Nat.one_le_two_pow (n := P.q); omega
    have h2 : (4 * 2 ^ P.q + 20 * 2 ^ P.q + 1) ^ 8 ≤ 2 ^ (8 * P.q + 40) := by
      calc _ ≤ (32 * 2 ^ P.q) ^ 8 := Nat.pow_le_pow_left h1 8
        _ = (2 ^ (P.q + 5)) ^ 8 := by rw [pow_add]; ring
        _ = 2 ^ (8 * P.q + 40) := by rw [← pow_mul]; congr 1; ring
    have h3 : C_bkt * (progLen + 1) ^ 2 ≤ 2 ^ P.q := by
      have hA : C_bkt * (progLen + 1) ^ 2 ≤ P.P_fix ^ 3 := by
        calc _ ≤ P.P_fix * P.P_fix ^ 2 := Nat.mul_le_mul hS.hPf_bkt (Nat.pow_le_pow_left hS.hPf_prog 2)
          _ = P.P_fix ^ 3 := by ring
      have hB : P.P_fix ^ 3 ≤ P.P_fix ^ 12 := Nat.pow_le_pow_right hS.hPf1 (by decide)
      have := hS.hPf12_le; omega
    calc _ ≤ 2 ^ P.q * 2 ^ (8 * P.q + 40) := Nat.mul_le_mul h3 h2
      _ = 2 ^ (9 * P.q + 40) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (9 * P.q + 60) := Nat.pow_le_pow_right (by decide) (by omega)
  have h9q_le : 9 * P.q + 60 ≤ P.m / 200 := by have := hS.hm_ge_q; have := hS.hq100; omega
  have hE_q : numEdges ≤ 2 ^ (2 * P.q + 3) := by
    calc numEdges ≤ C_bkt * (P.μ + 1) := hE_le
      _ ≤ 2 ^ P.q * (8 * 2 ^ P.q) := Nat.mul_le_mul (le_trans hS.hPf_bkt hS.hPf_le_2q) (by have := hS.hμ_def; have := hS.hν_lt_4q; have := Nat.one_le_two_pow (n := P.q); omega)
      _ = 2 ^ (2 * P.q + 3) := by rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, ← pow_add]; congr 1; ring
  have hE_le_2m200 : numEdges ≤ 2 ^ (P.m / 200) := le_trans hE_q (Nat.pow_le_pow_right (by decide) (by omega))
  have hH_le_2m200 : H ≤ 2 ^ (P.m / 200) := le_trans hH_le_E hE_le_2m200
  have hgtab_le_2m200 : g_tab ≤ 2 ^ (P.m / 200) :=
    le_trans (le_trans hgtab_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hS.hν_lt_4q; have := hS.hw_le_20q; omega) 8)))
      (le_trans hConstPow (Nat.pow_le_pow_right (by decide) h9q_le))
  have hProd9q : C_bkt * (progLen + 1) * (P.w + P.ν + 1) ^ 4 ≤ 2 ^ (9 * P.q + 60) := by
    have ha : progLen + 1 ≤ (progLen + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have hb : (P.w + P.ν + 1) ^ 4 ≤ (4 * 2 ^ P.q + 20 * 2 ^ P.q + 1) ^ 8 :=
      le_trans (Nat.pow_le_pow_left (by have := hS.hν_lt_4q; have := hS.hw_le_20q; omega) 4)
        (Nat.pow_le_pow_right (by omega) (by decide))
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left C_bkt ha) hb) hConstPow
  have hProdS_le : C_bkt * (progLen + 1) * P.S * (P.w + P.ν + 1) ^ 4 ≤ P.S * 2 ^ (P.m / 200) := by
    calc _ = P.S * (C_bkt * (progLen + 1) * (P.w + P.ν + 1) ^ 4) := by ring
      _ ≤ P.S * 2 ^ (P.m / 200) := Nat.mul_le_mul_left P.S (le_trans hProd9q (Nat.pow_le_pow_right (by decide) h9q_le))
  have hu_S : u ≤ P.S * 2 ^ (9 * P.q + 62) := by
    have huS : P.u_unit ≤ P.S := le_trans hS.huUnit_le (by rw [hS.hS_def, hS.hsexp_def]; exact Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : u ≤ P.S * 2 ^ (9 * P.q + 60) + 2 * P.S := by
      calc u ≤ P.S * (C_bkt * (progLen + 1) * (P.w + P.ν + 1) ^ 4) + 2 * P.u_unit := by linarith
        _ ≤ P.S * 2 ^ (9 * P.q + 60) + 2 * P.S := Nat.add_le_add (Nat.mul_le_mul_left P.S hProd9q) (Nat.mul_le_mul_left 2 huS)
    have h3 : 2 * P.S ≤ P.S * 2 ^ (9 * P.q + 60) := by
      rw [mul_comm 2 P.S]; exact Nat.mul_le_mul_left P.S (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 9 * P.q + 60))
    calc u ≤ 2 * (P.S * 2 ^ (9 * P.q + 60)) := by omega
      _ = P.S * 2 ^ (9 * P.q + 61) := by rw [pow_succ]; ring
      _ ≤ P.S * 2 ^ (9 * P.q + 62) := Nat.mul_le_mul_left P.S (Nat.pow_le_pow_right (by decide) (by omega))
  have hB_le_m15 : B ≤ 2 ^ (P.m / 15) := by
    have h1 : u ≤ P.S * 2 ^ (P.m / 200) + 2 * 2 ^ (P.m / 200) :=
      le_trans hu_le (Nat.add_le_add hProdS_le (Nat.mul_le_mul_left 2 hS.huUnit_le))
    have hS1 : 1 ≤ P.S := by rw [hS.hS_def]; exact Nat.one_le_two_pow
    have h2 : 2 * 2 ^ (P.m / 200) ≤ 2 * (P.S * 2 ^ (P.m / 200)) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hS1)
    calc B = 3 * u := rfl
      _ ≤ 16 * (P.S * 2 ^ (P.m / 200)) := by omega
      _ = 2 ^ (P.s_exp + P.m / 200 + 4) := by rw [hS.hS_def, ← pow_add, pow_add]; ring
      _ ≤ 2 ^ (P.m / 15) := Nat.pow_le_pow_right (by decide) (by have := hS.hsexp_def; have := hS.hm_ge_q; have := hS.hq100; omega)
  have hMW_le_m10 : M_W ≤ 2 ^ (P.m / 10) := by
    refine max_le Nat.one_le_two_pow ?_
    calc C ^ P.t * B ≤ 2 ^ (P.m / 200) * 2 ^ (P.m / 15) := Nat.mul_le_mul hS.hCt_le hB_le_m15
      _ = 2 ^ (P.m / 200 + P.m / 15) := by rw [← pow_add]
      _ ≤ 2 ^ (P.m / 10) := Nat.pow_le_pow_right (by decide) (by omega)
  have hCB2_le_m6 : C * B ^ 2 ≤ 2 ^ (P.m / 6) := by
    have hC_m200 : C ≤ 2 ^ (P.m / 200) := le_trans (Nat.le_self_pow (by have := hS.ht1; omega : P.t ≠ 0) C) hS.hCt_le
    calc C * B ^ 2 ≤ 2 ^ (P.m / 200) * (2 ^ (P.m / 15)) ^ 2 := Nat.mul_le_mul hC_m200 (Nat.pow_le_pow_left hB_le_m15 2)
      _ = 2 ^ (P.m / 200 + 2 * (P.m / 15)) := by rw [← pow_mul, ← pow_add, mul_comm (P.m / 15) 2]
      _ ≤ 2 ^ (P.m / 6) := Nat.pow_le_pow_right (by decide) (by omega)
  have hNumAux_m5 : numAuxTypes ≤ 2 ^ (P.m / 5) := by
    have ht_le : P.t ≤ 2 ^ (P.m / 200) := by
      have : P.t ≤ P.m := by rw [hS.ht_def]; exact Nat.div_le_self _ _
      exact le_trans (by have := hS.hm_lt_2q; omega : P.t ≤ 20 * 2 ^ P.q) hS.h20q_le_2m200
    have hC_m200 : C ≤ 2 ^ (P.m / 200) := le_trans (Nat.le_self_pow (by have := hS.ht1; omega : P.t ≠ 0) C) hS.hCt_le
    calc numAuxTypes ≤ C * P.t := hNumAux_le
      _ ≤ 2 ^ (P.m / 200) * 2 ^ (P.m / 200) := Nat.mul_le_mul hC_m200 ht_le
      _ = 2 ^ (P.m / 200 + P.m / 200) := by rw [← pow_add]
      _ ≤ 2 ^ (P.m / 5) := Nat.pow_le_pow_right (by decide) (by omega)
  have hVol_ok : C_ce * ((P.ℓ / (10 * P.w) + 1) ^ 3 *
      (max nV_r (max (2 * u) (C * B ^ 2)) + max nE_r (C * B ^ 2) +
       max (3 * u) (C * B) + M_W + H + P.S + numAuxTypes + g_tab + P.w + Nat.log2 p + 1) ^ 4 + P.ℓ + 1) ≤ P.ℓ ^ 5 := by
    have hKsz : max nV_r (max (2 * u) (C * B ^ 2)) + max nE_r (C * B ^ 2) +
        max (3 * u) (C * B) + M_W + H + P.S + numAuxTypes + g_tab + P.w + Nat.log2 p + 1 ≤ 2 ^ (P.m / 4) := by
      have hnVr_m5 : nV_r ≤ 2 ^ (P.m / 5) :=
        le_trans (le_trans hnVr_le hProdS_le) (by rw [hS.hS_def, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := hS.hsexp_def; omega))
      have hnEr_m5 : nE_r ≤ 2 ^ (P.m / 5) :=
        le_trans (le_trans hnEr_le hProdS_le) (by rw [hS.hS_def, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := hS.hsexp_def; omega))
      have hCB2_m5 : C * B ^ 2 ≤ 2 ^ (P.m / 5) := le_trans hCB2_le_m6 (Nat.pow_le_pow_right (by decide) (by omega))
      have h3u_m5 : 3 * u ≤ 2 ^ (P.m / 5) := le_trans hB_le_m15 (Nat.pow_le_pow_right (by decide) (by omega))
      have hCB_m5 : C * B ≤ 2 ^ (P.m / 5) := le_trans (Nat.mul_le_mul_left C (Nat.le_self_pow (by decide) B)) hCB2_m5
      have hMW_m5 : M_W ≤ 2 ^ (P.m / 5) := le_trans hMW_le_m10 (Nat.pow_le_pow_right (by decide) (by omega))
      have hH_m5 : H ≤ 2 ^ (P.m / 5) := le_trans hH_le_2m200 (Nat.pow_le_pow_right (by decide) (by omega))
      have hS_m5 : P.S ≤ 2 ^ (P.m / 5) := by rw [hS.hS_def, hS.hsexp_def]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hg_m5 : g_tab ≤ 2 ^ (P.m / 5) := le_trans hgtab_le_2m200 (Nat.pow_le_pow_right (by decide) (by omega))
      have hw_m5 : P.w ≤ 2 ^ (P.m / 5) := le_trans (le_trans hS.hw_le_20q hS.h20q_le_2m200) (Nat.pow_le_pow_right (by decide) (by omega))
      have hp_m5 : Nat.log2 p ≤ 2 ^ (P.m / 5) :=
        le_trans (le_of_lt ((Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self))
          (le_trans (by have := hS.hPf_p; omega : p ≤ P.P_fix) (le_trans hS.hPf_le_2q (Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; omega))))
      have h16 : 16 * 2 ^ (P.m / 5) ≤ 2 ^ (P.m / 4) := by
        calc 16 * 2 ^ (P.m / 5) = 2 ^ (P.m / 5 + 4) := by rw [pow_add]; ring
          _ ≤ 2 ^ (P.m / 4) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)
      have h1_m5 : 1 ≤ 2 ^ (P.m / 5) := Nat.one_le_two_pow
      have hm1 : max nV_r (max (2 * u) (C * B ^ 2)) ≤ 2 ^ (P.m / 5) := max_le hnVr_m5 (max_le (by omega) hCB2_m5)
      have hm2 : max nE_r (C * B ^ 2) ≤ 2 ^ (P.m / 5) := max_le hnEr_m5 hCB2_m5
      have hm3 : max (3 * u) (C * B) ≤ 2 ^ (P.m / 5) := max_le h3u_m5 hCB_m5
      omega
    have hKsz4 : (max nV_r (max (2 * u) (C * B ^ 2)) + max nE_r (C * B ^ 2) +
        max (3 * u) (C * B) + M_W + H + P.S + numAuxTypes + g_tab + P.w + Nat.log2 p + 1) ^ 4 ≤ P.ℓ := by
      calc _ ≤ (2 ^ (P.m / 4)) ^ 4 := Nat.pow_le_pow_left hKsz 4
        _ = 2 ^ (P.m / 4 * 4) := by rw [← pow_mul]
        _ ≤ 2 ^ P.m := Nat.pow_le_pow_right (by decide) (by omega)
        _ = P.ℓ := hS.hℓ_def.symm
    have hNpkt1 : P.ℓ / (10 * P.w) + 1 ≤ P.ℓ := by
      have : P.ℓ / (10 * P.w) ≤ P.ℓ / 2 := Nat.div_le_div_left (by have := hS.hw_def; omega) (by decide)
      have : 2 ≤ P.ℓ := by rw [hS.hℓ_def]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hS.hm_ge_q; have := hS.hq100; omega : 1 ≤ P.m)
      omega
    have h3Cce : 3 * C_ce ≤ P.ℓ := by
      have h1 : 3 * C_ce ≤ 10000 * P.P_fix ^ 12 := by
        have := Nat.le_self_pow (by decide : 12 ≠ 0) P.P_fix; have := hS.hPf_ce; omega
      rw [hS.hℓ_def]; exact le_trans (le_trans h1 hS.hPf12_le) (Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; omega))
    have hℓ1 : 1 ≤ P.ℓ := by rw [hS.hℓ_def]; exact Nat.one_le_two_pow
    have hℓ_4 : P.ℓ ≤ P.ℓ ^ 4 := Nat.le_self_pow (by decide) P.ℓ
    have h1_4 : 1 ≤ P.ℓ ^ 4 := one_le_pow₀ hℓ1
    calc _ ≤ C_ce * (P.ℓ ^ 3 * P.ℓ + P.ℓ + 1) :=
          Nat.mul_le_mul_left C_ce (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.mul_le_mul (Nat.pow_le_pow_left hNpkt1 3) hKsz4) P.ℓ) 1)
      _ ≤ C_ce * (3 * P.ℓ ^ 4) := by
          have : P.ℓ ^ 3 * P.ℓ = P.ℓ ^ 4 := by ring
          exact Nat.mul_le_mul_left C_ce (by omega)
      _ = (3 * C_ce) * P.ℓ ^ 4 := by ring
      _ ≤ P.ℓ * P.ℓ ^ 4 := Nat.mul_le_mul_right _ h3Cce
      _ = P.ℓ ^ 5 := by ring
  have hCellCap : 3 * C ^ P.t * (1 + P.S) + 3 * C ^ P.t + 3 * C ^ P.t + 3 * C ^ P.t * (C ^ P.t * B + 1) ≤ P.ℓ / (10 * P.w) := by
    have h1 : 3 * C ^ P.t ≤ 2 ^ (P.m / 200 + 2) := by
      calc 3 * C ^ P.t ≤ 4 * 2 ^ (P.m / 200) := Nat.mul_le_mul (by decide) hS.hCt_le
        _ = 2 ^ (P.m / 200 + 2) := by rw [pow_add]; ring
    have h2 : C ^ P.t * B + 1 ≤ 2 ^ (P.m / 10 + 1) := by
      have : C ^ P.t * B ≤ 2 ^ (P.m / 10) := le_trans (le_max_right 1 _) hMW_le_m10
      have : 1 ≤ 2 ^ (P.m / 10) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h3 : 1 + P.S ≤ 2 ^ (P.m / 10 + 1) := by
      have : P.S ≤ 2 ^ (P.m / 10) := by rw [hS.hS_def, hS.hsexp_def]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have : 1 ≤ 2 ^ (P.m / 10) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h4 : 4 * (2 ^ (P.m / 200 + 2) * 2 ^ (P.m / 10 + 1)) ≤ 2 ^ (P.m / 8) := by
      calc _ = 2 ^ (P.m / 200 + P.m / 10 + 5) := by
            rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (P.m / 8) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)
    have h5 : 1 ≤ 2 ^ (P.m / 10 + 1) := Nat.one_le_two_pow
    have hTot : 3 * C ^ P.t * (1 + P.S) + 3 * C ^ P.t + 3 * C ^ P.t + 3 * C ^ P.t * (C ^ P.t * B + 1) ≤ 2 ^ (P.m / 8) := by
      have hA : 3 * C ^ P.t * (1 + P.S) ≤ 2 ^ (P.m / 200 + 2) * 2 ^ (P.m / 10 + 1) := Nat.mul_le_mul h1 h3
      have hB : 3 * C ^ P.t ≤ 2 ^ (P.m / 200 + 2) * 2 ^ (P.m / 10 + 1) := le_trans h1 (Nat.le_mul_of_pos_right _ h5)
      have hC : 3 * C ^ P.t * (C ^ P.t * B + 1) ≤ 2 ^ (P.m / 200 + 2) * 2 ^ (P.m / 10 + 1) := Nat.mul_le_mul h1 h2
      omega
    have hCap : 2 ^ (P.m / 8) * (10 * P.w) ≤ P.ℓ := by
      have h10w : 10 * P.w ≤ 2 ^ (P.m / 200 + 4) := by
        calc 10 * P.w ≤ 16 * (20 * 2 ^ P.q) := by have := hS.hw_le_20q; omega
          _ ≤ 16 * 2 ^ (P.m / 200) := Nat.mul_le_mul_left 16 hS.h20q_le_2m200
          _ = 2 ^ (P.m / 200 + 4) := by rw [pow_add]; ring
      rw [hS.hℓ_def]
      calc 2 ^ (P.m / 8) * (10 * P.w) ≤ 2 ^ (P.m / 8) * 2 ^ (P.m / 200 + 4) := Nat.mul_le_mul_left _ h10w
        _ = 2 ^ (P.m / 8 + P.m / 200 + 4) := by rw [← pow_add, add_assoc]
        _ ≤ 2 ^ P.m := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)
    exact le_trans hTot ((Nat.le_div_iff_mul_le (by have := hS.hw_def; omega)).mpr hCap)
  have h2m_lt_2w := hS.h2m_lt_2w
  exact ⟨hE_q, hE_le_2m200, hH_le_2m200, hu_S, hB_le_m15,
    lt_of_le_of_lt (le_trans hH_le_2m200 (Nat.pow_le_pow_right (by decide) (by omega))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans hE_le_2m200 (Nat.pow_le_pow_right (by decide) (by omega))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans hB_le_m15 (Nat.pow_le_pow_right (by decide) (by omega))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans (by dsimp only [B]; omega : u ≤ B) (le_trans hB_le_m15 (Nat.pow_le_pow_right (by decide) (by omega)))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans (by rw [hS.ht_def]; exact Nat.div_le_self P.m P.K_t)
      (le_trans (by have := hS.hm_lt_2q; omega : P.m ≤ 20 * 2 ^ P.q) (le_trans hS.h20q_le_2m200 (Nat.pow_le_pow_right (by decide) (by omega))))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans (le_of_lt Nat.lt_two_pow_self) (le_trans (le_of_eq hS.hr_def.symm) (le_trans hS.hr_le (by
      calc 8 * 2 ^ (P.m / 200) = 2 ^ (P.m / 200 + 3) := by rw [pow_add]; ring
        _ ≤ 2 ^ P.m := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega))))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans hNumAux_m5 (Nat.pow_le_pow_right (by decide) (by omega))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left C (Nat.le_self_pow (by decide) B)) (le_trans hCB2_le_m6 (Nat.pow_le_pow_right (by decide) (by omega)))) h2m_lt_2w,
    lt_of_le_of_lt (le_trans hMW_le_m10 (Nat.pow_le_pow_right (by decide) (by omega))) h2m_lt_2w,
    lt_of_le_of_lt (by calc 2 * M_W ≤ 2 * 2 ^ (P.m / 10) := Nat.mul_le_mul_left 2 hMW_le_m10
        _ = 2 ^ (P.m / 10 + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ P.m := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)) h2m_lt_2w,
    lt_of_le_of_lt (by calc 3 * C ^ P.t ≤ 4 * 2 ^ (P.m / 200) := Nat.mul_le_mul (by decide) hS.hCt_le
        _ = 2 ^ (P.m / 200 + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ P.m := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)) h2m_lt_2w,
    lt_of_le_of_lt (le_trans (le_max_right 1 _) (le_trans hMW_le_m10 (Nat.pow_le_pow_right (by decide) (by omega)))) h2m_lt_2w,
    hVol_ok, hCellCap⟩

private structure SpeedMaster (p C C_ram C_sim : ℕ) (P : SpeedParams) (H numEdges u : ℕ) : Prop where
  hDsimP_le : 200 * (40 * C_sim) * (p + 10) ≤ 2 ^ (P.q + 4)
  hTH3_T : 40 * C_sim * (C_ram * C ^ P.t * P.r ^ 2 * ((3 * u) / u) * H * P.N_b *
    (Nat.log 2 (H * P.N_b * (3 * u) + 2) + 1) ^ C_ram) ≤ P.T
  hOmax_T : 200 * (40 * C_sim) * (p + 10) * P.w * 2 ^ (P.t / 4) * (C ^ (2 * P.t) * 3 * H * P.N_b) ≤ P.T
  hWmax_T : 200 * (40 * C_sim) * (p + 10) * 2 ^ (P.t / 4) * ((2 * (P.N_b * (numEdges * u))) / 2 ^ P.t) ≤ P.T
  hR_T : 200 * (40 * C_sim) * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R ≤ P.T
  hH3Word : 16 * (C_ram * C ^ P.t * P.r ^ 2 * ((3 * u) / u) * H * P.N_b *
    (Nat.log 2 (H * P.N_b * (3 * u) + 2) + 1) ^ C_ram + 7 + 4 * numEdges + 3 * u + 1) < 2 ^ P.w
  hCmax_lt_w : C ^ P.t * H * P.N_b < 2 ^ P.w
  hOmax_lt_w : C ^ (2 * P.t) * 3 * H * P.N_b < 2 ^ P.w
  hTH3_pos : 1 ≤ H → 1 ≤ C_ram * C ^ P.t * P.r ^ 2 * ((3 * u) / u) * H * P.N_b *
    (Nat.log 2 (H * P.N_b * (3 * u) + 2) + 1) ^ C_ram

private lemma speed_master_bounds
    {p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ H numEdges u nV_r nE_r g_tab numAuxTypes : ℕ}
    (hC2 : 2 ≤ C) (hCram1 : 1 ≤ C_ram) (hCsim1 : 1 ≤ C_sim) (hu1 : 1 ≤ u)
    {P : SpeedParams} (hS : SpeedSpec p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ P)
    (hPre : SpeedPre p C C_ce P H numEdges u nV_r nE_r g_tab numAuxTypes) :
    SpeedMaster p C C_ram C_sim P H numEdges u := by
  let B : ℕ := 3 * u
  let X : ℕ := P.N_b * (numEdges * u)
  let T_H3 : ℕ := C_ram * C ^ P.t * P.r ^ 2 * (B / u) * H * P.N_b * (Nat.log 2 (H * P.N_b * B + 2) + 1) ^ C_ram
  let C_max : ℕ := C ^ P.t * H * P.N_b
  let O_max : ℕ := C ^ (2 * P.t) * 3 * H * P.N_b
  let W_max : ℕ := (2 * X) / 2 ^ P.t
  let D_sim : ℕ := 40 * C_sim
  have hB_ratio : B / u = 3 := by dsimp only [B]; rw [mul_comm, Nat.mul_div_right 3 (by omega)]
  have hPfPow2 : P.P_fix ^ 2 ≤ P.P_fix ^ 12 := Nat.pow_le_pow_right hS.hPf1 (by decide)
  have hDsimP_le : 200 * D_sim * (p + 10) ≤ 2 ^ (P.q + 4) := by
    have hA : C_sim * (p + 10) ≤ P.P_fix ^ 2 := by
      calc _ ≤ P.P_fix * P.P_fix := Nat.mul_le_mul hS.hPf_sim hS.hPf_p
        _ = P.P_fix ^ 2 := by ring
    have h1 : 8000 * (C_sim * (p + 10)) ≤ 10000 * P.P_fix ^ 12 := by omega
    have h2 : 200 * D_sim * (p + 10) = 8000 * (C_sim * (p + 10)) := by dsimp only [D_sim]; ring
    rw [h2]; exact le_trans (le_trans h1 hS.hPf12_le) (Nat.pow_le_pow_right (by decide) (by omega))
  have hX_le : X ≤ P.T * 2 ^ (11 * P.q + 68) := by
    calc X = P.N_b * (numEdges * u) := rfl
      _ ≤ P.N_b * (2 ^ (2 * P.q + 3) * (P.S * 2 ^ (9 * P.q + 62))) :=
          Nat.mul_le_mul_left P.N_b (Nat.mul_le_mul hPre.hE_q hPre.hu_S)
      _ = (P.N_b * P.S) * (2 ^ (2 * P.q + 3) * 2 ^ (9 * P.q + 62)) := by ring
      _ ≤ (4 * P.T) * 2 ^ (11 * P.q + 65) := by
          rw [← pow_add, show (2 * P.q + 3) + (9 * P.q + 62) = 11 * P.q + 65 by omega]
          exact Nat.mul_le_mul_right _ hS.hNb_le
      _ = P.T * 2 ^ (11 * P.q + 67) := by rw [pow_succ, pow_succ]; ring
      _ ≤ P.T * 2 ^ (11 * P.q + 68) := Nat.mul_le_mul_left P.T (Nat.pow_le_pow_right (by decide) (by omega))
  have hTH3_T : D_sim * T_H3 ≤ P.T := by
    have hLog_le : (Nat.log 2 (H * P.N_b * B + 2) + 1) ^ C_ram ≤ 2 ^ (P.m / 200) := by
      have hHNB : H * P.N_b * B + 2 ≤ 2 ^ (2 * P.ν) := by
        have h1 : H * P.N_b * B ≤ 2 ^ (P.m / 200 + P.μ + P.m / 15) := by
          rw [hS.hNb_def]
          calc _ ≤ 2 ^ (P.m / 200) * 2 ^ P.μ * 2 ^ (P.m / 15) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hPre.hH_le_2m200) hPre.hB_le_m15
            _ = 2 ^ (P.m / 200 + P.μ + P.m / 15) := by rw [← pow_add, ← pow_add]
        have h2 : P.m / 200 + P.μ + P.m / 15 + 1 ≤ 2 * P.ν := by
          have := hS.hμ_def; have := hS.hν_ge; have := hS.hrexp_def; have := hS.hsexp_def; omega
        have h3 : 2 ≤ 2 ^ (P.m / 200 + P.μ + P.m / 15) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hS.hm_ge_q; have := hS.hq100; omega : 1 ≤ P.m / 200 + P.μ + P.m / 15)
        calc H * P.N_b * B + 2 ≤ 2 * 2 ^ (P.m / 200 + P.μ + P.m / 15) := by omega
          _ = 2 ^ (P.m / 200 + P.μ + P.m / 15 + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ (2 * P.ν) := Nat.pow_le_pow_right (by decide) h2
      have hLog1 : Nat.log 2 (H * P.N_b * B + 2) + 1 ≤ 2 ^ (P.q + 4) := by
        have h1 : Nat.log 2 (H * P.N_b * B + 2) ≤ 2 * P.ν := by
          have := Nat.log_mono_right (b := 2) hHNB; rwa [Nat.log_pow (by decide)] at this
        calc _ ≤ 16 * 2 ^ P.q := by have := hS.hν_lt_4q; have := Nat.one_le_two_pow (n := P.q); omega
          _ = 2 ^ (P.q + 4) := by rw [pow_add]; ring
      calc _ ≤ (2 ^ (P.q + 4)) ^ C_ram := Nat.pow_le_pow_left hLog1 C_ram
        _ = 2 ^ ((P.q + 4) * C_ram) := by rw [← pow_mul]
        _ ≤ 2 ^ (P.m / 200) := Nat.pow_le_pow_right (by decide) (by
            have hm200 : P.m / 200 = P.q * P.K_t * (C_ram + 10) := by
              have : P.m = 200 * (P.q * P.K_t * (C_ram + 10)) := by rw [hS.hm_def, hS.hKξ_eq]; ring
              omega
            rw [hm200]
            have hA : P.q + 4 ≤ P.q * P.K_t := by
              calc P.q + 4 ≤ P.q * 2 := by have := hS.hq100; omega
                _ ≤ P.q * P.K_t := Nat.mul_le_mul_left P.q (by have := hS.hKt_ge; omega)
            exact Nat.mul_le_mul hA (by omega))
    have hCram3 : D_sim * C_ram * 3 ≤ 2 ^ (P.m / 200) := by
      have hA : C_sim * C_ram ≤ P.P_fix ^ 2 := by
        calc _ ≤ P.P_fix * P.P_fix := Nat.mul_le_mul hS.hPf_sim hS.hPf_ram
          _ = P.P_fix ^ 2 := by ring
      have h1 : 120 * (C_sim * C_ram) ≤ 10000 * P.P_fix ^ 12 := by omega
      have h2 : D_sim * C_ram * 3 = 120 * (C_sim * C_ram) := by dsimp only [D_sim]; ring
      rw [h2]; exact le_trans (le_trans h1 hS.hPf12_le) (Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; omega))
    have hr2_le : P.r ^ 2 ≤ 2 ^ (3 * (P.m / 200)) := by
      calc P.r ^ 2 ≤ (8 * 2 ^ (P.m / 200)) ^ 2 := Nat.pow_le_pow_left hS.hr_le 2
        _ = 2 ^ (2 * (P.m / 200) + 6) := by rw [mul_pow, ← pow_mul, mul_comm (P.m / 200) 2, pow_add]; ring
        _ ≤ 2 ^ (3 * (P.m / 200)) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)
    have h4 : 4 * (D_sim * T_H3) ≤ 4 * P.T := by
      have hFactor : 4 * (D_sim * C_ram * 3 * C ^ P.t * P.r ^ 2 * H * (Nat.log 2 (H * P.N_b * B + 2) + 1) ^ C_ram) ≤ P.S := by
        rw [hS.hS_def, hS.hsexp_def]
        calc _ ≤ 2 ^ 2 * (2 ^ (P.m / 200) * 2 ^ (P.m / 200) * 2 ^ (3 * (P.m / 200)) * 2 ^ (P.m / 200) * 2 ^ (P.m / 200)) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hCram3 hS.hCt_le) hr2_le) hPre.hH_le_2m200) hLog_le)
          _ = 2 ^ (2 + 7 * (P.m / 200)) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (P.m / 20) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)
      calc 4 * (D_sim * T_H3)
          = (4 * (D_sim * C_ram * 3 * C ^ P.t * P.r ^ 2 * H * (Nat.log 2 (H * P.N_b * B + 2) + 1) ^ C_ram)) * P.N_b := by
              dsimp only [T_H3]; rw [hB_ratio]; ring
        _ ≤ P.S * P.N_b := Nat.mul_le_mul_right P.N_b hFactor
        _ = P.N_b * P.S := mul_comm P.S P.N_b
        _ ≤ 4 * P.T := hS.hNb_le
    omega
  have hOmax_T : 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * O_max ≤ P.T := by
    have h4 : 4 * (200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * O_max) ≤ 4 * P.T := by
      have hFactor : 4 * (200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * (C ^ (2 * P.t) * 3 * H)) ≤ P.S := by
        have hDP : 200 * D_sim * (p + 10) ≤ 2 ^ (P.m / 200) := le_trans hDsimP_le (Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega))
        have hw1 : P.w ≤ 2 ^ (P.m / 200) := le_trans hS.hw_le_20q hS.h20q_le_2m200
        have ht1 : 2 ^ (P.t / 4) ≤ 2 ^ (P.m / 200) := Nat.pow_le_pow_right (by decide) hS.ht4_le_m200
        rw [hS.hS_def, hS.hsexp_def]
        calc _ ≤ 2 ^ 2 * (2 ^ (P.m / 200) * 2 ^ (P.m / 200) * 2 ^ (P.m / 200) * (2 ^ (P.m / 100) * 2 ^ 2 * 2 ^ (P.m / 200))) :=
              Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hDP hw1) ht1)
                (Nat.mul_le_mul (Nat.mul_le_mul hS.hC2t_le (by decide)) hPre.hH_le_2m200))
          _ = 2 ^ (4 + 4 * (P.m / 200) + P.m / 100) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (P.m / 20) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega)
      calc 4 * (200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * O_max)
          = (4 * (200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * (C ^ (2 * P.t) * 3 * H))) * P.N_b := by dsimp only [O_max]; ring
        _ ≤ P.S * P.N_b := Nat.mul_le_mul_right P.N_b hFactor
        _ = P.N_b * P.S := mul_comm P.S P.N_b
        _ ≤ 4 * P.T := hS.hNb_le
    omega
  have hWmax_T : 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * W_max ≤ P.T := by
    have hPowT : 2 ^ P.t * (200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * W_max) ≤ 2 ^ P.t * P.T := by
      have hMulW : 2 ^ P.t * W_max ≤ 2 * X := Nat.mul_div_le (2 * X) (2 ^ P.t)
      have hExp : 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * (2 * 2 ^ (11 * P.q + 68)) ≤ 2 ^ P.t := by
        calc _ ≤ 2 ^ (P.q + 4) * 2 ^ (P.t / 4) * (2 ^ 1 * 2 ^ (11 * P.q + 68)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDsimP_le)
          _ = 2 ^ (12 * P.q + 73 + P.t / 4) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by decide) (by
              have ht2200 : 2200 * P.q ≤ P.t := by
                rw [hS.ht_eq]; calc 2200 * P.q = P.q * 2200 := mul_comm _ _
                  _ ≤ P.q * (200 * (C_ram + 10)) := Nat.mul_le_mul_left P.q (by omega)
              have := hS.hq100; omega)
      calc 2 ^ P.t * (200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * W_max)
          = 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * (2 ^ P.t * W_max) := by ring
        _ ≤ 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * (2 * X) := Nat.mul_le_mul_left _ hMulW
        _ ≤ 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * (2 * (P.T * 2 ^ (11 * P.q + 68))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hX_le)
        _ = (200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * (2 * 2 ^ (11 * P.q + 68))) * P.T := by ring
        _ ≤ 2 ^ P.t * P.T := Nat.mul_le_mul_right P.T hExp
    exact Nat.le_of_mul_le_mul_left hPowT (Nat.two_pow_pos P.t)
  have hR_T : 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R ≤ P.T := by
    have hFac : 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) ≤ P.ℓ := by
      have hDP : 200 * D_sim * (p + 10) ≤ 2 ^ (P.m / 200) := le_trans hDsimP_le (Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; omega))
      have hw1 : P.w ≤ 2 ^ (P.m / 200) := le_trans hS.hw_le_20q hS.h20q_le_2m200
      have ht1 : 2 ^ (P.t / 4) ≤ 2 ^ (P.m / 200) := Nat.pow_le_pow_right (by decide) hS.ht4_le_m200
      rw [hS.hℓ_def]
      calc _ ≤ 2 ^ (P.m / 200) * 2 ^ (P.m / 200) * 2 ^ (P.m / 200) := Nat.mul_le_mul (Nat.mul_le_mul hDP hw1) ht1
        _ = 2 ^ (3 * (P.m / 200)) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ P.m := Nat.pow_le_pow_right (by decide) (by omega)
    calc _ ≤ P.ℓ * P.R := Nat.mul_le_mul_right P.R hFac
      _ = P.T := by rw [hS.hT_def, mul_comm]
  have hD1 : 1 ≤ D_sim := by dsimp only [D_sim]; omega
  have hOmax_le_T : D_sim * O_max ≤ P.T := le_trans (by
    have h1 : 1 ≤ 200 * (p + 10) * P.w * 2 ^ (P.t / 4) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by have := hS.hw_def; omega)) (Nat.two_pow_pos _)
    have h2 := Nat.mul_le_mul_left (D_sim * O_max) h1; linarith) hOmax_T
  have hCmax_le_Omax : C_max ≤ O_max := by
    dsimp only [C_max, O_max]
    have h1 : C ^ P.t ≤ C ^ (2 * P.t) * 3 :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_right _ (by decide))
    calc C ^ P.t * H * P.N_b = C ^ P.t * (H * P.N_b) := by ring
      _ ≤ (C ^ (2 * P.t) * 3) * (H * P.N_b) := Nat.mul_le_mul_right _ h1
      _ = C ^ (2 * P.t) * 3 * H * P.N_b := by ring
  have hE_le_T : numEdges ≤ P.T := by
    rw [hS.hT_def]; exact le_trans (le_trans hPre.hE_le_2m200 (by rw [hS.hℓ_def]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_mul_of_pos_left P.ℓ (by rw [hS.hR_def]; exact Nat.two_pow_pos _))
  have hB_le_T : B ≤ P.T := by
    rw [hS.hT_def]; exact le_trans (le_trans hPre.hB_le_m15 (by rw [hS.hℓ_def]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_mul_of_pos_left P.ℓ (by rw [hS.hR_def]; exact Nat.two_pow_pos _))
  have hTH3_le_T : T_H3 ≤ P.T := le_trans (Nat.le_mul_of_pos_left _ hD1) hTH3_T
  have hOmax_lt_w : O_max < 2 ^ P.w := lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ hD1) hOmax_le_T) (by have := hS.hT_lt_w; omega)
  exact ⟨hDsimP_le, hTH3_T, hOmax_T, hWmax_T, hR_T,
    by dsimp only [T_H3, B] at hTH3_le_T hB_le_T; have := hS.hT_lt_w; have := hS.hT20; omega,
    lt_of_le_of_lt hCmax_le_Omax hOmax_lt_w, hOmax_lt_w,
    fun hH1 => by
      rw [show (3 * u) / u = 3 from hB_ratio]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        hCram1 (Nat.pow_pos (by omega))) (Nat.pow_pos (by rw [hS.hr_def]; exact Nat.two_pow_pos _)))
        (by decide)) hH1) (by rw [hS.hNb_def]; exact Nat.two_pow_pos _)) (Nat.pow_pos (by omega))⟩

private lemma speed_post_bounds
    {p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ H numEdges u nV_r nE_r g_tab numAuxTypes j bV bE : ℕ}
    (hC2 : 2 ≤ C) (hCsim1 : 1 ≤ C_sim)
    {P : SpeedParams} (hS : SpeedSpec p b_star C C_ram progLen C_sim C_bkt C_ce ℓ₀ P)
    (hPre : SpeedPre p C C_ce P H numEdges u nV_r nE_r g_tab numAuxTypes)
    (hM : SpeedMaster p C C_ram C_sim P H numEdges u)
    (hj1 : 1 ≤ j) (hj_le : j ≤ 2 ^ (2 ^ P.q))
    (hbV : bV ≤ j * (P.ℓ * 2 ^ (P.t / 4))) (hbE : bE ≤ j * (P.ℓ * 2 ^ (P.t / 4))) :
    let T_H3 : ℕ := C_ram * C ^ P.t * P.r ^ 2 * ((3 * u) / u) * H * P.N_b *
      (Nat.log 2 (H * P.N_b * (3 * u) + 2) + 1) ^ C_ram
    let memBound : ℕ := T_H3 + 7 + 4 * numEdges + 16
    let C_max : ℕ := C ^ P.t * H * P.N_b
    let O_max : ℕ := C ^ (2 * P.t) * 3 * H * P.N_b
    let W_max : ℕ := (2 * (P.N_b * (numEdges * u))) / 2 ^ P.t
    let P_max : ℕ := H * P.N_b + P.R + P.S + 5 * O_max + 2 * (W_max / P.w)
    let R_D : ℕ := 20 + (7 + 4 * numEdges) + 16 * bV
    R_D ≤ P.R ∧ j < 2 ^ P.w ∧
    2 * (memBound + R_D + 32 + 2 * O_max + W_max + j * P.ℓ + bE + C_max + 1) < 2 ^ P.w ∧
    C_sim * (T_H3 + R_D + C_max + O_max + W_max + P_max * P.w +
      (P_max / (j * (P.ℓ / (10 * P.w))) + 1) * (j * P.ℓ + bE + bV * (p + 1) + 1) +
      P.w + p + 1) ≤ P.T - 6 := by
  let D_sim : ℕ := 40 * C_sim
  let T_H3 : ℕ := C_ram * C ^ P.t * P.r ^ 2 * ((3 * u) / u) * H * P.N_b *
    (Nat.log 2 (H * P.N_b * (3 * u) + 2) + 1) ^ C_ram
  let C_max : ℕ := C ^ P.t * H * P.N_b
  let O_max : ℕ := C ^ (2 * P.t) * 3 * H * P.N_b
  let W_max : ℕ := (2 * (P.N_b * (numEdges * u))) / 2 ^ P.t
  let P_max : ℕ := H * P.N_b + P.R + P.S + 5 * O_max + 2 * (W_max / P.w)
  let R_D : ℕ := 20 + (7 + 4 * numEdges) + 16 * bV
  have hD1 : 1 ≤ D_sim := by dsimp only [D_sim]; omega
  have hTH3_T : D_sim * T_H3 ≤ P.T := hM.hTH3_T
  have hOmax_T : 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * O_max ≤ P.T := hM.hOmax_T
  have hWmax_T : 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * W_max ≤ P.T := hM.hWmax_T
  have hR_T : 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R ≤ P.T := hM.hR_T
  have hCmax_le_Omax : C_max ≤ O_max := by
    dsimp only [C_max, O_max]
    have h1 : C ^ P.t ≤ C ^ (2 * P.t) * 3 :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_right _ (by decide))
    calc C ^ P.t * H * P.N_b = C ^ P.t * (H * P.N_b) := by ring
      _ ≤ (C ^ (2 * P.t) * 3) * (H * P.N_b) := Nat.mul_le_mul_right _ h1
      _ = C ^ (2 * P.t) * 3 * H * P.N_b := by ring
  have hHNb_le_Omax : H * P.N_b ≤ O_max := by
    dsimp only [O_max]
    have h1 : 1 ≤ C ^ (2 * P.t) * 3 := Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)
    calc H * P.N_b = 1 * (H * P.N_b) := (one_mul _).symm
      _ ≤ (C ^ (2 * P.t) * 3) * (H * P.N_b) := Nat.mul_le_mul_right _ h1
      _ = C ^ (2 * P.t) * 3 * H * P.N_b := by ring
  have hS_le_R : P.S ≤ P.R := by
    rw [hS.hS_def, hS.hR_def, hS.hsexp_def, hS.hrexp_def]
    exact Nat.pow_le_pow_right (by decide) (by have := hS.hm_lt_2q; omega)
  have hOmax_le_T : D_sim * O_max ≤ P.T := le_trans (by
    have h1 : 1 ≤ 200 * (p + 10) * P.w * 2 ^ (P.t / 4) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by have := hS.hw_def; omega)) (Nat.two_pow_pos _)
    have h2 := Nat.mul_le_mul_left (D_sim * O_max) h1; linarith) hOmax_T
  have hWmax_le_T : D_sim * W_max ≤ P.T := le_trans (by
    have h1 : 1 ≤ 200 * (p + 10) * 2 ^ (P.t / 4) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.two_pow_pos _)
    have h2 := Nat.mul_le_mul_left (D_sim * W_max) h1; linarith) hWmax_T
  have hR_le_T : D_sim * P.R ≤ P.T := le_trans (by
    have h1 : 1 ≤ 200 * (p + 10) * P.w * 2 ^ (P.t / 4) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by have := hS.hw_def; omega)) (Nat.two_pow_pos _)
    have h2 := Nat.mul_le_mul_left (D_sim * P.R) h1; linarith) hR_T
  have hCmax_le_T : D_sim * C_max ≤ P.T := le_trans (Nat.mul_le_mul_left D_sim hCmax_le_Omax) hOmax_le_T
  have hE_le_T : numEdges ≤ P.T := by
    rw [hS.hT_def]; exact le_trans (le_trans hPre.hE_le_2m200 (by rw [hS.hℓ_def]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.le_mul_of_pos_left P.ℓ (by rw [hS.hR_def]; exact Nat.two_pow_pos _))
  have hTH3_le_T : T_H3 ≤ P.T := le_trans (Nat.le_mul_of_pos_left _ hD1) hTH3_T
  have hbV_pow : bV ≤ 2 ^ (2 ^ P.q + P.m + P.m / 200) := by
    calc bV ≤ j * (P.ℓ * 2 ^ (P.t / 4)) := hbV
      _ ≤ 2 ^ (2 ^ P.q) * (2 ^ P.m * 2 ^ (P.m / 200)) :=
          Nat.mul_le_mul hj_le (Nat.mul_le_mul (le_of_eq hS.hℓ_def) (Nat.pow_le_pow_right (by decide) hS.ht4_le_m200))
      _ = 2 ^ (2 ^ P.q + P.m + P.m / 200) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hRD_le_R : R_D ≤ P.R := by
    dsimp only [R_D]; rw [hS.hR_def, hS.hrexp_def]
    have h1 : 20 + (7 + 4 * numEdges) ≤ 2 ^ (2 ^ P.q + P.m + P.m / 200) := by
      have h8 : 8 ≤ 2 ^ (P.m / 200) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hS.hm_ge_q; have := hS.hq100; omega : 3 ≤ P.m / 200)
      have h2 : 20 + (7 + 4 * numEdges) ≤ 8 * 2 ^ (P.m / 200) := by have := hPre.hE_le_2m200; omega
      calc _ ≤ 2 ^ (P.m / 200 + 3) := by rw [pow_add]; omega
        _ ≤ 2 ^ (2 ^ P.q + P.m + P.m / 200) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_ge_q; have := hS.hq100; have := Nat.one_le_two_pow (n := P.q); omega)
    calc 20 + (7 + 4 * numEdges) + 16 * bV ≤ 32 * 2 ^ (2 ^ P.q + P.m + P.m / 200) := by omega
      _ = 2 ^ (2 ^ P.q + P.m + P.m / 200 + 5) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 * 2 ^ P.q + 10) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_lt_2q; omega)
  have hRD_le_T : D_sim * R_D ≤ P.T := le_trans (Nat.mul_le_mul_left D_sim hRD_le_R) hR_le_T
  have hBatch1_T : D_sim * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4)) ≤ P.T := by
    have hFac : D_sim * (p + 4) * j * 2 ^ (P.t / 4) ≤ P.R := by
      have hDP : D_sim * (p + 4) ≤ 2 ^ (P.q + 4) := le_trans (Nat.mul_le_mul (by omega : D_sim ≤ 200 * D_sim) (by omega)) hM.hDsimP_le
      rw [hS.hR_def, hS.hrexp_def]
      calc D_sim * (p + 4) * j * 2 ^ (P.t / 4)
          ≤ 2 ^ (P.q + 4) * 2 ^ (2 ^ P.q) * 2 ^ (P.m / 200) :=
            Nat.mul_le_mul (Nat.mul_le_mul hDP hj_le) (Nat.pow_le_pow_right (by decide) hS.ht4_le_m200)
        _ = 2 ^ (P.q + 4 + 2 ^ P.q + P.m / 200) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (2 * 2 ^ P.q + 10) := Nat.pow_le_pow_right (by decide) (by have := hS.hm_lt_2q; have := hS.hm_ge_q; omega)
    calc _ = (D_sim * (p + 4) * j * 2 ^ (P.t / 4)) * P.ℓ := by ring
      _ ≤ P.R * P.ℓ := Nat.mul_le_mul_right P.ℓ hFac
      _ = P.T := hS.hT_def.symm
  have hPmaxW_le : P.w * P_max ≤ 6 * (P.w * O_max) + 2 * (P.w * P.R) + 2 * W_max := by
    have hWw : P.w * (W_max / P.w) ≤ W_max := Nat.mul_div_le W_max P.w
    dsimp only [P_max]
    have h1 : P.w * (H * P.N_b) ≤ P.w * O_max := Nat.mul_le_mul_left P.w hHNb_le_Omax
    have h2 : P.w * P.S ≤ P.w * P.R := Nat.mul_le_mul_left P.w hS_le_R
    have h3 : P.w * (2 * (W_max / P.w)) = 2 * (P.w * (W_max / P.w)) := by ring
    have h4 : P.w * (H * P.N_b + P.R + P.S + 5 * O_max + 2 * (W_max / P.w)) =
        P.w * (H * P.N_b) + P.w * P.R + P.w * P.S + 5 * (P.w * O_max) + P.w * (2 * (W_max / P.w)) := by ring
    omega
  have hPmaxW_T : D_sim * (P_max * P.w) ≤ 3 * P.T := by
    have h200p : 6 ≤ 200 * (p + 10) * 2 ^ (P.t / 4) :=
      le_trans (by omega : 6 ≤ 200 * (p + 10)) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    have hA : D_sim * (6 * (P.w * O_max)) ≤ P.T := le_trans (by
      calc _ = 6 * (D_sim * P.w * O_max) := by ring
        _ ≤ (200 * (p + 10) * 2 ^ (P.t / 4)) * (D_sim * P.w * O_max) := Nat.mul_le_mul_right _ h200p
        _ = 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * O_max := by ring) hOmax_T
    have hB : D_sim * (2 * (P.w * P.R)) ≤ P.T := le_trans (by
      calc _ = 2 * (D_sim * P.w * P.R) := by ring
        _ ≤ (200 * (p + 10) * 2 ^ (P.t / 4)) * (D_sim * P.w * P.R) := Nat.mul_le_mul_right _ (by omega)
        _ = 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R := by ring) hR_T
    have hC : D_sim * (2 * W_max) ≤ P.T := le_trans (by
      calc _ = 2 * (D_sim * W_max) := by ring
        _ ≤ (200 * (p + 10) * 2 ^ (P.t / 4)) * (D_sim * W_max) := Nat.mul_le_mul_right _ (by omega)
        _ = 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * W_max := by ring) hWmax_T
    have hMul : D_sim * (P_max * P.w) ≤ D_sim * (6 * (P.w * O_max) + 2 * (P.w * P.R) + 2 * W_max) := by
      rw [mul_comm P_max P.w]; exact Nat.mul_le_mul_left D_sim hPmaxW_le
    linarith
  have hBatch_T : D_sim * ((P_max / (j * (P.ℓ / (10 * P.w))) + 1) * (j * P.ℓ + bE + bV * (p + 1) + 1)) ≤ 4 * P.T := by
    let N_pkt : ℕ := P.ℓ / (10 * P.w)
    have hNpkt1 : 1 ≤ N_pkt := (Nat.le_div_iff_mul_le (by have := hS.hw_def; omega)).mpr (by have := hS.h10w_le_ℓ; omega)
    have hℓ_le_Npkt : P.ℓ ≤ 20 * P.w * N_pkt := by
      have hdm := Nat.div_add_mod P.ℓ (10 * P.w)
      have hmd := Nat.mod_lt P.ℓ (show 0 < 10 * P.w by have := hS.hw_def; omega)
      have h10 : 10 * P.w ≤ 10 * P.w * N_pkt := Nat.le_mul_of_pos_right _ hNpkt1
      have h20 : 10 * P.w * N_pkt + 10 * P.w * N_pkt = 20 * P.w * N_pkt := by ring
      dsimp only [N_pkt] at *; omega
    have hNetCost : j * P.ℓ + bE + bV * (p + 1) + 1 ≤ (p + 4) * j * P.ℓ * 2 ^ (P.t / 4) := by
      have h1 : 1 ≤ j * P.ℓ * 2 ^ (P.t / 4) :=
        Nat.mul_pos (Nat.mul_pos hj1 (by rw [hS.hℓ_def]; exact Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      have h2 : j * P.ℓ ≤ j * P.ℓ * 2 ^ (P.t / 4) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      have h3 : bE ≤ j * P.ℓ * 2 ^ (P.t / 4) := by simpa [mul_assoc] using hbE
      have h4 : bV * (p + 1) ≤ (p + 1) * (j * P.ℓ * 2 ^ (P.t / 4)) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (p + 1) (by simpa [mul_assoc] using hbV)
      linarith
    have hDivTerm : (P_max / (j * N_pkt)) * (j * P.ℓ) ≤ 20 * (P.w * P_max) := by
      calc _ ≤ (P_max / (j * N_pkt)) * (j * (20 * P.w * N_pkt)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left j hℓ_le_Npkt)
        _ = 20 * P.w * ((j * N_pkt) * (P_max / (j * N_pkt))) := by ring
        _ ≤ 20 * P.w * P_max := Nat.mul_le_mul_left (20 * P.w) (Nat.mul_div_le P_max (j * N_pkt))
        _ = 20 * (P.w * P_max) := by ring
    have hMainTerm : D_sim * ((P_max / (j * N_pkt)) * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4))) ≤ 3 * P.T := by
      have h1 : D_sim * ((P_max / (j * N_pkt)) * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4)))
          ≤ 20 * D_sim * (p + 4) * 2 ^ (P.t / 4) * (P.w * P_max) := by
        calc _ = D_sim * (p + 4) * 2 ^ (P.t / 4) * ((P_max / (j * N_pkt)) * (j * P.ℓ)) := by ring
          _ ≤ D_sim * (p + 4) * 2 ^ (P.t / 4) * (20 * (P.w * P_max)) := Nat.mul_le_mul_left _ hDivTerm
          _ = 20 * D_sim * (p + 4) * 2 ^ (P.t / 4) * (P.w * P_max) := by ring
      have h2 := Nat.mul_le_mul_left (20 * D_sim * (p + 4) * 2 ^ (P.t / 4)) hPmaxW_le
      have hA : 20 * D_sim * (p + 4) * 2 ^ (P.t / 4) * (6 * (P.w * O_max)) ≤ P.T :=
        le_trans (by
          calc _ = (120 * (p + 4)) * (D_sim * P.w * 2 ^ (P.t / 4) * O_max) := by ring
            _ ≤ (200 * (p + 10)) * (D_sim * P.w * 2 ^ (P.t / 4) * O_max) := Nat.mul_le_mul_right _ (by omega)
            _ = 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * O_max := by ring) hOmax_T
      have hB : 20 * D_sim * (p + 4) * 2 ^ (P.t / 4) * (2 * (P.w * P.R)) ≤ P.T :=
        le_trans (by
          calc _ = (40 * (p + 4)) * (D_sim * P.w * 2 ^ (P.t / 4) * P.R) := by ring
            _ ≤ (200 * (p + 10)) * (D_sim * P.w * 2 ^ (P.t / 4) * P.R) := Nat.mul_le_mul_right _ (by omega)
            _ = 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R := by ring) hR_T
      have hC : 20 * D_sim * (p + 4) * 2 ^ (P.t / 4) * (2 * W_max) ≤ P.T :=
        le_trans (by
          calc _ = (40 * (p + 4)) * (D_sim * 2 ^ (P.t / 4) * W_max) := by ring
            _ ≤ (200 * (p + 10)) * (D_sim * 2 ^ (P.t / 4) * W_max) := Nat.mul_le_mul_right _ (by omega)
            _ = 200 * D_sim * (p + 10) * 2 ^ (P.t / 4) * W_max := by ring) hWmax_T
      linarith
    have hDist : D_sim * ((P_max / (j * N_pkt) + 1) * (j * P.ℓ + bE + bV * (p + 1) + 1)) ≤
        D_sim * ((P_max / (j * N_pkt)) * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4))) +
        D_sim * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4)) := by
      have h1 := Nat.mul_le_mul_left D_sim (Nat.mul_le_mul_left (P_max / (j * N_pkt) + 1) hNetCost)
      have h2 : D_sim * ((P_max / (j * N_pkt) + 1) * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4))) =
          D_sim * ((P_max / (j * N_pkt)) * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4))) +
          D_sim * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4)) := by ring
      omega
    dsimp only [N_pkt] at hDist hMainTerm; omega
  have hwp_T : D_sim * (P.w + p + 1) ≤ P.T := by
    have h1 : P.w + p + 1 ≤ 200 * (p + 10) * P.w := by
      have hw4 : 4 ≤ P.w := by have := hS.hw_def; omega
      have hA : P.w ≤ 100 * (p + 10) * P.w := Nat.le_mul_of_pos_left _ (by omega)
      have hB : p + 1 ≤ 100 * (p + 10) * P.w :=
        le_trans (by omega : p + 1 ≤ 100 * (p + 10)) (Nat.le_mul_of_pos_right _ (by omega))
      have hC : 100 * (p + 10) * P.w + 100 * (p + 10) * P.w = 200 * (p + 10) * P.w := by ring
      omega
    have h2 : D_sim * (P.w + p + 1) ≤ 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R := by
      have hR1 : 1 ≤ P.R := by rw [hS.hR_def]; exact Nat.one_le_two_pow
      calc D_sim * (P.w + p + 1) ≤ D_sim * (200 * (p + 10) * P.w) := Nat.mul_le_mul_left D_sim h1
        _ = 200 * D_sim * (p + 10) * P.w := by ring
        _ ≤ (200 * D_sim * (p + 10) * P.w) * (2 ^ (P.t / 4) * P.R) :=
            Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) hR1)
        _ = 200 * D_sim * (p + 10) * P.w * 2 ^ (P.t / 4) * P.R := by ring
    exact le_trans h2 hR_T
  refine ⟨hRD_le_R, lt_of_le_of_lt hj_le (Nat.pow_lt_pow_right (by decide) (by have := hS.hw_def; have := hS.hν_ge; have := hS.hrexp_def; omega)), ?_, ?_⟩
  · have h2 : R_D ≤ P.T := le_trans (Nat.le_mul_of_pos_left _ hD1) hRD_le_T
    have h3 : C_max ≤ P.T := le_trans (Nat.le_mul_of_pos_left _ hD1) hCmax_le_T
    have h4 : O_max ≤ P.T := le_trans (Nat.le_mul_of_pos_left _ hD1) hOmax_le_T
    have h5 : W_max ≤ P.T := le_trans (Nat.le_mul_of_pos_left _ hD1) hWmax_le_T
    have h6 : j * P.ℓ ≤ P.T := le_trans (by
      have : 1 ≤ D_sim * (p + 4) * 2 ^ (P.t / 4) := Nat.mul_pos (Nat.mul_pos hD1 (by omega)) (Nat.two_pow_pos _)
      calc j * P.ℓ = (j * P.ℓ) * 1 := (mul_one _).symm
        _ ≤ (j * P.ℓ) * (D_sim * (p + 4) * 2 ^ (P.t / 4)) := Nat.mul_le_mul_left _ this
        _ = D_sim * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4)) := by ring) hBatch1_T
    have h7 : bE ≤ P.T := le_trans (by
      have hA : bE ≤ j * P.ℓ * 2 ^ (P.t / 4) := by simpa [mul_assoc] using hbE
      have hB : 1 ≤ D_sim * (p + 4) := Nat.mul_pos hD1 (by omega)
      calc bE ≤ (j * P.ℓ * 2 ^ (P.t / 4)) * 1 := by simpa using hA
        _ ≤ (j * P.ℓ * 2 ^ (P.t / 4)) * (D_sim * (p + 4)) := Nat.mul_le_mul_left _ hB
        _ = D_sim * ((p + 4) * j * P.ℓ * 2 ^ (P.t / 4)) := by ring) hBatch1_T
    have := hS.hT_lt_w; have := hS.hT20; omega
  · have hSum : 40 * (C_sim * (T_H3 + R_D + C_max + O_max + W_max + P_max * P.w +
        (P_max / (j * (P.ℓ / (10 * P.w))) + 1) * (j * P.ℓ + bE + bV * (p + 1) + 1) + P.w + p + 1)) ≤ 13 * P.T := by
      have hExpand : 40 * (C_sim * (T_H3 + R_D + C_max + O_max + W_max + P_max * P.w +
          (P_max / (j * (P.ℓ / (10 * P.w))) + 1) * (j * P.ℓ + bE + bV * (p + 1) + 1) + P.w + p + 1)) =
          D_sim * T_H3 + D_sim * R_D + D_sim * C_max + D_sim * O_max + D_sim * W_max +
          D_sim * (P_max * P.w) +
          D_sim * ((P_max / (j * (P.ℓ / (10 * P.w))) + 1) * (j * P.ℓ + bE + bV * (p + 1) + 1)) +
          D_sim * (P.w + p + 1) := by dsimp only [D_sim]; ring
      omega
    dsimp only [T_H3, R_D, C_max, O_max, W_max, P_max] at hSum
    have := hS.hT20; omega

private lemma sanitize_att_exists
    {w numIdx : ℕ} {numCells : Fin numIdx → ℕ} {cellNumAtt : (ι : Fin numIdx) → Fin (numCells ι) → ℕ}
    (cellAtt : (ι : Fin numIdx) → (c : Fin (numCells ι)) → Fin (cellNumAtt ι c) → Fin 7 → ℕ) :
    ∃ cellAtt' : (ι : Fin numIdx) → (c : Fin (numCells ι)) → Fin (cellNumAtt ι c) → Fin 7 → ℕ,
      (∀ ι c j' f, BitVec.ofNat w (cellAtt' ι c j' f) = BitVec.ofNat w (cellAtt ι c j' f)) ∧
      (∀ ι c j' (f : Fin 7), f.1 ≠ 2 → f.1 ≠ 3 → cellAtt' ι c j' f = cellAtt ι c j' f) ∧
      (∀ ι c j' (f : Fin 7), cellAtt ι c j' 0 = 0 → cellAtt' ι c j' f = cellAtt ι c j' f) ∧
      (∀ ι c j' (f : Fin 7), cellAtt ι c j' 0 = 1 → (f.1 = 2 ∨ f.1 = 3) → cellAtt' ι c j' f < 2 ^ w) := by
  refine ⟨fun ι c j' f =>
      if cellAtt ι c j' 0 = 1 ∧ (f.1 = 2 ∨ f.1 = 3) then cellAtt ι c j' f % 2 ^ w else cellAtt ι c j' f,
    ?_, ?_, ?_, ?_⟩
  · intro ι c j' f; dsimp only; split_ifs
    · exact BitVec.eq_of_toNat_eq (by simp)
    · rfl
  · intro ι c j' f h2 h3; simp [h2, h3]
  · intro ι c j' f h0; simp [h0]
  · intro ι c j' f h1 h23; dsimp only; rw [if_pos ⟨h1, h23⟩]; exact Nat.mod_lt _ (Nat.two_pow_pos w)

private lemma sum_sigma_fin_congr {n : ℕ} {W : Fin n → ℕ} {a a' b b' : ℕ}
    {ha : a < n} {ha' : a' < n} {hb : b < W ⟨a, ha⟩} {hb' : b' < W ⟨a', ha'⟩}
    (ea : a = a') (eb : b = b') :
    (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ : Σ k : Fin n, Fin (W k)) = ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := by
  subst ea; subst eb; rfl

private lemma cell_valid_bridge
    {w μ H numEdges u numAuxTypes C B t nO nA nI nT numOuter : ℕ}
    {localDeg : Fin H → ℕ}
    {localPort : ∀ v : Fin H, Fin (localDeg v) → Σ _e : Fin numEdges, Fin u × Bool}
    {auxArity : Fin numAuxTypes → ℕ}
    {outerW : Fin numOuter → ℕ}
    {origs : Fin nO → Fin H × (Fin μ → Bool)}
    {auxs : Fin nA → Fin numAuxTypes}
    {intW : Fin nI → ℕ}
    {att att' : Fin nT → Fin 7 → ℕ}
    {origWire : (q : Fin nO) → Fin (localDeg (origs q).1) →
      (Σ b : Fin nI, Fin (intW b)) ⊕ (Σ b : Fin numOuter, Fin (outerW b))}
    {auxWire : (a : Fin nA) → Fin (auxArity (auxs a)) →
      (Σ b : Fin nI, Fin (intW b)) ⊕ (Σ b : Fin numOuter, Fin (outerW b))}
    (ht1 : 1 ≤ t) (hB_ratio : B / u = 3)
    (h3Ct : 3 * C ^ t < 2 ^ w) (h2MW : 2 * max 1 (C ^ t * B) < 2 ^ w)
    (hOuterW : ∀ b : Fin numOuter, outerW b ≤ C ^ t * B)
    (hAtt'_01456 : ∀ j' (f : Fin 7), f.1 ≠ 2 → f.1 ≠ 3 → att' j' f = att j' f)
    (hAtt'_orig : ∀ j' (f : Fin 7), att j' 0 = 0 → att' j' f = att j' f)
    (hc1 : nO + nA ≤ C ^ t * (B / u))
    (hc2 : nI + nT ≤ C ^ t * (B / u))
    (hc3 : (∑ b : Fin nI, intW b) ≤ C ^ t * B)
    (hc5 : ∀ b : Fin nI, (Finset.univ.filter fun j : Fin nT => att j 5 = 0 ∧ att j 6 = b.1).card ≤ 2)
    (hc6 : ∀ j : Fin nT,
      att j 0 ≤ 1 ∧
      (att j 0 = 0 → att j 1 < nO ∧ att j 2 < numEdges ∧ att j 3 ≤ 1) ∧
      (att j 0 = 1 → att j 1 < nA) ∧
      att j 4 ≤ C * B ∧
      att j 5 ≤ 1 ∧
      (att j 5 = 0 → att j 6 < nI) ∧
      (att j 5 = 1 → att j 6 < numOuter))
    (hc8 : ∀ (q : Fin nO) (p' : Fin (localDeg (origs q).1)) (j : Fin nT),
      att j 0 = 0 → att j 1 = q.1 → att j 2 = (localPort (origs q).1 p').1.1 →
      att j 3 = (if (localPort (origs q).1 p').2.2 then 1 else 0) →
      ∀ (_hlo : att j 4 ≤ (localPort (origs q).1 p').2.1.1),
      (∀ (_h0 : att j 5 = 0) (hlt : att j 6 < nI) (hhi : (localPort (origs q).1 p').2.1.1 < att j 4 + intW ⟨att j 6, hlt⟩),
        origWire q p' = Sum.inl ⟨⟨att j 6, hlt⟩, ⟨(localPort (origs q).1 p').2.1.1 - att j 4, by omega⟩⟩) ∧
      (∀ (_h1 : att j 5 = 1) (hlt : att j 6 < numOuter) (hhi : (localPort (origs q).1 p').2.1.1 < att j 4 + outerW ⟨att j 6, hlt⟩),
        origWire q p' = Sum.inr ⟨⟨att j 6, hlt⟩, ⟨(localPort (origs q).1 p').2.1.1 - att j 4, by omega⟩⟩))
    (hc10 : ∀ (a : Fin nA) (p' : Fin (auxArity (auxs a))) (j : Fin nT),
      att j 0 = 1 → att j 1 = a.1 → ∀ (_hlo : att j 4 ≤ p'.1),
      (∀ (_h0 : att j 5 = 0) (hlt : att j 6 < nI) (hhi : p'.1 < att j 4 + intW ⟨att j 6, hlt⟩),
        auxWire a p' = Sum.inl ⟨⟨att j 6, hlt⟩, ⟨p'.1 - att j 4, by omega⟩⟩) ∧
      (∀ (_h1 : att j 5 = 1) (hlt : att j 6 < numOuter) (hhi : p'.1 < att j 4 + outerW ⟨att j 6, hlt⟩),
        auxWire a p' = Sum.inr ⟨⟨att j 6, hlt⟩, ⟨p'.1 - att j 4, by omega⟩⟩)) :
    nO < 2 ^ w ∧ nA < 2 ^ w ∧ nI < 2 ^ w ∧ nT < 2 ^ w ∧
    (∀ b : Fin nI, intW b ≤ max 1 (C ^ t * B)) ∧
    (∀ b : Fin nI, (Finset.univ.filter fun j : Fin nT => att' j 5 = 0 ∧ att' j 6 = b.1).card ≤ 2) ∧
    (∀ j : Fin nT,
      att' j 0 ≤ 1 ∧
      (att' j 0 = 0 → att' j 1 < nO ∧ att' j 2 < numEdges ∧ att' j 3 ≤ 1) ∧
      (att' j 0 = 1 → att' j 1 < nA) ∧
      att' j 5 ≤ 1 ∧
      (att' j 5 = 0 → att' j 6 < nI) ∧
      (att' j 5 = 1 → att' j 6 < numOuter) ∧
      (att' j 4 + (if h : att' j 5 = 1 ∧ att' j 6 < numOuter then outerW ⟨att' j 6, h.2⟩ else max 1 (C ^ t * B)) < 2 ^ w)) ∧
    (∀ (q : Fin nO) (p' : Fin (localDeg (origs q).1)) (j : Fin nT),
      let info := localPort (origs q).1 p'
      att' j 0 = 0 → att' j 1 = q.1 → att' j 2 = info.1.1 →
      att' j 3 = (if info.2.2 then 1 else 0) → ∀ (_hlo : att' j 4 ≤ info.2.1.1),
      (∀ (_h0 : att' j 5 = 0) (hlt : att' j 6 < nI) (hhi : info.2.1.1 < att' j 4 + intW ⟨att' j 6, hlt⟩),
        origWire q p' = Sum.inl ⟨⟨att' j 6, hlt⟩, ⟨info.2.1.1 - att' j 4, by omega⟩⟩) ∧
      (∀ (_h1 : att' j 5 = 1) (hlt : att' j 6 < numOuter) (hhi : info.2.1.1 < att' j 4 + outerW ⟨att' j 6, hlt⟩),
        origWire q p' = Sum.inr ⟨⟨att' j 6, hlt⟩, ⟨info.2.1.1 - att' j 4, by omega⟩⟩)) ∧
    (∀ (a : Fin nA) (p' : Fin (auxArity (auxs a))) (j : Fin nT),
      att' j 0 = 1 → att' j 1 = a.1 → ∀ (_hlo : att' j 4 ≤ p'.1),
      (∀ (_h0 : att' j 5 = 0) (hlt : att' j 6 < nI) (hhi : p'.1 < att' j 4 + intW ⟨att' j 6, hlt⟩),
        auxWire a p' = Sum.inl ⟨⟨att' j 6, hlt⟩, ⟨p'.1 - att' j 4, by omega⟩⟩) ∧
      (∀ (_h1 : att' j 5 = 1) (hlt : att' j 6 < numOuter) (hhi : p'.1 < att' j 4 + outerW ⟨att' j 6, hlt⟩),
        auxWire a p' = Sum.inr ⟨⟨att' j 6, hlt⟩, ⟨p'.1 - att' j 4, by omega⟩⟩)) := by
  let M_W := max 1 (C ^ t * B)
  rw [hB_ratio] at hc1 hc2
  refine ⟨by omega, by omega, by omega, by omega,
    fun b => le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)) (le_trans hc3 (le_max_right 1 _)),
    fun b => by
      have hb := hc5 b; convert hb using 2
      ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hAtt'_01456 j' 5 (by decide) (by decide), hAtt'_01456 j' 6 (by decide) (by decide)],
    fun j' => by
      have hj' := hc6 j'
      rw [hAtt'_01456 j' 0 (by decide) (by decide), hAtt'_01456 j' 1 (by decide) (by decide),
          hAtt'_01456 j' 4 (by decide) (by decide), hAtt'_01456 j' 5 (by decide) (by decide),
          hAtt'_01456 j' 6 (by decide) (by decide)]
      refine ⟨hj'.1, fun h0 => ?_, hj'.2.2.1, hj'.2.2.2.2.1, hj'.2.2.2.2.2.1, hj'.2.2.2.2.2.2, ?_⟩
      · rw [hAtt'_orig j' 2 h0, hAtt'_orig j' 3 h0]; exact hj'.2.1 h0
      · have hCB : C * B ≤ C ^ t * B := Nat.mul_le_mul_right B (Nat.le_self_pow (by omega : t ≠ 0) C)
        have h4 : att j' 4 ≤ M_W := le_trans hj'.2.2.2.1 (le_trans hCB (le_max_right 1 _))
        have hSec : (if h : att j' 5 = 1 ∧ att j' 6 < numOuter then outerW ⟨att j' 6, h.2⟩ else max 1 (C ^ t * B)) ≤ M_W := by
          split_ifs with h
          · exact le_trans (hOuterW ⟨att j' 6, h.2⟩) (le_max_right 1 _)
          · exact le_refl M_W
        dsimp only [M_W] at h4 hSec; omega,
    fun q p' j' h0 h1 h2 h3 hlo => by
      rw [hAtt'_01456 j' 0 (by decide) (by decide)] at h0
      rw [hAtt'_orig j' 1 h0] at h1; rw [hAtt'_orig j' 2 h0] at h2
      rw [hAtt'_orig j' 3 h0] at h3
      have e4 := hAtt'_orig j' 4 h0; have e5 := hAtt'_orig j' 5 h0; have e6 := hAtt'_orig j' 6 h0
      have hU := hc8 q p' j' h0 h1 h2 h3 (e4 ▸ hlo)
      refine ⟨fun h5 hlt hhi => ?_, fun h5 hlt hhi => ?_⟩
      · rw [hU.1 (e5 ▸ h5) (e6 ▸ hlt)
          (by rw [← e4, show intW ⟨att j' 6, e6 ▸ hlt⟩ = intW ⟨att' j' 6, hlt⟩ from congrArg intW (Fin.ext e6.symm)]; exact hhi)]
        exact congrArg Sum.inl (sum_sigma_fin_congr e6.symm (by rw [e4]))
      · rw [hU.2 (e5 ▸ h5) (e6 ▸ hlt)
          (by rw [← e4, show outerW ⟨att j' 6, e6 ▸ hlt⟩ = outerW ⟨att' j' 6, hlt⟩ from congrArg outerW (Fin.ext e6.symm)]; exact hhi)]
        exact congrArg Sum.inr (sum_sigma_fin_congr e6.symm (by rw [e4])),
    fun a p' j' h0 h1 hlo => by
      rw [hAtt'_01456 j' 0 (by decide) (by decide)] at h0
      rw [hAtt'_01456 j' 1 (by decide) (by decide)] at h1
      have e4 := hAtt'_01456 j' 4 (by decide) (by decide)
      have e5 := hAtt'_01456 j' 5 (by decide) (by decide)
      have e6 := hAtt'_01456 j' 6 (by decide) (by decide)
      have hU := hc10 a p' j' h0 h1 (e4 ▸ hlo)
      refine ⟨fun h5 hlt hhi => ?_, fun h5 hlt hhi => ?_⟩
      · rw [hU.1 (e5 ▸ h5) (e6 ▸ hlt)
          (by rw [← e4, show intW ⟨att j' 6, e6 ▸ hlt⟩ = intW ⟨att' j' 6, hlt⟩ from congrArg intW (Fin.ext e6.symm)]; exact hhi)]
        exact congrArg Sum.inl (sum_sigma_fin_congr e6.symm (by rw [e4]))
      · rw [hU.2 (e5 ▸ h5) (e6 ▸ hlt)
          (by rw [← e4, show outerW ⟨att j' 6, e6 ▸ hlt⟩ = outerW ⟨att' j' 6, hlt⟩ from congrArg outerW (Fin.ext e6.symm)]; exact hhi)]
        exact congrArg Sum.inr (sum_sigma_fin_congr e6.symm (by rw [e4]))⟩

private lemma cell_bounds_bridge
    {w ℓ s_exp μ R H numEdges B u C t numAuxTypes nC nO_bnd X : ℕ}
    (hw : 4 ≤ w) (hH_pos : 1 ≤ H) (ht1 : 1 ≤ t) (hB_ratio : B / u = 3)
    (hX_eq : X = 2 ^ μ * (numEdges * u))
    (hE_lt : numEdges < 2 ^ w) (hNA_lt : numAuxTypes < 2 ^ w)
    (h3Ct : 3 * C ^ t < 2 ^ w) (hCtB_lt : C ^ t * B < 2 ^ w)
    (h2MW : 2 * max 1 (C ^ t * B) < 2 ^ w)
    (hOmax_lt : C ^ (2 * t) * 3 * H * 2 ^ μ < 2 ^ w)
    (hCellCap : 3 * C ^ t * (1 + 2 ^ s_exp) + 3 * C ^ t + 3 * C ^ t + 3 * C ^ t * (C ^ t * B + 1) ≤ ℓ / (10 * w))
    (outerW : Fin nO_bnd → ℕ)
    (cellOfOrig : Fin H → (Fin μ → Bool) → Fin nC)
    (nO nA nI nT : Fin nC → ℕ)
    (origs : (c : Fin nC) → Fin (nO c) → Fin H × (Fin μ → Bool))
    (auxs : (c : Fin nC) → Fin (nA c) → Fin numAuxTypes)
    (intW : (c : Fin nC) → Fin (nI c) → ℕ)
    (att att' : (c : Fin nC) → Fin (nT c) → Fin 7 → ℕ)
    (hAtt'_01456 : ∀ c j' (f : Fin 7), f.1 ≠ 2 → f.1 ≠ 3 → att' c j' f = att c j' f)
    (hAtt'_orig : ∀ c j' (f : Fin 7), att c j' 0 = 0 → att' c j' f = att c j' f)
    (hAtt'_mod : ∀ c j' (f : Fin 7), att c j' 0 = 1 → (f.1 = 2 ∨ f.1 = 3) → att' c j' f < 2 ^ w)
    (hGl_nC : nC ≤ C ^ t * H * 2 ^ μ)
    (hGl_nO : nO_bnd ≤ C ^ (2 * t) * (B / u) * H * 2 ^ μ)
    (hGl_outerW : ∀ b : Fin nO_bnd, outerW b ≤ C ^ t * B)
    (hGl_sumOW : (∑ b : Fin nO_bnd, outerW b) * 2 ^ t ≤ 2 * X)
    (hGl_fan : ∀ b : Fin nO_bnd,
      (Finset.univ.filter fun cj : Σ c : Fin nC, Fin (nT c) => att cj.1 cj.2 5 = 1 ∧ att cj.1 cj.2 6 = b.1).card ≤ 2)
    (hCl_cover : ∀ (v₀ : Fin H) (x₀ : Fin μ → Bool),
      ∃! q : Fin (nO (cellOfOrig v₀ x₀)), origs (cellOfOrig v₀ x₀) q = (v₀, x₀))
    (hCl_uniq : ∀ (c : Fin nC) (q : Fin (nO c)),
      cellOfOrig (origs c q).1 (origs c q).2 = c)
    (hCl_c : ∀ c : Fin nC,
      nO c + nA c ≤ C ^ t * (B / u) ∧
      nI c + nT c ≤ C ^ t * (B / u) ∧
      (∑ b : Fin (nI c), intW c b) ≤ C ^ t * B ∧
      ∀ j' : Fin (nT c),
        att c j' 0 ≤ 1 ∧
        (att c j' 0 = 0 → att c j' 1 < nO c ∧ att c j' 2 < numEdges ∧ att c j' 3 ≤ 1) ∧
        (att c j' 0 = 1 → att c j' 1 < nA c) ∧
        att c j' 4 ≤ C * B ∧
        att c j' 5 ≤ 1 ∧
        (att c j' 5 = 0 → att c j' 6 < nI c) ∧
        (att c j' 5 = 1 → att c j' 6 < nO_bnd)) :
    let S := 2 ^ s_exp
    let C_max := C ^ t * H * 2 ^ μ
    let O_max := C ^ (2 * t) * 3 * H * 2 ^ μ
    let W_max := (2 * (2 ^ μ * (numEdges * u))) / 2 ^ t
    let P_max := H * 2 ^ μ + R + S + 5 * O_max + 2 * (W_max / w)
    let cellPktLen : Fin nC → ℕ := fun c =>
      (∑ q : Fin (nO c), (1 + if (origs c q).1.1 = 0 ∧ bitsToNat (origs c q).2 * S < R then S else 0)) +
      nA c + nI c +
      (∑ j' : Fin (nT c),
        if att' c j' 5 = 0 then 1
        else let b := att' c j' 6
             let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
             (aw + w - 1) / w)
    nC ≤ C_max ∧ nO_bnd ≤ O_max ∧ (∑ b : Fin nO_bnd, outerW b) ≤ W_max ∧
    (∑ c : Fin nC, cellPktLen c) ≤ P_max ∧
    (∑ c : Fin nC, nT c) ≤ P_max + 2 * O_max ∧
    ∀ c : Fin nC,
      cellPktLen c ≤ ℓ / (10 * w) ∧
      (∀ a : Fin (nA c), (auxs c a).1 < 2 ^ w) ∧
      (∀ b : Fin (nI c), intW c b < 2 ^ w) ∧
      (∀ j' : Fin (nT c),
        att' c j' 0 ≤ 1 ∧ att' c j' 5 ≤ 1 ∧
        (att' c j' 5 = 0 → att' c j' 6 < nI c) ∧
        (att' c j' 5 = 1 → att' c j' 6 < nO_bnd) ∧
        (∀ f : Fin 7, att' c j' f < 2 ^ w) ∧
        att' c j' 4 + (if h : att' c j' 5 = 1 ∧ att' c j' 6 < nO_bnd then outerW ⟨att' c j' 6, h.2⟩ else 0) < 2 ^ w) := by
  let S := 2 ^ s_exp
  let C_max := C ^ t * H * 2 ^ μ
  let O_max := C ^ (2 * t) * 3 * H * 2 ^ μ
  let W_max := (2 * (2 ^ μ * (numEdges * u))) / 2 ^ t
  let P_max := H * 2 ^ μ + R + S + 5 * O_max + 2 * (W_max / w)
  let M_W := max 1 (C ^ t * B)
  have hSumOW : (∑ b : Fin nO_bnd, outerW b) ≤ W_max := by
    refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mpr ?_
    rw [← hX_eq]; exact hGl_sumOW
  have hAuxS : (∑ c : Fin nC, nA c) ≤ O_max := by
    calc _ ≤ ∑ _c : Fin nC, 3 * C ^ t := Finset.sum_le_sum fun c _ => by
          have hc := (hCl_c c).1; rw [hB_ratio] at hc; omega
      _ = nC * (3 * C ^ t) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ C_max * (3 * C ^ t) := Nat.mul_le_mul_right _ hGl_nC
      _ = O_max := by dsimp only [C_max, O_max]; rw [show 2 * t = t + t by omega, pow_add]; ring
  have hIntAttS : (∑ c : Fin nC, (nI c + nT c)) ≤ O_max := by
    calc _ ≤ ∑ _c : Fin nC, 3 * C ^ t := Finset.sum_le_sum fun c _ => by
          have hc := (hCl_c c).2.1; rw [hB_ratio] at hc; omega
      _ = nC * (3 * C ^ t) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ C_max * (3 * C ^ t) := Nat.mul_le_mul_right _ hGl_nC
      _ = O_max := by dsimp only [C_max, O_max]; rw [show 2 * t = t + t by omega, pow_add]; ring
  have hNO_le : nO_bnd ≤ O_max := by rw [hB_ratio] at hGl_nO; exact hGl_nO
  have hPktBnds := sum_cellPktLen_le (w := w) (S := S) (R := R)
    (C_max := C_max) (O_max := O_max) (W_max := W_max)
    hH_pos (by omega : 1 ≤ w) (Nat.two_pow_pos s_exp) outerW cellOfOrig nO nA nI nT origs att'
    hGl_nC hNO_le hSumOW
    (fun b => by
      have hb := hGl_fan b; convert hb using 2
      ext cj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hAtt'_01456 cj.1 cj.2 5 (by decide) (by decide), hAtt'_01456 cj.1 cj.2 6 (by decide) (by decide)])
    hCl_cover hCl_uniq hAuxS hIntAttS
    (fun c j' => by
      have hj' := (hCl_c c).2.2.2 j'
      rw [hAtt'_01456 c j' 5 (by decide) (by decide), hAtt'_01456 c j' 6 (by decide) (by decide)]
      exact ⟨hj'.2.2.2.2.1, hj'.2.2.2.2.2.2⟩)
  refine ⟨hGl_nC, hNO_le, hSumOW, hPktBnds.1,
    le_trans hPktBnds.2 (Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ (by decide))), fun c => ?_⟩
  have hc := hCl_c c; rw [hB_ratio] at hc
  have hCellCapC :
      (∑ q : Fin (nO c), (1 + if (origs c q).1.1 = 0 ∧ bitsToNat (origs c q).2 * S < R then S else 0)) +
      nA c + nI c +
      (∑ j' : Fin (nT c),
        if att' c j' 5 = 0 then 1
        else let b := att' c j' 6
             let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
             (aw + w - 1) / w) ≤ ℓ / (10 * w) := by
    have hS1 : (∑ q : Fin (nO c), (1 + if (origs c q).1.1 = 0 ∧ bitsToNat (origs c q).2 * S < R then S else 0)) ≤
        3 * C ^ t * (1 + S) := by
      calc _ ≤ ∑ _q : Fin (nO c), (1 + S) := Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; exact Nat.le_add_right 1 S
        _ = nO c * (1 + S) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 * C ^ t * (1 + S) := Nat.mul_le_mul_right _ (by omega)
    have hS4 : (∑ j' : Fin (nT c),
        if att' c j' 5 = 0 then 1
        else let b := att' c j' 6
             let aw := if hb : b < nO_bnd then outerW ⟨b, hb⟩ else 0
             (aw + w - 1) / w) ≤ 3 * C ^ t * (C ^ t * B + 1) := by
      calc _ ≤ ∑ _j' : Fin (nT c), (C ^ t * B + 1) := by
            refine Finset.sum_le_sum fun j' _ => ?_
            dsimp only
            split_ifs with h0 hb
            · omega
            · have h1 := hGl_outerW ⟨att' c j' 6, hb⟩
              have h2 := div_ceil_le_div_add_one (outerW ⟨att' c j' 6, hb⟩) w (by omega)
              have h3 := Nat.div_le_self (outerW ⟨att' c j' 6, hb⟩) w
              omega
            · have : (0 + w - 1) / w = 0 := Nat.div_eq_of_lt (by omega)
              omega
        _ = nT c * (C ^ t * B + 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 3 * C ^ t * (C ^ t * B + 1) := Nat.mul_le_mul_right _ (by omega)
    dsimp only [S] at hS1 hS4 ⊢; omega
  refine ⟨hCellCapC,
    fun a => lt_of_lt_of_le (auxs c a).2 (le_of_lt hNA_lt),
    fun b => lt_of_le_of_lt (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)) hc.2.2.1) hCtB_lt,
    fun j' => by
      have hj' := hc.2.2.2 j'
      rw [hAtt'_01456 c j' 0 (by decide) (by decide), hAtt'_01456 c j' 4 (by decide) (by decide),
          hAtt'_01456 c j' 5 (by decide) (by decide), hAtt'_01456 c j' 6 (by decide) (by decide)]
      refine ⟨hj'.1, hj'.2.2.2.2.1, hj'.2.2.2.2.2.1, hj'.2.2.2.2.2.2, fun f => ?_, ?_⟩
      · have h2w : 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ w)
        fin_cases f <;> dsimp only
        · rw [hAtt'_01456 c j' _ (by decide) (by decide)]; exact lt_of_le_of_lt hj'.1 (by omega)
        · rw [hAtt'_01456 c j' _ (by decide) (by decide)]
          by_cases h0 : att c j' 0 = 0
          · exact lt_of_lt_of_le (hj'.2.1 h0).1 (by omega)
          · exact lt_of_lt_of_le (hj'.2.2.1 (by omega)) (by omega)
        · by_cases h1 : att c j' 0 = 1
          · exact hAtt'_mod c j' _ h1 (Or.inl rfl)
          · have h0 : att c j' 0 = 0 := by have := hj'.1; omega
            rw [hAtt'_orig c j' _ h0]; exact lt_of_lt_of_le (hj'.2.1 h0).2.1 (le_of_lt hE_lt)
        · by_cases h1 : att c j' 0 = 1
          · exact hAtt'_mod c j' _ h1 (Or.inr rfl)
          · have h0 : att c j' 0 = 0 := by have := hj'.1; omega
            rw [hAtt'_orig c j' _ h0]; exact lt_of_le_of_lt (hj'.2.1 h0).2.2 (by omega)
        · rw [hAtt'_01456 c j' _ (by decide) (by decide)]
          exact lt_of_le_of_lt hj'.2.2.2.1 (lt_of_le_of_lt (Nat.mul_le_mul_right B (Nat.le_self_pow (by omega : t ≠ 0) C)) hCtB_lt)
        · rw [hAtt'_01456 c j' _ (by decide) (by decide)]; exact lt_of_le_of_lt hj'.2.2.2.2.1 (by omega)
        · rw [hAtt'_01456 c j' _ (by decide) (by decide)]
          by_cases h5 : att c j' 5 = 0
          · exact lt_of_lt_of_le (hj'.2.2.2.2.2.1 h5) (by omega)
          · exact lt_of_lt_of_le (hj'.2.2.2.2.2.2 (by omega)) (le_trans hNO_le (le_of_lt hOmax_lt))
      · have hCB : C * B ≤ C ^ t * B := Nat.mul_le_mul_right B (Nat.le_self_pow (by omega : t ≠ 0) C)
        have h4 : att c j' 4 ≤ M_W := le_trans hj'.2.2.2.1 (le_trans hCB (le_max_right 1 _))
        have hSec : (if h : att c j' 5 = 1 ∧ att c j' 6 < nO_bnd then outerW ⟨att c j' 6, h.2⟩ else 0) ≤ M_W := by
          split_ifs with h
          · exact le_trans (hGl_outerW ⟨att c j' 6, h.2⟩) (le_max_right 1 _)
          · exact Nat.zero_le M_W
        omega⟩

private lemma eval_from_list_eq {p : ℕ} {α : Type} (f : List α → ZMod p)
    {L1 L2 : List α} {N : ℕ} {rhs1 rhs2 : ZMod p}
    (hL : L1 = L2) (hLen : L1.length ≤ N) (hU : L2.length ≤ N → f L2 = rhs2) (hR : rhs2 = rhs1) :
    f L1 = rhs1 := by
  rw [hL]; exact (hU (hL ▸ hLen)).trans hR

end SimpleOmega94.SingleClockSpeedup

open SimpleOmega94 in
theorem solution
    (p : ℕ) [Fact (Nat.Prime p)]
    (b_star : ℕ) (hb_star : 2 ≤ b_star)
    (hHalving2 :
      ∀ Δ : ℕ, 1 ≤ Δ →
        ∃ (C C_ram : ℕ) (progH3 : RAMProgram),
          2 ≤ C ∧ 1 ≤ C_ram ∧
          ∀ (mu numPos numEdges : ℕ)
            (src dst : Fin numEdges → Fin numPos)
            (shift : Fin numEdges → (Fin mu → Bool))
            (width : Fin numEdges → ℕ)
            (localDeg : Fin numPos → ℕ)
            (localPort : ∀ v : Fin numPos,
              Fin (localDeg v) → Σ e : Fin numEdges, Fin (width e) × Bool)
            (localPort_valid : ∀ v p',
              let info := localPort v p'
              (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v))
            (B u t ϱ : ℕ),
            let H : ℕ := numPos
            let N_b : ℕ := 2 ^ mu
            let X : ℕ := 2 ^ mu * ∑ e : Fin numEdges, width e
            let r : ℕ := 2 ^ ϱ
            1 ≤ mu →
            (∀ v : Fin H,
              (Finset.univ.filter (fun e => src e = v)).card +
              (Finset.univ.filter (fun e => dst e = v)).card ≤ Δ) →
            1 ≤ X → 1 ≤ u → u ≤ B →
            (∀ e : Fin numEdges, u ∣ width e) →
            (∀ v : Fin H,
              (∑ e ∈ Finset.univ.filter (fun e => src e = v), width e) +
              (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e) ≤ B ∧
              localDeg v ≤
                (∑ e ∈ Finset.univ.filter (fun e => src e = v), width e) +
                (∑ e ∈ Finset.univ.filter (fun e => dst e = v), width e)) →
            1 ≤ t → b_star ^ (C * t) ∣ u →
            1 ≤ ϱ →
            (C : ℝ) ^ t * ((B * H * N_b : ℕ) : ℝ) / (X : ℝ) ≤ (r : ℝ) →
            r ^ (C * t) ≤ N_b →
            ∃ (numAuxTypes : ℕ)
              (auxArity : Fin numAuxTypes → ℕ)
              (auxTable : (a : Fin numAuxTypes) → (Fin (auxArity a) → Bool) → ZMod p),
              numAuxTypes ≤ C * t ∧
              (∀ a, auxArity a ≤ C * B) ∧
              (∀ a, netVol (ZMod p) (auxTable a) ≤ C * B ^ 2) ∧
              ∃ (numIdx : ℕ) (_hIdx : 0 < numIdx)
                (numCells : Fin numIdx → ℕ)
                (numOuterBundles : Fin numIdx → ℕ)
                (outerBundleWidth : (ι : Fin numIdx) → Fin (numOuterBundles ι) → ℕ)
                (cellOfOrig : (ι : Fin numIdx) → Fin H → (Fin mu → Bool) → Fin (numCells ι))
                (cellNumOrigs : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellOrigList : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumOrigs ι c) → Fin H × (Fin mu → Bool))
                (cellNumAux : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellAuxType : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumAux ι c) → Fin numAuxTypes)
                (cellNumIntBundles : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellIntBundleWidth : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumIntBundles ι c) → ℕ)
                (cellNumAtt : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
                (cellAtt : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  Fin (cellNumAtt ι c) → Fin 7 → ℕ)
                (origPortWire : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  (q : Fin (cellNumOrigs ι c)) → Fin (localDeg (cellOrigList ι c q).1) →
                  (Σ b : Fin (cellNumIntBundles ι c), Fin (cellIntBundleWidth ι c b)) ⊕
                  (Σ b : Fin (numOuterBundles ι), Fin (outerBundleWidth ι b)))
                (auxPortWire : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                  (a : Fin (cellNumAux ι c)) → Fin (auxArity (cellAuxType ι c a)) →
                  (Σ b : Fin (cellNumIntBundles ι c), Fin (cellIntBundleWidth ι c b)) ⊕
                  (Σ b : Fin (numOuterBundles ι), Fin (outerBundleWidth ι b))),
                (∀ (table : ∀ v : Fin numPos, (Fin mu → Bool) → (Fin (localDeg v) → Bool) → ZMod p),
                  ({ mu := mu
                     numPos := numPos
                     numEdges := numEdges
                     src := src
                     dst := dst
                     shift := shift
                     width := width
                     localDeg := localDeg
                     localPort := localPort
                     localPort_valid := localPort_valid
                     table := table } : MaskedNet (ZMod p)).value =
                  ∑ ι : Fin numIdx,
                    ∑ ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool,
                      ∏ c : Fin (numCells ι),
                        ∑ intA : (b : Fin (cellNumIntBundles ι c)) →
                            Fin (cellIntBundleWidth ι c b) → Bool,
                          (∏ q : Fin (cellNumOrigs ι c),
                            let vx := cellOrigList ι c q
                            table vx.1 vx.2 fun p' =>
                              match origPortWire ι c q p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off) *
                          (∏ a : Fin (cellNumAux ι c),
                            auxTable (cellAuxType ι c a) fun p' =>
                              match auxPortWire ι c a p' with
                              | Sum.inl ⟨b, off⟩ => intA b off
                              | Sum.inr ⟨b, off⟩ => ζ b off)) ∧
                (∀ ι : Fin numIdx,
                  numCells ι ≤ C ^ t * H * N_b ∧
                  numOuterBundles ι ≤ C ^ (2 * t) * (B / u) * H * N_b ∧
                  (∀ b : Fin (numOuterBundles ι), outerBundleWidth ι b ≤ C ^ t * B) ∧
                  (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) * 2 ^ t ≤ 2 * X ∧
                  (∀ b : Fin (numOuterBundles ι),
                    (Finset.univ.filter fun cj : Σ c : Fin (numCells ι), Fin (cellNumAtt ι c) =>
                      cellAtt ι cj.1 cj.2 5 = 1 ∧ cellAtt ι cj.1 cj.2 6 = b.1).card ≤ 2)) ∧
                (∀ ι : Fin numIdx,
                  (∀ (v₀ : Fin H) (x₀ : Fin mu → Bool),
                    ∃! q : Fin (cellNumOrigs ι (cellOfOrig ι v₀ x₀)),
                      cellOrigList ι (cellOfOrig ι v₀ x₀) q = (v₀, x₀)) ∧
                  (∀ (c : Fin (numCells ι)) (q : Fin (cellNumOrigs ι c)),
                    cellOfOrig ι (cellOrigList ι c q).1 (cellOrigList ι c q).2 = c) ∧
                  (∀ c : Fin (numCells ι),
                    cellNumOrigs ι c + cellNumAux ι c ≤ C ^ t * (B / u) ∧
                    cellNumIntBundles ι c + cellNumAtt ι c ≤ C ^ t * (B / u) ∧
                    (∑ b : Fin (cellNumIntBundles ι c), cellIntBundleWidth ι c b) ≤ C ^ t * B ∧
                    (∑ q : Fin (cellNumOrigs ι c), localDeg (cellOrigList ι c q).1) +
                      (∑ a : Fin (cellNumAux ι c), auxArity (cellAuxType ι c a)) ≤ C ^ t * B ∧
                    (∀ b : Fin (cellNumIntBundles ι c),
                      (Finset.univ.filter fun j : Fin (cellNumAtt ι c) =>
                        cellAtt ι c j 5 = 0 ∧ cellAtt ι c j 6 = b.1).card ≤ 2) ∧
                    (∀ j : Fin (cellNumAtt ι c),
                      cellAtt ι c j 0 ≤ 1 ∧
                      (cellAtt ι c j 0 = 0 →
                        cellAtt ι c j 1 < cellNumOrigs ι c ∧
                        cellAtt ι c j 2 < numEdges ∧
                        cellAtt ι c j 3 ≤ 1) ∧
                      (cellAtt ι c j 0 = 1 →
                        cellAtt ι c j 1 < cellNumAux ι c) ∧
                      cellAtt ι c j 4 ≤ C * B ∧
                      cellAtt ι c j 5 ≤ 1 ∧
                      (cellAtt ι c j 5 = 0 → cellAtt ι c j 6 < cellNumIntBundles ι c) ∧
                      (cellAtt ι c j 5 = 1 → cellAtt ι c j 6 < numOuterBundles ι)) ∧
                    (∀ (q : Fin (cellNumOrigs ι c)) (p' : Fin (localDeg (cellOrigList ι c q).1)),
                      let info := localPort (cellOrigList ι c q).1 p'
                      ∃ j : Fin (cellNumAtt ι c),
                        cellAtt ι c j 0 = 0 ∧
                        cellAtt ι c j 1 = q.1 ∧
                        cellAtt ι c j 2 = info.1.1 ∧
                        cellAtt ι c j 3 = (if info.2.2 then 1 else 0) ∧
                        cellAtt ι c j 4 ≤ info.2.1.1 ∧
                        match origPortWire ι c q p' with
                        | Sum.inl ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 0 ∧ cellAtt ι c j 6 = b.1 ∧
                            info.2.1.1 = cellAtt ι c j 4 + off.1
                        | Sum.inr ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 1 ∧ cellAtt ι c j 6 = b.1 ∧
                            info.2.1.1 = cellAtt ι c j 4 + off.1) ∧
                    (∀ (q : Fin (cellNumOrigs ι c)) (p' : Fin (localDeg (cellOrigList ι c q).1))
                       (j : Fin (cellNumAtt ι c)),
                      let info := localPort (cellOrigList ι c q).1 p'
                      cellAtt ι c j 0 = 0 →
                      cellAtt ι c j 1 = q.1 →
                      cellAtt ι c j 2 = info.1.1 →
                      cellAtt ι c j 3 = (if info.2.2 then 1 else 0) →
                      ∀ (hlo : cellAtt ι c j 4 ≤ info.2.1.1),
                      (∀ (_h0 : cellAtt ι c j 5 = 0)
                         (hlt : cellAtt ι c j 6 < cellNumIntBundles ι c)
                         (hhi : info.2.1.1 < cellAtt ι c j 4 +
                           cellIntBundleWidth ι c ⟨cellAtt ι c j 6, hlt⟩),
                        origPortWire ι c q p' =
                          Sum.inl ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨info.2.1.1 - cellAtt ι c j 4, by omega⟩⟩) ∧
                      (∀ (_h1 : cellAtt ι c j 5 = 1)
                         (hlt : cellAtt ι c j 6 < numOuterBundles ι)
                         (hhi : info.2.1.1 < cellAtt ι c j 4 +
                           outerBundleWidth ι ⟨cellAtt ι c j 6, hlt⟩),
                        origPortWire ι c q p' =
                          Sum.inr ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨info.2.1.1 - cellAtt ι c j 4, by omega⟩⟩)) ∧
                    (∀ (a : Fin (cellNumAux ι c)) (p' : Fin (auxArity (cellAuxType ι c a))),
                      ∃ j : Fin (cellNumAtt ι c),
                        cellAtt ι c j 0 = 1 ∧
                        cellAtt ι c j 1 = a.1 ∧
                        cellAtt ι c j 4 ≤ p'.1 ∧
                        match auxPortWire ι c a p' with
                        | Sum.inl ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 0 ∧ cellAtt ι c j 6 = b.1 ∧
                            p'.1 = cellAtt ι c j 4 + off.1
                        | Sum.inr ⟨b, off⟩ =>
                            cellAtt ι c j 5 = 1 ∧ cellAtt ι c j 6 = b.1 ∧
                            p'.1 = cellAtt ι c j 4 + off.1) ∧
                    (∀ (a : Fin (cellNumAux ι c)) (p' : Fin (auxArity (cellAuxType ι c a)))
                       (j : Fin (cellNumAtt ι c)),
                      cellAtt ι c j 0 = 1 →
                      cellAtt ι c j 1 = a.1 →
                      ∀ (hlo : cellAtt ι c j 4 ≤ p'.1),
                      (∀ (_h0 : cellAtt ι c j 5 = 0)
                         (hlt : cellAtt ι c j 6 < cellNumIntBundles ι c)
                         (hhi : p'.1 < cellAtt ι c j 4 +
                           cellIntBundleWidth ι c ⟨cellAtt ι c j 6, hlt⟩),
                        auxPortWire ι c a p' =
                          Sum.inl ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨p'.1 - cellAtt ι c j 4, by omega⟩⟩) ∧
                      (∀ (_h1 : cellAtt ι c j 5 = 1)
                         (hlt : cellAtt ι c j 6 < numOuterBundles ι)
                         (hhi : p'.1 < cellAtt ι c j 4 +
                           outerBundleWidth ι ⟨cellAtt ι c j 6, hlt⟩),
                        auxPortWire ι c a p' =
                          Sum.inr ⟨⟨cellAtt ι c j 6, hlt⟩,
                            ⟨p'.1 - cellAtt ι c j 4, by omega⟩⟩)))) ∧
                (let T_H3 : ℕ :=
                   C_ram * C ^ t * r ^ 2 * (B / u) * H * N_b *
                     (Nat.log 2 (H * N_b * B + 2) + 1) ^ C_ram
                 let memBound : ℕ := T_H3 + 7 + 4 * numEdges + 16
                 ∀ (w : ℕ) (D_in : ℕ → BitVec w),
                   16 * (T_H3 + 7 + 4 * numEdges + B + 1) < 2 ^ w →
                   D_in 0 = BitVec.ofNat w mu →
                   D_in 1 = BitVec.ofNat w H →
                   D_in 2 = BitVec.ofNat w numEdges →
                   D_in 3 = BitVec.ofNat w B →
                   D_in 4 = BitVec.ofNat w u →
                   D_in 5 = BitVec.ofNat w t →
                   D_in 6 = BitVec.ofNat w ϱ →
                   (∀ e : Fin numEdges,
                     D_in (7 + 4 * e.1 + 0) = BitVec.ofNat w (src e).1 ∧
                     D_in (7 + 4 * e.1 + 1) = BitVec.ofNat w (dst e).1 ∧
                     D_in (7 + 4 * e.1 + 2) = BitVec.ofNat w (bitsToNat (shift e)) ∧
                     D_in (7 + 4 * e.1 + 3) = BitVec.ofNat w (width e)) →
                   (∀ coins : Fin T_H3 → Bool,
                     (ramRun progH3 D_in T_H3 coins).1.halted = true ∧
                     ∀ a : ℕ, memBound ≤ a →
                       (ramRun progH3 D_in T_H3 coins).1.mem a = D_in a) ∧
                   ∃ eAcc :
                     { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true } ≃
                       Fin numIdx,
                     ∀ (acc : { coins : Fin T_H3 → Bool //
                         ramAccepts progH3 T_H3 D_in coins = true }),
                       let ι := eAcc acc
                       let mem := (ramRun progH3 D_in T_H3 acc.1).1.mem
                       let outPtr := (mem 0).toNat
                       outPtr + 6 ≤ memBound ∧
                       mem (outPtr + 0) = BitVec.ofNat w (numCells ι) ∧
                       mem (outPtr + 1) = BitVec.ofNat w (numOuterBundles ι) ∧
                       mem (outPtr + 2) = BitVec.ofNat w
                         (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) ∧
                       (let cellOfOrigPtr := (mem (outPtr + 3)).toNat
                        cellOfOrigPtr + H * N_b ≤ memBound ∧
                        ∀ (v : Fin H) (x : Fin mu → Bool),
                          mem (cellOfOrigPtr + v.1 * N_b + bitsToNat x) =
                            BitVec.ofNat w (cellOfOrig ι v x).1) ∧
                       (let outerWPtr := (mem (outPtr + 4)).toNat
                        outerWPtr + numOuterBundles ι ≤ memBound ∧
                        ∀ b : Fin (numOuterBundles ι),
                          mem (outerWPtr + b.1) = BitVec.ofNat w (outerBundleWidth ι b)) ∧
                       (let cellRecPtr := (mem (outPtr + 5)).toNat
                        cellRecPtr + numCells ι ≤ memBound ∧
                        ∀ c : Fin (numCells ι),
                          let cp := (mem (cellRecPtr + c.1)).toNat
                          let nO := cellNumOrigs ι c
                          let nA := cellNumAux ι c
                          let nI := cellNumIntBundles ι c
                          let nT := cellNumAtt ι c
                          cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ memBound ∧
                          mem (cp + 0) = BitVec.ofNat w nO ∧
                          mem (cp + 1) = BitVec.ofNat w nA ∧
                          mem (cp + 2) = BitVec.ofNat w nI ∧
                          mem (cp + 3) = BitVec.ofNat w nT ∧
                          (∀ q : Fin nO,
                            mem (cp + 4 + 2 * q.1) =
                              BitVec.ofNat w (cellOrigList ι c q).1.1 ∧
                            mem (cp + 4 + 2 * q.1 + 1) =
                              BitVec.ofNat w (bitsToNat (cellOrigList ι c q).2)) ∧
                          (∀ a : Fin nA,
                            mem (cp + 4 + 2 * nO + a.1) =
                              BitVec.ofNat w (cellAuxType ι c a).1) ∧
                          (∀ b : Fin nI,
                            mem (cp + 4 + 2 * nO + nA + b.1) =
                              BitVec.ofNat w (cellIntBundleWidth ι c b)) ∧
                          (∀ (j : Fin nT) (f : Fin 7),
                            mem (cp + 4 + 2 * nO + nA + nI + 7 * j.1 + f.1) =
                              BitVec.ofNat w (cellAtt ι c j f)))))
    (hCompress : ∀ (A : ℕ) (ξ ε : ℝ), 1 ≤ A → 0 < ξ → ξ < 1 → 0 < ε → ε < 1 →
      ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧
        ∀ (ℓ : ℕ), ℓ₀ ≤ ℓ →
          ∀ (U : (Fin ℓ → Bool) → ZMod p),
            netVol (ZMod p) U ≤ ℓ ^ A →
            ∃ j : ℕ, 1 ≤ j ∧ (j : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ ξ) ∧
              (netVol (ZMod p) (tensorPowFun j U) : ℝ) ≤ (j : ℝ) * (ℓ : ℝ) ^ (1 + ε)) :
    False := by
  -- 1. Instantiate fixed upstream programs and universal constants
  obtain ⟨C, C_ram, progH3, hC2, hCram1, hH2⟩ := hHalving2 3 (by decide)
  obtain ⟨C_sim, hCsim1, hSimAll⟩ := SimpleOmega94.speedup_ram
  obtain ⟨Sim, diagProg, hDiag, hSim⟩ := hSimAll progH3
  obtain ⟨C_bkt, hCbkt1, hBkt⟩ := SimpleOmega94.speedup_bucketing
  obtain ⟨C_ce, hCce1, hCE⟩ := SimpleOmega94.speedup_cell_eval
  have hP2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  -- 2. Instantiate compression threshold at fixed `(A = 5, ξ = 1/K_ξ, ε = 1/(4*K_t))`
  let L_cb : ℕ := Nat.clog 2 (max C b_star + 2)
  have hLcb2 : 2 ≤ L_cb :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using (show 2 < max C b_star + 2 by omega))
  let K_t : ℕ := 200 * C * L_cb
  have hKt_ge : 800 ≤ K_t := by
    calc 800 = 200 * 2 * 2 := rfl
      _ ≤ 200 * C * L_cb := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hC2) hLcb2
  let K_ξ : ℕ := 200 * K_t * (C_ram + 10)
  have hKξ_ge : 1600000 ≤ K_ξ := by
    calc 1600000 = 200 * 800 * 10 := rfl
      _ ≤ 200 * K_t * (C_ram + 10) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hKt_ge) (by omega)
  let ξ : ℝ := 1 / (K_ξ : ℝ)
  let ε : ℝ := 1 / ((4 * K_t : ℕ) : ℝ)
  have hξ_pos : (0 : ℝ) < ξ := by dsimp only [ξ]; positivity
  have hξ_lt : ξ < 1 := by dsimp only [ξ]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < K_ξ by omega)
  have hε_pos : (0 : ℝ) < ε := by dsimp only [ε]; positivity
  have hε_lt : ε < 1 := by dsimp only [ε]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < 4 * K_t by omega)
  obtain ⟨ℓ₀, _hℓ₀1, hComp⟩ := hCompress 5 ξ ε (by decide) hξ_pos hξ_lt hε_pos hε_lt
  -- 3. Choose all power-of-2 parameters via `choose_speed_params`
  obtain ⟨P, hS⟩ :=
    SingleClockSpeedup.choose_speed_params p b_star C C_ram diagProg.length C_sim C_bkt C_ce ℓ₀
      hP2 hb_star hC2 hCram1 hCsim1 hCbkt1 hCce1
  have hKt_eq' : P.K_t = K_t := by rw [hS.hKt_eq, hS.hLcb_eq]
  have hKξ_eq' : P.K_ξ = K_ξ := by rw [hS.hKξ_eq, hKt_eq']
  let ν_bkt : ℕ := Nat.clog 2 (P.R + 2 * P.T + 1)
  let μ_bkt : ℕ := ν_bkt - P.s_exp
  have hν_eq : ν_bkt = P.ν := hS.hν_def.symm
  have hμ_eq : μ_bkt = P.μ := by dsimp only [μ_bkt]; rw [hν_eq, ← hS.hμ_def]
  have hNb_eq : 2 ^ μ_bkt = P.N_b := by rw [hμ_eq, ← hS.hNb_def]
  -- 4. Bucket `diagProg`'s trace network via `speedup_bucketing`
  obtain ⟨H, numEdges, u, hH_pos, src, dst, shift, localDeg, localPort, localPort_valid, tableOf,
      _hH_le, hH_le_E, hE_le, hu1, hu_dvd, hu_le, hDeg3, hLD_le, hLP_inj, hBktVal,
      ⟨numPos0, nV_r, nE_r, deg_r, wire_r, hdeg_r, hint_r, hext_r, posOf, rowOf,
       g_tab, in1, in2, hin1, hin2, gateFn, tabOut,
       _hNumPos0_le, hnVr_le, hnEr_le, hgtab_le, hRootEval⟩,
      hNonRoot⟩ :=
    hBkt p P.w diagProg P.T P.R P.s_exp P.u_unit
      (by have := hS.hw_def; omega) (by have := hS.hT6; omega) (by rw [hS.hR_def]; exact Nat.two_pow_pos _)
      hS.hRw (by rw [← hS.hν_def]; exact hS.hsν)
      (by rw [hS.huunit_def]; exact Nat.pow_pos (by omega))
  -- 5. Apply `hHalving2` to the table-independent degree-≤3 bucketed host graph
  let B : ℕ := 3 * u
  let X : ℕ := 2 ^ μ_bkt * ∑ _e : Fin numEdges, u
  have hX_eq : X = P.N_b * (numEdges * u) := by
    dsimp only [X]; rw [hNb_eq]; simp [Finset.sum_const, smul_eq_mul]
  have ht1 : 1 ≤ P.t := hS.ht1
  have hX1 : 1 ≤ X := by
    rw [hX_eq, hS.hNb_def]; exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by omega) hu1)
  have hB_ratio : B / u = 3 := by dsimp only [B]; rw [mul_comm, Nat.mul_div_right 3 (by omega)]
  have hRat_r : (C : ℝ) ^ P.t * ((B * H * 2 ^ μ_bkt : ℕ) : ℝ) / (X : ℝ) ≤ ((2 ^ P.ϱ : ℕ) : ℝ) := by
    rw [hNb_eq, ← hS.hr_def]
    have hXposR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hBHN_le : B * H * P.N_b ≤ 3 * X := by
      rw [hX_eq]; dsimp only [B]
      have := Nat.mul_le_mul_right P.N_b (Nat.mul_le_mul_left (3 * u) hH_le_E); linarith
    have h3Ct_le : 3 * C ^ P.t ≤ P.r := by
      rw [hS.hr_def, hS.hϱ_def]
      exact le_trans (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    rw [div_le_iff₀ hXposR]
    have hNat : C ^ P.t * (B * H * P.N_b) ≤ P.r * X := by
      calc _ ≤ C ^ P.t * (3 * X) := Nat.mul_le_mul_left _ hBHN_le
        _ = (3 * C ^ P.t) * X := by ring
        _ ≤ P.r * X := Nat.mul_le_mul_right X h3Ct_le
    exact_mod_cast hNat
  obtain ⟨numAuxTypes, auxArity, auxTable, hNumAux_le, hAuxArity_le, hAuxVol_le,
      numIdx, hIdxPos, numCells, numOuterBundles, outerBundleWidth, cellOfOrig,
      cellNumOrigs, cellOrigList, cellNumAux, cellAuxType, cellNumIntBundles,
      cellIntBundleWidth, cellNumAtt, cellAtt, origPortWire, auxPortWire,
      hH2Val, hH2Global, hH2Cell, hH3Spec⟩ :=
    hH2 μ_bkt H numEdges src dst shift (fun _ => u) localDeg localPort localPort_valid
      B u P.t P.ϱ (by rw [hμ_eq]; have := hS.hμ_ge_2q; have := Nat.two_pow_pos P.q; omega) hDeg3 hX1 hu1
      (by dsimp only [B]; omega) (fun _ => dvd_refl u)
      (fun v => ⟨by
          have h1 : (∑ _e ∈ Finset.univ.filter (fun e => src e = v), u) +
              (∑ _e ∈ Finset.univ.filter (fun e => dst e = v), u) =
              ((Finset.univ.filter (fun e => src e = v)).card +
               (Finset.univ.filter (fun e => dst e = v)).card) * u := by
            simp [Finset.sum_const, smul_eq_mul, add_mul]
          rw [h1]; exact Nat.mul_le_mul_right u (hDeg3 v),
        SingleClockSpeedup.localDeg_le_sum_width src dst localDeg localPort localPort_valid hLP_inj v⟩)
      ht1 (by rw [← hS.huunit_def]; exact hu_dvd)
      (by rw [hS.hϱ_def]; omega)
      hRat_r
      (by rw [hNb_eq, ← hS.hr_def]; exact hS.hrCt_le_Nb)
  -- 6. Obtain all pre-compression & master bounds via `speed_u_vol_bounds` and `speed_master_bounds`
  have hPre := SingleClockSpeedup.speed_u_vol_bounds
    (u := u) (nV_r := nV_r) (nE_r := nE_r) (g_tab := g_tab)
    hP2 hS hH_le_E
    (by simpa only [← hS.hν_def, ← hS.hμ_def] using hE_le)
    (by simpa only [← hS.hS_def, ← hS.hν_def] using hu_le)
    (by simpa only [← hS.hS_def, ← hS.hν_def] using hnVr_le)
    (by simpa only [← hS.hS_def, ← hS.hν_def] using hnEr_le)
    (by simpa only [← hS.hν_def] using hgtab_le)
    hNumAux_le
  have hM := SingleClockSpeedup.speed_master_bounds hC2 hCram1 hCsim1 hu1 hS hPre
  -- 7. Build chunk evaluator `U` via `speedup_cell_eval` and compress via `hCompress`
  let nonRootNet : ∀ (v : Fin H), v.1 ≠ 0 → TensorNet (ZMod p) (localDeg v) :=
    fun v hv => Classical.choose (hNonRoot v hv)
  have hNonRootSpec : ∀ v hv,
      (nonRootNet v hv).isTrivalent ∧ (nonRootNet v hv).numVerts ≤ 2 * u ∧
      (nonRootNet v hv).numIntEdges = 0 ∧
      ∀ (D : ℕ → BitVec P.w) (x_hi : Fin μ_bkt → Bool),
        (nonRootNet v hv).eval = tableOf D v x_hi := by
    intro v hv
    have hs := Classical.choose_spec (hNonRoot v hv)
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2⟩
  let auxNet : ∀ a : Fin numAuxTypes, TensorNet (ZMod p) (auxArity a) :=
    fun a => Classical.choose (SingleClockSpeedup.netVol_witness (auxTable a) (hAuxVol_le a))
  have hAuxNetSpec : ∀ a : Fin numAuxTypes,
      (auxNet a).isTrivalent ∧ (auxNet a).eval = auxTable a ∧
      (auxNet a).numVerts ≤ C * B ^ 2 ∧ (auxNet a).numIntEdges ≤ C * B ^ 2 ∧
      auxArity a ≤ C * B := fun a =>
    let hs := Classical.choose_spec (SingleClockSpeedup.netVol_witness (auxTable a) (hAuxVol_le a))
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hAuxArity_le a⟩
  let M_W : ℕ := max 1 (C ^ P.t * B)
  obtain ⟨U, hUVol, hU0, hUEval⟩ :=
    hCE p P.w P.ℓ P.s_exp ν_bkt P.R (by have := hS.hw_def; omega)
      hS.h10w_le_ℓ (by rw [hν_eq]; exact hS.hsν) (by rw [hS.hR_def]; exact Nat.two_pow_pos _)
      hS.hRw (by rw [hν_eq]; have := hS.hw_def; omega)
      (lt_of_le_of_lt (by rw [hS.hsexp_def]; exact Nat.pow_le_pow_right (by decide) (by omega)) hS.h2m_lt_2w)
      H numEdges u hH_pos localDeg localPort tableOf hLD_le hLP_inj
      hPre.hH_lt hPre.hE_lt hPre.hu_lt
      numPos0 nV_r nE_r deg_r wire_r hdeg_r hint_r hext_r posOf rowOf
      g_tab in1 in2 hin1 hin2 gateFn tabOut hRootEval
      nonRootNet hNonRootSpec
      numAuxTypes (C * B ^ 2) (C * B ^ 2) (C * B) M_W auxArity auxTable auxNet
      hPre.hNA_lt hPre.hCB_lt (le_max_left 1 _) hPre.hMW_lt hAuxNetSpec
  have hUVol_le : netVol (ZMod p) U ≤ P.ℓ ^ 5 := le_trans hUVol (by rw [← hS.hS_def]; exact hPre.hVol_ok)
  obtain ⟨j, hj1, hj_leR, hVolPowR⟩ := hComp P.ℓ hS.hℓ_ge_ℓ₀ U hUVol_le
  have hj_le : j ≤ 2 ^ (2 ^ P.q) := by
    have hℓξ : (P.ℓ : ℝ) ^ ξ = ((2 ^ P.q : ℕ) : ℝ) := by
      rw [hS.hℓ_def, hS.hm_def, hKξ_eq']
      exact SingleClockSpeedup.rpow_two_pow_div P.q K_ξ (by omega)
    rw [hℓξ] at hj_leR
    exact SingleClockSpeedup.nat_le_of_cast_le_rpow_two hj_leR
  have hVolPow_le : netVol (ZMod p) (tensorPowFun j U) ≤ j * (P.ℓ * 2 ^ (P.t / 4)) := by
    have hℓε : (P.ℓ : ℝ) ^ (1 + ε) = ((2 ^ (P.m + P.t / 4) : ℕ) : ℝ) := by
      have h1 := SingleClockSpeedup.rpow_two_pow_one_add_div (P.q * (50 * (C_ram + 10))) (4 * K_t) (by omega)
      have h4Kt_m : P.q * (50 * (C_ram + 10)) * (4 * K_t) = P.m := by rw [← hKt_eq', ← hS.h4Kt_div_m]
      rw [h4Kt_m, hS.ht4_eq] at h1
      rw [hS.hℓ_def]; exact h1
    rw [hℓε] at hVolPowR
    have hNat := SingleClockSpeedup.nat_le_of_cast_le_mul hVolPowR
    simpa [hS.hℓ_def, pow_add] using hNat
  obtain ⟨ℬ, hℬTri, hℬEval, hℬV_le, hℬE_le, _⟩ :=
    SingleClockSpeedup.netVol_witness (tensorPowFun j U) hVolPow_le
  obtain ⟨hRD_le_R, hj_lt_w, hMemSpace, hTSim_ok⟩ :=
    SingleClockSpeedup.speed_post_bounds hC2 hCsim1 hS hPre hM hj1 hj_le hℬV_le hℬE_le
  -- 8. Sanitize `cellAtt` fields 2, 3 when `att 0 = 1` (opaque free var avoids `isDefEq` unfolding!)
  obtain ⟨cellAtt', hAtt'_bv, hAtt'_01456, hAtt'_orig, hAtt'_mod⟩ :=
    SingleClockSpeedup.sanitize_att_exists (w := P.w) cellAtt
  -- 9. Invoke `speedup_ram` Part (2)
  let T_H3 : ℕ := C_ram * C ^ P.t * (2 ^ P.ϱ) ^ 2 * (B / u) * H * 2 ^ μ_bkt * (Nat.log 2 (H * 2 ^ μ_bkt * B + 2) + 1) ^ C_ram
  have hTH3_eq : T_H3 = C_ram * C ^ P.t * P.r ^ 2 * ((3 * u) / u) * H * P.N_b *
      (Nat.log 2 (H * P.N_b * (3 * u) + 2) + 1) ^ C_ram := by
    dsimp only [T_H3, B]; rw [← hS.hr_def, hNb_eq]
  let C_max : ℕ := C ^ P.t * H * 2 ^ μ_bkt
  let O_max : ℕ := C ^ (2 * P.t) * 3 * H * 2 ^ μ_bkt
  let W_max : ℕ := (2 * (2 ^ μ_bkt * (numEdges * u))) / 2 ^ P.t
  let P_max : ℕ := H * 2 ^ μ_bkt + P.R + 2 ^ P.s_exp + 5 * O_max + 2 * (W_max / P.w)
  have hSpace_eq :
      2 * (T_H3 + 7 + 4 * numEdges + 16 + (20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts) + 32 +
        2 * O_max + W_max + j * P.ℓ + ℬ.numIntEdges + C_max + 1) < 2 ^ P.w := by
    dsimp only [C_max, O_max, W_max]; rw [hTH3_eq, hNb_eq]; exact hMemSpace
  have hTime_eq :
      C_sim * (T_H3 + (20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts) + C_max + O_max + W_max + P_max * P.w +
        (P_max / (j * (P.ℓ / (10 * P.w))) + 1) * (j * P.ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1) +
        P.w + p + 1) ≤ P.T - 6 := by
    dsimp only [C_max, O_max, W_max, P_max]; rw [hTH3_eq, hNb_eq, ← hS.hS_def]; exact hTSim_ok
  let cellVal : (ℕ → BitVec P.w) → (ι : Fin numIdx) → Fin (numCells ι) →
      ((b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool) → ZMod p :=
    fun D ι c ζ =>
      ∑ intA : (b : Fin (cellNumIntBundles ι c)) → Fin (cellIntBundleWidth ι c b) → Bool,
        (∏ q : Fin (cellNumOrigs ι c),
          let vx := cellOrigList ι c q
          tableOf D vx.1 vx.2 fun p' =>
            match origPortWire ι c q p' with
            | Sum.inl ⟨b, off⟩ => intA b off
            | Sum.inr ⟨b, off⟩ => ζ b off) *
        (∏ a : Fin (cellNumAux ι c),
          auxTable (cellAuxType ι c a) fun p' =>
            match auxPortWire ι c a p' with
            | Sum.inl ⟨b, off⟩ => intA b off
            | Sum.inr ⟨b, off⟩ => ζ b off)
  have hH3Adapted : ∀ (D_in : ℕ → BitVec P.w),
      D_in 0 = BitVec.ofNat P.w μ_bkt → D_in 1 = BitVec.ofNat P.w H →
      D_in 2 = BitVec.ofNat P.w numEdges → D_in 3 = BitVec.ofNat P.w B →
      D_in 4 = BitVec.ofNat P.w u → D_in 5 = BitVec.ofNat P.w P.t → D_in 6 = BitVec.ofNat P.w P.ϱ →
      (∀ e : Fin numEdges,
        D_in (7 + 4 * e.1 + 0) = BitVec.ofNat P.w (src e).1 ∧
        D_in (7 + 4 * e.1 + 1) = BitVec.ofNat P.w (dst e).1 ∧
        D_in (7 + 4 * e.1 + 2) = BitVec.ofNat P.w (bitsToNat (shift e)) ∧
        D_in (7 + 4 * e.1 + 3) = BitVec.ofNat P.w u) →
      (∀ coins : Fin T_H3 → Bool,
        (ramRun progH3 D_in T_H3 coins).1.halted = true ∧
        ∀ a : ℕ, T_H3 + 7 + 4 * numEdges + 16 ≤ a → (ramRun progH3 D_in T_H3 coins).1.mem a = D_in a) ∧
      ∃ eAcc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true } ≃ Fin numIdx,
        ∀ (acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true }),
          let ι := eAcc acc
          let mem := (ramRun progH3 D_in T_H3 acc.1).1.mem
          let outPtr := (mem 0).toNat
          outPtr + 6 ≤ T_H3 + 7 + 4 * numEdges + 16 ∧
          mem (outPtr + 0) = BitVec.ofNat P.w (numCells ι) ∧
          mem (outPtr + 1) = BitVec.ofNat P.w (numOuterBundles ι) ∧
          mem (outPtr + 2) = BitVec.ofNat P.w (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) ∧
          (let cellOfOrigPtr := (mem (outPtr + 3)).toNat
           cellOfOrigPtr + H * 2 ^ μ_bkt ≤ T_H3 + 7 + 4 * numEdges + 16 ∧
           ∀ (v : Fin H) (x : Fin μ_bkt → Bool),
             mem (cellOfOrigPtr + v.1 * 2 ^ μ_bkt + bitsToNat x) =
               BitVec.ofNat P.w (cellOfOrig ι v x).1) ∧
          (let outerWPtr := (mem (outPtr + 4)).toNat
           outerWPtr + numOuterBundles ι ≤ T_H3 + 7 + 4 * numEdges + 16 ∧
           ∀ b : Fin (numOuterBundles ι),
             mem (outerWPtr + b.1) = BitVec.ofNat P.w (outerBundleWidth ι b)) ∧
          (let cellRecPtr := (mem (outPtr + 5)).toNat
           cellRecPtr + numCells ι ≤ T_H3 + 7 + 4 * numEdges + 16 ∧
           ∀ c : Fin (numCells ι),
             let cp := (mem (cellRecPtr + c.1)).toNat
             let nO := cellNumOrigs ι c
             let nA := cellNumAux ι c
             let nI := cellNumIntBundles ι c
             let nT := cellNumAtt ι c
             cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ T_H3 + 7 + 4 * numEdges + 16 ∧
             mem (cp + 0) = BitVec.ofNat P.w nO ∧ mem (cp + 1) = BitVec.ofNat P.w nA ∧
             mem (cp + 2) = BitVec.ofNat P.w nI ∧ mem (cp + 3) = BitVec.ofNat P.w nT ∧
             (∀ q : Fin nO,
               mem (cp + 4 + 2 * q.1) = BitVec.ofNat P.w (cellOrigList ι c q).1.1 ∧
               mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat P.w (bitsToNat (cellOrigList ι c q).2)) ∧
             (∀ a : Fin nA, mem (cp + 4 + 2 * nO + a.1) = BitVec.ofNat P.w (cellAuxType ι c a).1) ∧
             (∀ b : Fin nI, mem (cp + 4 + 2 * nO + nA + b.1) = BitVec.ofNat P.w (cellIntBundleWidth ι c b)) ∧
             (∀ (j' : Fin nT) (f : Fin 7),
               mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + f.1) = BitVec.ofNat P.w (cellAtt' ι c j' f))) := by
    intro D_in h0 h1 h2 h3 h4 h5 h6 hE
    obtain ⟨hHalt, eAcc, hAcc⟩ := hH3Spec P.w D_in
      (by change 16 * (T_H3 + 7 + 4 * numEdges + 3 * u + 1) < 2 ^ P.w; rw [hTH3_eq]; exact hM.hH3Word)
      h0 h1 h2 h3 h4 h5 h6 hE
    refine ⟨hHalt, eAcc, fun acc => ?_⟩
    have hA := hAcc acc
    refine ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, fun c => ?_⟩
    have hC := hA.2.2.2.2.2.2.2 c
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
      hC.2.2.2.2.2.2.2.1, fun j' f => by rw [hAtt'_bv]; exact hC.2.2.2.2.2.2.2.2 j' f⟩
  obtain ⟨D, hDZero, _hSimHalt, hSimAcc⟩ :=
    hSim p P.w P.ℓ P.s_exp ν_bkt P.R T_H3 (by have := hS.hw_def; omega)
      hS.h10w_le_ℓ (by rw [hν_eq]; exact hS.hsν) (by rw [hS.hR_def]; exact Nat.two_pow_pos _)
      hS.hRw (by rw [hν_eq]; have := hS.hw_def; omega) hS.h2p_lt_w (by rw [hTH3_eq]; exact hM.hTH3_pos hH_pos)
      H numEdges B u P.t P.ϱ src dst shift (fun _ => u)
      numIdx hIdxPos numCells numOuterBundles outerBundleWidth
      cellOfOrig cellNumOrigs cellOrigList
      cellNumAux (fun ι c a => (cellAuxType ι c a).1)
      cellNumIntBundles cellIntBundleWidth cellNumAtt cellAtt'
      hH3Adapted cellVal U j hj1 ℬ C_max O_max W_max P_max (P.T - 6) hU0
      (fun D' ι ζ start len hlen hLenLe => by
        have hGl := hH2Global ι
        have hCl := hH2Cell ι
        let idx : Fin len → Fin (numCells ι) := fun r => ⟨start + r.1, by omega⟩
        have hUApp := hUEval D' (numOuterBundles ι) (outerBundleWidth ι) ζ len
          (fun r => start + r.1)
          (fun r => cellNumOrigs ι (idx r))
          (fun r => cellNumAux ι (idx r))
          (fun r => cellNumIntBundles ι (idx r))
          (fun r => cellNumAtt ι (idx r))
          (fun r => cellOrigList ι (idx r))
          (fun r => cellAuxType ι (idx r))
          (fun r => cellIntBundleWidth ι (idx r))
          (fun r => cellAtt' ι (idx r))
          (fun r => origPortWire ι (idx r))
          (fun r => auxPortWire ι (idx r))
          (fun r1 r2 hr => Fin.ext (by dsimp only at hr; omega))
          (fun r => lt_of_lt_of_le (show start + r.1 < numCells ι by omega)
            (le_trans (by rw [hNb_eq] at hGl; exact hGl.1) (le_of_lt hM.hCmax_lt_w)))
          (fun b => lt_of_le_of_lt (hGl.2.2.1 b) hPre.hCtB_lt)
          (fun r => by
            let c := idx r
            have hc := hCl.2.2 c
            have hCB := SingleClockSpeedup.cell_valid_bridge
              (localDeg := localDeg) (localPort := localPort) (auxArity := auxArity)
              (origs := cellOrigList ι c) (auxs := cellAuxType ι c)
              (intW := cellIntBundleWidth ι c) (origWire := origPortWire ι c)
              (auxWire := auxPortWire ι c)
              ht1 hB_ratio hPre.h3Ct_lt hPre.h2MW_lt hGl.2.2.1 (hAtt'_01456 ι c) (hAtt'_orig ι c)
              hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2
            refine ⟨hCB.1, hCB.2.1, hCB.2.2.1, hCB.2.2.2.1, hCB.2.2.2.2.1, hCB.2.2.2.2.2.1, hCB.2.2.2.2.2.2.1,
              fun q p' => ?_, hCB.2.2.2.2.2.2.2.1, fun a p' => ?_, hCB.2.2.2.2.2.2.2.2⟩
            · obtain ⟨j', h0, h1, h2, h3, h4, h56⟩ := hc.2.2.2.2.2.2.1 q p'
              refine ⟨j', by rw [hAtt'_orig ι c j' 0 h0]; exact h0,
                by rw [hAtt'_orig ι c j' 1 h0]; exact h1,
                by rw [hAtt'_orig ι c j' 2 h0]; exact h2,
                by rw [hAtt'_orig ι c j' 3 h0]; exact h3,
                by rw [hAtt'_orig ι c j' 4 h0]; exact h4, ?_⟩
              cases hW : origPortWire ι c q p' with
              | inl bo =>
                rcases bo with ⟨b, off⟩; rw [hW] at h56; dsimp only at h56 ⊢
                rw [hAtt'_orig ι c j' 5 h0, hAtt'_orig ι c j' 6 h0, hAtt'_orig ι c j' 4 h0]; exact h56
              | inr bo =>
                rcases bo with ⟨b, off⟩; rw [hW] at h56; dsimp only at h56 ⊢
                rw [hAtt'_orig ι c j' 5 h0, hAtt'_orig ι c j' 6 h0, hAtt'_orig ι c j' 4 h0]; exact h56
            · obtain ⟨j', h0, h1, h4, h56⟩ := hc.2.2.2.2.2.2.2.2.1 a p'
              refine ⟨j', by rw [hAtt'_01456 ι c j' 0 (by decide) (by decide)]; exact h0,
                by rw [hAtt'_01456 ι c j' 1 (by decide) (by decide)]; exact h1,
                by rw [hAtt'_01456 ι c j' 4 (by decide) (by decide)]; exact h4, ?_⟩
              cases hW : auxPortWire ι c a p' with
              | inl bo =>
                rcases bo with ⟨b, off⟩; rw [hW] at h56; dsimp only at h56 ⊢
                rw [hAtt'_01456 ι c j' 5 (by decide) (by decide), hAtt'_01456 ι c j' 6 (by decide) (by decide),
                    hAtt'_01456 ι c j' 4 (by decide) (by decide)]; exact h56
              | inr bo =>
                rcases bo with ⟨b, off⟩; rw [hW] at h56; dsimp only at h56 ⊢
                rw [hAtt'_01456 ι c j' 5 (by decide) (by decide), hAtt'_01456 ι c j' 6 (by decide) (by decide),
                    hAtt'_01456 ι c j' 4 (by decide) (by decide)]; exact h56)
        dsimp only at hUApp hLenLe ⊢
        refine SingleClockSpeedup.eval_from_list_eq
          (fun L => U fun idx' =>
            if _h : idx'.1 < P.ℓ / (10 * P.w) * (10 * P.w) then
              (L.getD (idx'.1 / (10 * P.w)) (fun _ => 0)
                ⟨(idx'.1 % (10 * P.w)) / P.w,
                  Nat.div_lt_of_lt_mul (by
                    have hmod := Nat.mod_lt idx'.1 (show 0 < 10 * P.w by have := hS.hw_def; omega)
                    rw [mul_comm P.w 10]; exact hmod)⟩).getLsbD ((idx'.1 % (10 * P.w)) % P.w)
            else false)
          ?_ hLenLe hUApp ?_
        · refine congrArg List.flatten (congrArg List.ofFn (funext fun r =>
            congrArg₂ (· ++ ·)
              (congrArg₂ (· ++ ·)
                (congrArg₂ (· ++ ·)
                  (congrArg List.flatten (congrArg List.ofFn (funext fun q =>
                    congrArg₂ List.cons (funext fun (f : Fin 10) => by fin_cases f <;> rfl)
                      (by
                        split_ifs
                        · refine congrArg List.ofFn (funext fun _ => funext fun (f : Fin 10) => ?_)
                          fin_cases f <;> rfl
                        · rfl))))
                  (congrArg List.ofFn (funext fun _ => funext fun (f : Fin 10) => by fin_cases f <;> rfl)))
                (congrArg List.ofFn (funext fun _ => funext fun (f : Fin 10) => by fin_cases f <;> rfl)))
              (congrArg List.flatten (congrArg List.ofFn (funext fun j' => by
                by_cases h5 : cellAtt' ι (idx r) j' 5 = 0
                · rw [if_pos h5, if_pos h5]
                  refine congrArg (fun x => [x]) (funext fun (f : Fin 10) => ?_)
                  fin_cases f <;> rfl
                · rw [if_neg h5, if_neg h5]
                  refine congrArg List.ofFn (funext fun _ => funext fun (f : Fin 10) => ?_)
                  fin_cases f <;> rfl)))))
        · refine Finset.prod_congr rfl fun r _ => Finset.sum_congr rfl fun intA _ =>
            congrArg₂ (· * ·)
              (Finset.prod_congr rfl fun q _ => congrArg _ (funext fun p' => by cases origPortWire ι (idx r) q p' <;> rfl))
              (Finset.prod_congr rfl fun a _ => congrArg _ (funext fun p' => by cases auxPortWire ι (idx r) a p' <;> rfl)))
      hℬTri hℬEval hRD_le_R
      hPre.hH_lt hPre.hE_lt hPre.hB_lt hPre.hu_lt hPre.ht_lt hPre.hϱ_lt
      (fun _ => hPre.hu_lt) (by rw [hS.hℓ_def]; exact hS.h2m_lt_2w)
      hj_lt_w
      (fun ι => SingleClockSpeedup.cell_bounds_bridge
        (by have := hS.hw_def; omega) hH_pos ht1 hB_ratio (by simp [Finset.sum_const, smul_eq_mul])
        hPre.hE_lt hPre.hNA_lt hPre.h3Ct_lt hPre.hCtB_lt hPre.h2MW_lt
        (by rw [hNb_eq]; exact hM.hOmax_lt_w)
        (by rw [← hS.hS_def]; exact hPre.hCellCap)
        (outerBundleWidth ι) (cellOfOrig ι) (cellNumOrigs ι) (cellNumAux ι)
        (cellNumIntBundles ι) (cellNumAtt ι) (cellOrigList ι) (cellAuxType ι)
        (cellIntBundleWidth ι) (cellAtt ι) (cellAtt' ι)
        (hAtt'_01456 ι) (hAtt'_orig ι) (hAtt'_mod ι)
        (hH2Global ι).1 (hH2Global ι).2.1 (hH2Global ι).2.2.1 (hH2Global ι).2.2.2.1 (hH2Global ι).2.2.2.2
        (hH2Cell ι).1 (hH2Cell ι).2.1
        (fun c => let hc := (hH2Cell ι).2.2 c; ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2.2.1⟩))
      hSpace_eq hTime_eq
  -- 10. Derive the diagonalization contradiction `1 = 0` in `ZMod p`
  have hEq1 : ramAcceptCount p diagProg P.T D = 1 + ramAcceptCount p Sim (P.T - 6) D :=
    hDiag p P.w P.T D (by have := hS.hw_def; omega) hS.hT6
  have hEq2 : ramAcceptCount p diagProg P.T D =
      ∑ ι : Fin numIdx,
        ∑ ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool,
          ∏ c : Fin (numCells ι), cellVal D ι c ζ := by
    rw [← hBktVal D hDZero, hH2Val (tableOf D)]
  have hEq3 : ramAcceptCount p Sim (P.T - 6) D = 1 + ramAcceptCount p Sim (P.T - 6) D :=
    calc ramAcceptCount p Sim (P.T - 6) D
        = ramAcceptCount p diagProg P.T D := by rw [hSimAcc, ← hEq2]
      _ = 1 + ramAcceptCount p Sim (P.T - 6) D := hEq1
  have h10 : (1 : ZMod p) = 0 := by
    have h := congrArg (fun z : ZMod p => z - ramAcceptCount p Sim (P.T - 6) D) hEq3
    simpa using h.symm
  exact one_ne_zero h10
