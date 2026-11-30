-- Prove2me | solution 2 for BddExp3SUM.coefficient_cap
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:50:18.084126+00:00
-- url     : https://prove2.me/submissions/68281778-3d27-41a0-bda7-a409eb671d99

import Definitions.hex_ec.hex_3d.Def_BddExp3SUM_CoefficientSampler
import Definitions.hex_6f.hex_12.Def_BddExp3SUM_Hash
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open BddExp3SUM

set_option maxHeartbeats 2400000

private theorem value_cons {c : ℕ} (head : Bool) (tail : Fin c → Bool) :
    attemptValue (Fin.cons head tail) =
      (if head then 1 else 0) + 2 * attemptValue tail := by
  unfold attemptValue
  rw [Fin.sum_univ_succ, Fin.cons_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Fin.cons_succ, pow_succ, Nat.mul_comm]

private theorem value_lt : ∀ {c : ℕ} (a : Fin c → Bool), attemptValue a < 2 ^ c
  | 0, a => by simp [attemptValue]
  | c + 1, a => by
      rw [← Fin.cons_self_tail a, value_cons, pow_succ]
      have h := value_lt (Fin.tail a)
      cases a 0 <;> simp_all <;> omega

private theorem value_injective (c : ℕ) :
    Function.Injective (@attemptValue c) := by
  induction c with
  | zero => intro a b _; exact Subsingleton.elim _ _
  | succ c ih =>
      intro a b eq
      have ha := value_cons (a 0) (Fin.tail a)
      have hb := value_cons (b 0) (Fin.tail b)
      rw [Fin.cons_self_tail] at ha hb
      have hhead : a 0 = b 0 := by
        have hparity := congrArg (fun n : ℕ => n % 2) eq
        rw [ha, hb] at hparity
        cases hA : a 0 <;> cases hB : b 0 <;> simp [hA, hB] at hparity ⊢ <;> omega
      have htail : Fin.tail a = Fin.tail b := by
        apply ih
        rw [hhead] at ha
        omega
      rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, hhead, htail]

private noncomputable def bitEquiv (c : ℕ) :
    (Fin c → Bool) ≃ Fin (2 ^ c) := by
  classical
  let f (a : Fin c → Bool) : Fin (2 ^ c) := ⟨attemptValue a, value_lt a⟩
  have hf : Function.Injective f :=
    fun _ _ h => value_injective c (congrArg Fin.val h)
  apply Equiv.ofBijective f
  exact ⟨hf, (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [Fintype.card_fun]⟩ |>.surjective⟩

private theorem accepted_cons {M c n : ℕ} (b : Fin c → Bool)
    (a : Fin n → Fin c → Bool) :
    accepted M (Fin.cons b a) =
      if attemptValue b < M then (attemptValue b : ZMod M) :: accepted M a
      else accepted M a := by
  unfold accepted
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.tail_cons]
  split <;> simp_all

private theorem first_zero {B : Type} (l : List B) (w : Fin 0 → B) :
    firstCoeffs l 0 = some w := by
  unfold firstCoeffs
  rw [dif_pos (Nat.zero_le _)]
  congr 1
  exact Subsingleton.elim _ _

private theorem first_succ_cons {B : Type} (l : List B) (x : B) (t : ℕ)
    (w : Fin (t+1) → B) :
    firstCoeffs (x::l) (t+1) = some w ↔
      x = w 0 ∧ firstCoeffs l t = some (Fin.tail w) := by
  unfold firstCoeffs
  by_cases hl : t ≤ l.length
  · have hs : t + 1 ≤ (x::l).length := by simpa using hl
    rw [dif_pos hs, dif_pos hl]
    simp only [Option.some.injEq]
    constructor
    · intro h
      constructor
      · simpa using congrFun h (0 : Fin (t+1))
      · funext i
        simpa [Fin.tail] using congrFun h i.succ
    · rintro ⟨hhead, htail⟩
      funext i
      induction i using Fin.cases with
      | zero => simpa using hhead
      | succ i => simpa [Fin.tail] using congrFun htail i
  · have hs : ¬ t+1 ≤ (x::l).length := by simpa using hl
    simp [hl, hs]

private theorem first_inhabited {B : Type} (l : List B) (t : ℕ) :
    (∃ w, firstCoeffs l t = some w) ↔ t ≤ l.length := by
  unfold firstCoeffs
  split <;> simp_all

private theorem prob_formula {Ω : Type} [Fintype Ω] (P : Ω → Prop) (s : Finset Ω)
    (hs : ∀ a, a ∈ s ↔ P a) : uniformProb P = (s.card : ℝ) / Fintype.card Ω := by
  classical
  have h : Finset.univ.filter P = s := by
    ext a
    simp [hs]
  unfold uniformProb
  congr 1
  exact congrArg (fun x : Finset Ω => (x.card : ℝ)) h

private theorem card_split {B : Type} [Fintype B] {n : ℕ}
    (P : (Fin (n+1) → B) → Prop) [DecidablePred P] :
    Fintype.card {a // P a} =
      ∑ b : B, Fintype.card {a : Fin n → B // P (Fin.cons b a)} := by
  let split : {a // P a} ≃ Σ b : B, {a : Fin n → B // P (Fin.cons b a)} :=
    { toFun := fun a => ⟨a.val 0, ⟨Fin.tail a.val, by simpa using a.property⟩⟩
      invFun := fun b => ⟨Fin.cons b.1 b.2.val, b.2.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        exact Fin.cons_self_tail a.val
      right_inv := by
        rintro ⟨b,a,ha⟩
        simp
        exact heq_of_eq (Subtype.ext rfl) }
  exact (Fintype.card_congr split).trans Fintype.card_sigma

private theorem card_unique_bits {M c : ℕ} [NeZero M] (hM : M ≤ 2 ^ c)
    (z : ZMod M) :
    ∃! b : Fin c → Bool, attemptValue b < M ∧ (attemptValue b : ZMod M) = z := by
  let chosen := (bitEquiv c).symm ⟨z.val, (ZMod.val_lt z).trans_le hM⟩
  have hchosen : attemptValue chosen = z.val := by
    change ((bitEquiv c) chosen).val = z.val
    simp [chosen]
  refine ⟨chosen, ⟨hchosen ▸ ZMod.val_lt z, ?_⟩, ?_⟩
  · rw [hchosen, ZMod.natCast_zmod_val]
  · intro y hy
    apply value_injective c
    rw [hchosen, ← hy.2, ZMod.val_natCast, Nat.mod_eq_of_lt hy.1]

private theorem fiber_count {M c : ℕ} [NeZero M] (hM : M ≤ 2 ^ c) :
    ∀ (n t : ℕ) (u v : Fin t → ZMod M),
      (open Classical in Fintype.card {a : Fin n → Fin c → Bool //
        firstCoeffs (accepted M a) t = some u}) =
      (open Classical in Fintype.card {a : Fin n → Fin c → Bool //
        firstCoeffs (accepted M a) t = some v}) := by
  classical
  intro n
  induction n with
  | zero =>
      intro t u v
      cases t with
      | zero =>
          exact Fintype.card_congr (Equiv.subtypeEquivRight
            (fun _ => ⟨fun _ => first_zero _ v, fun _ => first_zero _ u⟩))
      | succ t =>
          have h (a : Fin 0 → Fin c → Bool) : accepted M a = [] := by simp [accepted]
          simp [firstCoeffs, h]
  | succ n ih =>
      intro t u v
      cases t with
      | zero =>
          exact Fintype.card_congr (Equiv.subtypeEquivRight
            (fun _ => ⟨fun _ => first_zero _ v, fun _ => first_zero _ u⟩))
      | succ t =>
          let count (b : Fin c → Bool) (w : Fin (t+1) → ZMod M) :=
            Fintype.card {a : Fin n → Fin c → Bool //
              firstCoeffs (accepted M (Fin.cons b a)) (t+1) = some w}
          let tailCount (k : ℕ) (w : Fin k → ZMod M) :=
            Fintype.card {a : Fin n → Fin c → Bool //
              firstCoeffs (accepted M a) k = some w}
          let R (b : Fin c → Bool) := M ≤ attemptValue b
          have hformula (w : Fin (t+1) → ZMod M) (chosen : Fin c → Bool)
              (hUnique : ∀ b, (attemptValue b < M ∧ (attemptValue b : ZMod M) = w 0) ↔
                b = chosen) (b : Fin c → Bool) :
              count b w = (if R b then tailCount (t+1) w else 0) +
                (if b = chosen then tailCount t (Fin.tail w) else 0) := by
            have heq (P Q : (Fin n → Fin c → Bool) → Prop)
                [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
                Fintype.card {a // P a} = Fintype.card {a // Q a} :=
              Fintype.card_congr (Equiv.subtypeEquivRight h)
            by_cases hlt : attemptValue b < M
            · by_cases hsame : (attemptValue b : ZMod M) = w 0
              · have hc := (hUnique b).mp ⟨hlt,hsame⟩
                rw [if_neg (not_le.mpr hlt : ¬ R b), if_pos hc, zero_add]
                exact heq _ _ (by intro a; simp [accepted_cons, hlt, first_succ_cons, hsame])
              · have hc : b ≠ chosen := fun h => hsame ((hUnique b).mpr h).2
                rw [if_neg (not_le.mpr hlt : ¬ R b), if_neg hc, add_zero]
                rw [show count b w = Fintype.card {a : Fin n → Fin c → Bool // False} from
                  heq _ _ (by intro a; simp [accepted_cons, hlt, first_succ_cons, hsame])]
                simp
            · have hc : b ≠ chosen := fun h => hlt ((hUnique b).mpr h).1
              rw [if_pos (le_of_not_gt hlt : R b), if_neg hc, add_zero]
              exact heq _ _ (by intro a; simp [accepted_cons, hlt])
          obtain ⟨bu, hu, hu'⟩ := card_unique_bits hM (u 0)
          obtain ⟨bv, hv, hv'⟩ := card_unique_bits hM (v 0)
          have hsum (w : Fin (t+1) → ZMod M) (b : Fin c → Bool)
              (hb : attemptValue b < M ∧ (attemptValue b : ZMod M) = w 0)
              (huniq : ∀ b', (attemptValue b' < M ∧ (attemptValue b' : ZMod M) = w 0) → b' = b) :
              (∑ b', count b' w) =
                (∑ b', if R b' then tailCount (t+1) w else 0) +
                  tailCount t (Fin.tail w) := by
            simp_rw [hformula w b (fun b' => ⟨huniq b', fun h => h.symm ▸ hb⟩)]
            rw [Finset.sum_add_distrib]
            simp
          rw [card_split, card_split]
          change (∑ b, count b u) = ∑ b, count b v
          rw [hsum u bu hu hu', hsum v bv hv hv']
          have h1 : tailCount (t+1) u = tailCount (t+1) v := ih (t+1) u v
          have h2 : tailCount t (Fin.tail u) = tailCount t (Fin.tail v) :=
            ih t (Fin.tail u) (Fin.tail v)
          rw [h1, h2]

private theorem event_eq_count {M c n t : ℕ} [NeZero M] (hM : M ≤ 2 ^ c) :
    ∃ k : ℕ, ∀ E : Finset (Fin t → ZMod M),
      (open Classical in (Finset.univ.filter fun a : Fin n → Fin c → Bool =>
        ∃ w ∈ E, firstCoeffs (accepted M a) t = some w).card) = E.card * k := by
  classical
  let fiber (w : Fin t → ZMod M) :=
    Finset.univ.filter fun a : Fin n → Fin c → Bool =>
      firstCoeffs (accepted M a) t = some w
  let k := (fiber (fun _ => 0)).card
  refine ⟨k, fun E => ?_⟩
  have hc (w : Fin t → ZMod M) : (fiber w).card = k := by
    simp only [k, fiber, ← Fintype.card_subtype]
    exact fiber_count hM n t w _
  have hunion : (Finset.univ.filter fun a : Fin n → Fin c → Bool =>
      ∃ w ∈ E, firstCoeffs (accepted M a) t = some w) = E.biUnion fiber := by
    ext a
    simp [fiber, Finset.mem_biUnion]
  have hd : (E : Set (Fin t → ZMod M)).PairwiseDisjoint fiber := by
    intro w _ v _ hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact hne (Option.some.inj (h1.symm.trans h2))
  rw [hunion, Finset.card_biUnion hd]
  simp [hc]

private theorem abort_bound {M c : ℕ} [NeZero M]
    (hm0 : M ≤ 2 ^ c) (hm1 : 2 ^ c ≤ 2 * M) (t : ℕ) :
    uniformProb (fun a : Fin (24*t) → Fin c → Bool => (accepted M a).length < t) ≤ 1/12 := by
  classical
  by_cases hzero : t = 0
  · simp [hzero, uniformProb]
  let B := Fin c → Bool
  let N := 24*t
  let L := Fintype.card B
  let weight (b : B) : ℝ := if attemptValue b < M then 1/2 else 1
  let count (a : Fin N → B) := (accepted M a).length
  let bad := (Finset.univ : Finset (Fin N → B)).filter fun a => count a < t
  have hL : L = 2 ^ c := by simp [L, B, Fintype.card_fun]
  have hLp : 0 < (L : ℝ) := by rw [hL]; positivity
  have hAccepted : (Finset.univ.filter fun b : B => attemptValue b < M).card = M := by
    rw [← Fintype.card_subtype]
    let f (b : {b : B // attemptValue b < M}) : Fin M := ⟨attemptValue b.val,b.property⟩
    have hi : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      exact value_injective c (congrArg Fin.val eq)
    have hs : Function.Surjective f := by
      intro m
      let b := (bitEquiv c).symm ⟨m.val, m.isLt.trans_le hm0⟩
      have hb : attemptValue b = m.val := by
        change ((bitEquiv c) b).val = m.val
        simp [b]
      exact ⟨⟨b, hb.symm ▸ m.isLt⟩, Fin.ext hb⟩
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  have hsumWeight : (∑ b : B, weight b) ≤ (3/4 : ℝ) * L := by
    calc
      _ = ∑ b : B, (1 - if attemptValue b < M then (1/2 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        unfold weight
        split <;> norm_num
      _ = (L : ℝ) - (M : ℝ) * (1/2) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
          Finset.sum_const, hAccepted]
        simp [L, nsmul_eq_mul]
      _ ≤ _ := by
        have hm : (L : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (hL.trans_le hm1)
        linarith
  have hpower (n : ℕ) (a : Fin n → B) :
      (∏ i, weight (a i)) = (1/2 : ℝ) ^ (accepted M a).length := by
    induction n with
    | zero => simp [accepted]
    | succ n ih =>
        have heq := accepted_cons (M:=M) (a 0) (Fin.tail a)
        rw [Fin.cons_self_tail] at heq
        rw [Fin.prod_univ_succ, heq]
        change weight (a 0) * (∏ i, weight ((Fin.tail a) i)) = _
        rw [ih]
        unfold weight
        split <;> simp_all [pow_succ, mul_comm]
  have hweightNonneg (b : B) : 0 ≤ weight b := by unfold weight; split <;> norm_num
  have hBad :
      (bad.card : ℝ) * (1/2 : ℝ)^t ≤ ((3/4 : ℝ) * L) ^ N := by
    calc
      _ = ∑ _a ∈ bad, (1/2 : ℝ)^t := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ bad, ∏ i, weight (a i) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [hpower]
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        exact (Finset.mem_filter.mp ha).2.le
      _ ≤ ∑ a : Fin N → B, ∏ i, weight (a i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
          Finset.prod_nonneg (fun _ _ => hweightNonneg _))
      _ = (∑ b : B, weight b)^N := (Fintype.sum_pow _ _).symm
      _ ≤ _ := pow_le_pow_left₀
        (Finset.sum_nonneg (fun _ _ => hweightNonneg _)) hsumWeight _
  have htotal : (Fintype.card (Fin N → B) : ℝ) = (L : ℝ)^N := by
    simp [Fintype.card_fun, L]
  have hp : (0 : ℝ) < (1/2 : ℝ)^t := by positivity
  have hden : (0 : ℝ) < (L : ℝ)^N := pow_pos hLp _
  have hscaled : ((bad.card : ℝ) / (L : ℝ)^N) * (1/2 : ℝ)^t ≤ (3/4 : ℝ)^N := by
    rw [mul_pow] at hBad
    calc
      _ = ((bad.card : ℝ) * (1/2 : ℝ)^t) / (L : ℝ)^N := by ring
      _ ≤ (((3/4 : ℝ)^N * (L : ℝ)^N) / (L : ℝ)^N) :=
        div_le_div_of_nonneg_right hBad hden.le
      _ = _ := mul_div_cancel_right₀ _ hden.ne'
  have hsmall : ((3/4 : ℝ)^24 / (1/2))^t ≤ 1/12 := by
    calc
      _ ≤ (1/12 : ℝ)^t := pow_le_pow_left₀ (by positivity) (by norm_num) t
      _ ≤ (1/12 : ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.one_le_iff_ne_zero.mpr hzero)
      _ = _ := pow_one _
  rw [prob_formula _ bad (by intro a; simp [bad,count])]
  rw [htotal]
  calc
    _ ≤ (3/4 : ℝ)^N / (1/2 : ℝ)^t := (le_div_iff₀ hp).mpr hscaled
    _ = ((3/4 : ℝ)^24 / (1/2))^t := by
      change (3/4 : ℝ)^(24*t) / (1/2 : ℝ)^t = _
      rw [pow_mul]
      exact (div_pow _ _ _).symm
    _ ≤ _ := hsmall

theorem solution {M : ℕ} [NeZero M] (hM : 2 ≤ M) (t : ℕ) :
    (2 : ℝ) ^ C M / M ≤ 2 ∧
    uniformProb (fun a : Fin (24 * t) → Fin (C M) → Bool => (accepted M a).length < t) ≤ 1 / 12 ∧
    ∀ E : Finset (Fin t → ZMod M),
      (E.card : ℝ) / (M : ℝ) ^ t - 1 / 12 ≤
        uniformProb (fun a : Fin (24 * t) → Fin (C M) → Bool =>
          ∃ w ∈ E, firstCoeffs (accepted M a) t = some w) := by
  classical
  have hlo : M ≤ 2 ^ C M := Nat.le_pow_clog (by decide) _
  have hhi : 2 ^ C M ≤ 2 * M := by
    have h := Nat.pow_pred_clog_lt_self (b:=2) (by decide) (show 1 < M by omega)
    change 2 ^ (C M).pred < M at h
    have hc : (C M).pred + 1 = C M :=
      Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) (show 1 < M by omega))
    rw [← hc, pow_succ]
    omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hscale : (2 : ℝ)^C M ≤ 2 * M := by exact_mod_cast hhi
  have hAbort := abort_bound hlo hhi t
  refine ⟨(div_le_iff₀ hMpos).mpr hscale, hAbort, fun E => ?_⟩
  let Ω := Fin (24*t) → Fin (C M) → Bool
  let good := (Finset.univ : Finset Ω).filter fun a => t ≤ (accepted M a).length
  let bad := (Finset.univ : Finset Ω).filter fun a => (accepted M a).length < t
  have htot : good.card + bad.card = Fintype.card Ω := by
    have hdisjoint : Disjoint good bad := Finset.disjoint_left.mpr (by
      intro a ha hb
      exact (not_lt_of_ge (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2)
    have hUnion : good ∪ bad = Finset.univ := by
      ext a
      simp [good,bad,le_or_gt]
    rw [← Finset.card_union_of_disjoint hdisjoint, hUnion, Finset.card_univ]
  have hΩ : 0 < (Fintype.card Ω : ℝ) := by
    have hnon : Nonempty Ω := ⟨fun _ _ => false⟩
    exact_mod_cast (Fintype.card_pos (α:=Ω))
  have hmask : (good.card : ℝ) / Fintype.card Ω +
      (bad.card : ℝ) / Fintype.card Ω = 1 := by
    rw [← add_div, ← Nat.cast_add, htot, div_self hΩ.ne']
  have hgood : 1 - (1/12 : ℝ) ≤ (good.card : ℝ) / Fintype.card Ω := by
    rw [prob_formula _ bad (by intro a; simp [bad])] at hAbort
    linarith
  obtain ⟨k,hk⟩ := event_eq_count (n:=24*t) (t:=t) hlo
  have hall := hk Finset.univ
  have heq : (Finset.univ.filter fun a : Ω =>
        ∃ w ∈ (Finset.univ : Finset (Fin t → ZMod M)),
          firstCoeffs (accepted M a) t = some w) = good := by
    ext a
    simp [good, first_inhabited]
  rw [heq, Finset.card_univ] at hall
  have hcard : good.card = M^t * k := by
    simpa [Fintype.card_fun, ZMod.card] using hall
  let ρ : ℝ := (E.card : ℝ) / (M : ℝ)^t
  have hr : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hr1 : ρ ≤ 1 := by
    apply (div_le_one (pow_pos hMpos _)).mpr
    have ht' : E.card ≤ M^t := by
      simpa [Fintype.card_fun, ZMod.card] using Finset.card_le_univ E
    exact_mod_cast ht'
  have hfactor :
      uniformProb (fun a : Ω => ∃ w ∈ E, firstCoeffs (accepted M a) t = some w) =
        ρ * ((good.card : ℝ) / Fintype.card Ω) := by
    let success := (Finset.univ : Finset Ω).filter fun a =>
      ∃ w ∈ E, firstCoeffs (accepted M a) t = some w
    have hcount : success.card = E.card * k := hk E
    rw [prob_formula _ success (by intro a; simp [success]), hcount, hcard]
    push_cast
    dsimp [ρ, Ω]
    field_simp [(pow_pos hMpos t).ne']
  rw [hfactor]
  change ρ - 1/12 ≤ _
  have hh := mul_le_mul_of_nonneg_left hgood hr
  linarith
