-- Prove2me | solution 1 for BergerSchwichtenberg1991V2.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-29T19:25:09.918877+00:00
-- url     : https://prove2.me/submissions/8d3227e7-8f94-4930-a1ec-7278d46b897e

import Definitions.hex_ec.hex_03.Def_BergerSchwichtenberg1991V2_Models
import Theorems.hex_a1.hex_9a.Thm_BergerSchwichtenberg1991V2_lemma_2
import Mathlib.Computability.Primrec.List

set_option autoImplicit false

open BergerSchwichtenberg1991V2

universe u

/-! ## Section 1: Bridge from Mathlib `Nat.Primrec` to `BergerSchwichtenberg1991V2.IsPrimRec` -/

private theorem isPrimRec_of_eq {k : Nat} {f g : (Fin k → Nat) → Nat}
    (hf : IsPrimRec f) (h : ∀ v, f v = g v) : IsPrimRec g :=
  (funext h : f = g) ▸ hf

private theorem isPrimRec_const {k : Nat} : ∀ c : Nat, IsPrimRec (k := k) (fun _ => c)
  | 0 => .zero
  | c + 1 => .comp .succ (fun _ => isPrimRec_const c)

private theorem isPrimRec_unary_comp {k : Nat} {g : Nat → Nat} {f : (Fin k → Nat) → Nat}
    (hg : IsUnaryPrimRec g) (hf : IsPrimRec f) : IsPrimRec (fun v => g (f v)) :=
  .comp hg (fun _ => hf)

private theorem isPrimRec_binary_comp {k : Nat} {g : Nat → Nat → Nat}
    {f₁ f₂ : (Fin k → Nat) → Nat}
    (hg : IsBinaryPrimRec g) (hf₁ : IsPrimRec f₁) (hf₂ : IsPrimRec f₂) :
    IsPrimRec (fun v => g (f₁ v) (f₂ v)) := by
  have h : IsPrimRec (fun v => (fun w : Fin 2 → Nat => g (w ⟨0, by decide⟩) (w ⟨1, by decide⟩))
      (fun j => if j.val = 0 then f₁ v else f₂ v)) :=
    .comp (hs := fun j v => if j.val = 0 then f₁ v else f₂ v) hg (fun j => by
      match j with
      | ⟨0, _⟩ => simpa using hf₁
      | ⟨1, _⟩ => simpa using hf₂)
  exact isPrimRec_of_eq h (fun v => by simp)

private theorem isBinaryPrimRec_add : IsBinaryPrimRec (· + ·) := by
  have h : IsPrimRec (k := 2) (fun v =>
      Nat.rec
        ((fun u : Fin 1 → Nat => u ⟨0, by decide⟩) (fun i => v ⟨i.val + 1, by omega⟩))
        (fun y ih =>
          (fun u : Fin 3 → Nat => u ⟨1, by decide⟩ + 1) (fun j =>
            if _hj0 : j.val = 0 then y
            else if _hj1 : j.val = 1 then ih
            else v ⟨j.val - 1, by omega⟩))
        (v ⟨0, by omega⟩)) :=
    IsPrimRec.prec (k := 1) (.proj ⟨0, by decide⟩)
      (.comp .succ (fun _ => .proj ⟨1, by decide⟩))
  refine isPrimRec_of_eq h (fun v => ?_)
  dsimp only
  have aux : ∀ a b : Nat, Nat.rec b (fun _ ih => ih + 1) a = a + b := by
    intro a b
    induction a with
    | zero => simp
    | succ n ih => simp [ih, Nat.succ_add]
  simpa using aux (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)

private theorem isUnaryPrimRec_pred : IsUnaryPrimRec Nat.pred := by
  have h : IsPrimRec (k := 1) (fun v =>
      Nat.rec
        ((fun _ : Fin 0 → Nat => 0) (fun i => v ⟨i.val + 1, by omega⟩))
        (fun y ih =>
          (fun u : Fin 2 → Nat => u ⟨0, by decide⟩) (fun j =>
            if _hj0 : j.val = 0 then y
            else if _hj1 : j.val = 1 then ih
            else v ⟨j.val - 1, by omega⟩))
        (v ⟨0, by omega⟩)) :=
    IsPrimRec.prec (k := 0) .zero (.proj ⟨0, by decide⟩)
  refine isPrimRec_of_eq h (fun v => ?_)
  dsimp only
  cases (v ⟨0, by decide⟩) <;> rfl

private theorem isBinaryPrimRec_sub_rev : IsBinaryPrimRec (fun a b => b - a) := by
  have h : IsPrimRec (k := 2) (fun v =>
      Nat.rec
        ((fun u : Fin 1 → Nat => u ⟨0, by decide⟩) (fun i => v ⟨i.val + 1, by omega⟩))
        (fun y ih =>
          (fun u : Fin 3 → Nat => Nat.pred (u ⟨1, by decide⟩)) (fun j =>
            if _hj0 : j.val = 0 then y
            else if _hj1 : j.val = 1 then ih
            else v ⟨j.val - 1, by omega⟩))
        (v ⟨0, by omega⟩)) :=
    IsPrimRec.prec (k := 1) (.proj ⟨0, by decide⟩)
      (isPrimRec_unary_comp isUnaryPrimRec_pred (.proj ⟨1, by decide⟩))
  refine isPrimRec_of_eq h (fun v => ?_)
  dsimp only
  have aux : ∀ a b : Nat, Nat.rec b (fun _ ih => Nat.pred ih) a = b - a := by
    intro a b
    induction a with
    | zero => rfl
    | succ n ih =>
      rw [Nat.sub_succ]
      exact congrArg Nat.pred ih
  simpa using aux (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)

private theorem isBinaryPrimRec_sub : IsBinaryPrimRec (· - ·) :=
  isPrimRec_binary_comp (k := 2) (g := fun a b => b - a) isBinaryPrimRec_sub_rev
    (.proj ⟨1, by decide⟩) (.proj ⟨0, by decide⟩)

private theorem isBinaryPrimRec_mul : IsBinaryPrimRec (· * ·) := by
  have h : IsPrimRec (k := 2) (fun v =>
      Nat.rec
        ((fun _ : Fin 1 → Nat => 0) (fun i => v ⟨i.val + 1, by omega⟩))
        (fun y ih =>
          (fun u : Fin 3 → Nat => u ⟨1, by decide⟩ + u ⟨2, by decide⟩) (fun j =>
            if _hj0 : j.val = 0 then y
            else if _hj1 : j.val = 1 then ih
            else v ⟨j.val - 1, by omega⟩))
        (v ⟨0, by omega⟩)) :=
    IsPrimRec.prec (k := 1) .zero
      (isPrimRec_binary_comp isBinaryPrimRec_add (.proj ⟨1, by decide⟩) (.proj ⟨2, by decide⟩))
  refine isPrimRec_of_eq h (fun v => ?_)
  dsimp only
  have aux : ∀ a b : Nat, Nat.rec 0 (fun _ ih => ih + b) a = a * b := by
    intro a b
    induction a with
    | zero => simp
    | succ n ih => simp [ih, Nat.succ_mul]
  simpa using aux (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)

private theorem isPrimRec_ifZero {k : Nat} {c t e : (Fin k → Nat) → Nat}
    (hc : IsPrimRec c) (ht : IsPrimRec t) (he : IsPrimRec e) :
    IsPrimRec (fun v => if c v = 0 then t v else e v) := by
  have hbase : IsPrimRec (k := 3) (fun u =>
      Nat.rec
        ((fun w : Fin 2 → Nat => w ⟨0, by decide⟩) (fun i => u ⟨i.val + 1, by omega⟩))
        (fun y ih =>
          (fun w : Fin 4 → Nat => w ⟨3, by decide⟩) (fun j =>
            if _hj0 : j.val = 0 then y
            else if _hj1 : j.val = 1 then ih
            else u ⟨j.val - 1, by omega⟩))
        (u ⟨0, by omega⟩)) :=
    IsPrimRec.prec (k := 2) (.proj ⟨0, by decide⟩) (.proj ⟨3, by decide⟩)
  have hbase' : IsPrimRec (k := 3) (fun u =>
      Nat.rec (u ⟨1, by omega⟩) (fun _ _ => u ⟨2, by omega⟩) (u ⟨0, by omega⟩)) :=
    isPrimRec_of_eq hbase (fun u => by
      dsimp only
      cases u ⟨0, by omega⟩ <;> rfl)
  have hcomp : IsPrimRec (fun v =>
      (fun u : Fin 3 → Nat =>
        Nat.rec (u ⟨1, by omega⟩) (fun _ _ => u ⟨2, by omega⟩) (u ⟨0, by omega⟩))
      (fun j => if j.val = 0 then c v else if j.val = 1 then t v else e v)) :=
    .comp (hs := fun j v => if j.val = 0 then c v else if j.val = 1 then t v else e v) hbase' (fun j => by
      match j with
      | ⟨0, _⟩ => simpa using hc
      | ⟨1, _⟩ => simpa using ht
      | ⟨2, _⟩ => simpa using he)
  refine isPrimRec_of_eq hcomp (fun v => ?_)
  dsimp only
  cases c v <;> rfl

private theorem isPrimRec_ifLt {k : Nat} {a b t e : (Fin k → Nat) → Nat}
    (ha : IsPrimRec a) (hb : IsPrimRec b) (ht : IsPrimRec t) (he : IsPrimRec e) :
    IsPrimRec (fun v => if a v < b v then t v else e v) := by
  have h := isPrimRec_ifZero (isPrimRec_binary_comp isBinaryPrimRec_sub hb ha) he ht
  refine isPrimRec_of_eq h (fun v => ?_)
  by_cases hlt : a v < b v
  · have hne : b v - a v ≠ 0 := by omega
    simp [hlt, hne]
  · have heq : b v - a v = 0 := by omega
    simp [hlt, heq]

private theorem isBinaryPrimRec_pair : IsBinaryPrimRec Nat.pair := by
  have p0 : IsPrimRec (k := 2) (fun v => v ⟨0, by decide⟩) := .proj ⟨0, by decide⟩
  have p1 : IsPrimRec (k := 2) (fun v => v ⟨1, by decide⟩) := .proj ⟨1, by decide⟩
  have h := isPrimRec_ifLt p0 p1
    (isPrimRec_binary_comp isBinaryPrimRec_add
      (isPrimRec_binary_comp isBinaryPrimRec_mul p1 p1) p0)
    (isPrimRec_binary_comp isBinaryPrimRec_add
      (isPrimRec_binary_comp isBinaryPrimRec_add
        (isPrimRec_binary_comp isBinaryPrimRec_mul p0 p0) p0) p1)
  exact isPrimRec_of_eq h (fun v => by simp [Nat.pair])

private theorem sqrt_succ_eq (y : Nat) :
    Nat.sqrt (y + 1) = if (Nat.sqrt y + 1) * (Nat.sqrt y + 1) ≤ y + 1 then Nat.sqrt y + 1 else Nat.sqrt y := by
  have hhi : y < (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := Nat.lt_succ_sqrt y
  by_cases h : (Nat.sqrt y + 1) * (Nat.sqrt y + 1) ≤ y + 1
  · rw [if_pos h]
    have hlt : y + 1 < (Nat.sqrt y + 1 + 1) * (Nat.sqrt y + 1 + 1) := by
      have hsq : (Nat.sqrt y + 1) * (Nat.sqrt y + 1) + 1 < (Nat.sqrt y + 1 + 1) * (Nat.sqrt y + 1 + 1) := by
        have h1 : (Nat.sqrt y + 1 + 1) * (Nat.sqrt y + 1 + 1) =
            (Nat.sqrt y + 1) * (Nat.sqrt y + 1) + 2 * (Nat.sqrt y + 1) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
      omega
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.2 hlt)) (Nat.le_sqrt.2 h)
  · rw [if_neg h]
    have hlt : y + 1 < (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := by omega
    have hle : Nat.sqrt y * Nat.sqrt y ≤ y + 1 := Nat.le_trans (Nat.sqrt_le y) (Nat.le_succ y)
    exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.2 hlt)) (Nat.le_sqrt.2 hle)

private theorem isUnaryPrimRec_sqrt : IsUnaryPrimRec Nat.sqrt := by
  have hstep : IsPrimRec (k := 2) (fun u =>
      if u ⟨0, by decide⟩ + 1 < (u ⟨1, by decide⟩ + 1) * (u ⟨1, by decide⟩ + 1)
      then u ⟨1, by decide⟩
      else u ⟨1, by decide⟩ + 1) :=
    isPrimRec_ifLt
      (.comp .succ (fun _ => .proj ⟨0, by decide⟩))
      (isPrimRec_binary_comp isBinaryPrimRec_mul
        (.comp .succ (fun _ => .proj ⟨1, by decide⟩))
        (.comp .succ (fun _ => .proj ⟨1, by decide⟩)))
      (.proj ⟨1, by decide⟩)
      (.comp .succ (fun _ => .proj ⟨1, by decide⟩))
  have h : IsPrimRec (k := 1) (fun v =>
      Nat.rec
        ((fun _ : Fin 0 → Nat => 0) (fun i => v ⟨i.val + 1, by omega⟩))
        (fun y ih =>
          (fun u : Fin 2 → Nat =>
            if u ⟨0, by decide⟩ + 1 < (u ⟨1, by decide⟩ + 1) * (u ⟨1, by decide⟩ + 1)
            then u ⟨1, by decide⟩
            else u ⟨1, by decide⟩ + 1)
          (fun j =>
            if _hj0 : j.val = 0 then y
            else if _hj1 : j.val = 1 then ih
            else v ⟨j.val - 1, by omega⟩))
        (v ⟨0, by omega⟩)) :=
    IsPrimRec.prec (k := 0) .zero hstep
  refine isPrimRec_of_eq h (fun v => ?_)
  dsimp only
  have aux : ∀ n : Nat,
      Nat.rec 0 (fun y ih => if y + 1 < (ih + 1) * (ih + 1) then ih else ih + 1) n = Nat.sqrt n := by
    intro n
    induction n with
    | zero => rfl
    | succ y ih =>
      show (if y + 1 < _ then _ else _) = Nat.sqrt (y + 1)
      rw [ih, sqrt_succ_eq]
      by_cases hle : (Nat.sqrt y + 1) * (Nat.sqrt y + 1) ≤ y + 1
      · have hnot : ¬ (y + 1 < (Nat.sqrt y + 1) * (Nat.sqrt y + 1)) := by omega
        simp [hle, hnot]
      · have hlt : y + 1 < (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := by omega
        simp [hle, hlt]
  simpa using aux (v ⟨0, by decide⟩)

private theorem isUnaryPrimRec_unpair_fst : IsUnaryPrimRec (fun n => n.unpair.1) := by
  have hsub : IsPrimRec (k := 1) (fun v =>
      v ⟨0, by decide⟩ - Nat.sqrt (v ⟨0, by decide⟩) * Nat.sqrt (v ⟨0, by decide⟩)) :=
    isPrimRec_binary_comp isBinaryPrimRec_sub
      (.proj ⟨0, by decide⟩)
      (isPrimRec_binary_comp isBinaryPrimRec_mul isUnaryPrimRec_sqrt isUnaryPrimRec_sqrt)
  have h := isPrimRec_ifLt hsub isUnaryPrimRec_sqrt hsub isUnaryPrimRec_sqrt
  refine isPrimRec_of_eq h (fun v => ?_)
  simp only [Nat.unpair]
  split <;> rfl

private theorem isUnaryPrimRec_unpair_snd : IsUnaryPrimRec (fun n => n.unpair.2) := by
  have hsub : IsPrimRec (k := 1) (fun v =>
      v ⟨0, by decide⟩ - Nat.sqrt (v ⟨0, by decide⟩) * Nat.sqrt (v ⟨0, by decide⟩)) :=
    isPrimRec_binary_comp isBinaryPrimRec_sub
      (.proj ⟨0, by decide⟩)
      (isPrimRec_binary_comp isBinaryPrimRec_mul isUnaryPrimRec_sqrt isUnaryPrimRec_sqrt)
  have h := isPrimRec_ifLt hsub isUnaryPrimRec_sqrt isUnaryPrimRec_sqrt
    (isPrimRec_binary_comp isBinaryPrimRec_sub hsub isUnaryPrimRec_sqrt)
  refine isPrimRec_of_eq h (fun v => ?_)
  simp only [Nat.unpair]
  split <;> rfl

private theorem natPrimrec_to_isUnaryPrimRec {f : Nat → Nat} (hf : Nat.Primrec f) :
    IsUnaryPrimRec f := by
  induction hf with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact isUnaryPrimRec_unpair_fst
  | right => exact isUnaryPrimRec_unpair_snd
  | pair _ _ ihf ihg =>
    exact isPrimRec_binary_comp isBinaryPrimRec_pair ihf ihg
  | comp _ _ ihf ihg =>
    exact isPrimRec_unary_comp ihf ihg
  | @prec f g _ _ ihf ihg =>
    have hrec : IsPrimRec (k := 2) (fun v =>
        Nat.rec
          (f (v ⟨1, by omega⟩))
          (fun y ih => g (Nat.pair (v ⟨1, by omega⟩) (Nat.pair y ih)))
          (v ⟨0, by omega⟩)) := by
      have hstep : IsPrimRec (k := 3) (fun u =>
          g (Nat.pair (u ⟨2, by decide⟩) (Nat.pair (u ⟨0, by decide⟩) (u ⟨1, by decide⟩)))) :=
        isPrimRec_unary_comp ihg
          (isPrimRec_binary_comp isBinaryPrimRec_pair (.proj ⟨2, by decide⟩)
            (isPrimRec_binary_comp isBinaryPrimRec_pair (.proj ⟨0, by decide⟩) (.proj ⟨1, by decide⟩)))
      have hp := IsPrimRec.prec (k := 1) ihf hstep
      exact isPrimRec_of_eq hp (fun v => by dsimp only; rfl)
    have hcomp : IsPrimRec (k := 1) (fun v =>
        (fun w : Fin 2 → Nat =>
          Nat.rec (f (w ⟨1, by omega⟩))
            (fun y ih => g (Nat.pair (w ⟨1, by omega⟩) (Nat.pair y ih)))
            (w ⟨0, by omega⟩))
        (fun j => if j.val = 0 then (v ⟨0, by decide⟩).unpair.2 else (v ⟨0, by decide⟩).unpair.1)) :=
      .comp (hs := fun j v => if j.val = 0 then (v ⟨0, by decide⟩).unpair.2 else (v ⟨0, by decide⟩).unpair.1)
        hrec (fun j => by
        match j with
        | ⟨0, _⟩ => simpa [IsUnaryPrimRec] using isUnaryPrimRec_unpair_snd
        | ⟨1, _⟩ => simpa [IsUnaryPrimRec] using isUnaryPrimRec_unpair_fst)
    exact isPrimRec_of_eq hcomp (fun v => by simp [Nat.unpaired])

private theorem mathlibPrimrec_to_isUnary {f : Nat → Nat} (hf : Primrec f) :
    IsUnaryPrimRec f :=
  natPrimrec_to_isUnaryPrimRec (Primrec.nat_iff.1 hf)

private theorem mathlibPrimrec2_to_isBinary {h : Nat → Nat → Nat} (hh : Primrec₂ h) :
    IsBinaryPrimRec h := by
  have hu : IsUnaryPrimRec (fun p => h p.unpair.1 p.unpair.2) :=
    mathlibPrimrec_to_isUnary
      (hh.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  have hb := isPrimRec_unary_comp hu isBinaryPrimRec_pair
  exact isPrimRec_of_eq hb (fun v => by simp)

private theorem primrec2_nat_pair : Primrec₂ Nat.pair :=
  Primrec.nat_iff.2 (Nat.Primrec.pair Nat.Primrec.left Nat.Primrec.right)

private theorem primrec2_nat_pow : Primrec₂ (fun a b : Nat => a ^ b) :=
  Primrec.nat_iff.2 Nat.Primrec.pow

private theorem primrec2_nat_max : Primrec₂ (Nat.max : Nat → Nat → Nat) :=
  (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).of_eq (fun p => by
    change (if p.1 ≤ p.2 then p.2 else p.1) = Nat.max p.1 p.2
    rfl)

/-! ## Section 2: Exact bijections `Index ≃ Nat`, `Ty ≃ Nat`, `VarName ≃ Nat`, `Var ≃ Nat`, `Term ≃ Nat` -/

private def natOfIdx : Index → Nat
  | [] => 0
  | false :: k => 2 * natOfIdx k + 1
  | true :: k => 2 * natOfIdx k + 2

private def idxOfNat : Nat → Index
  | 0 => []
  | n + 1 => (n % 2 == 1) :: idxOfNat (n / 2)

private theorem idxOfNat_natOfIdx (k : Index) : idxOfNat (natOfIdx k) = k := by
  induction k with
  | nil => simp [natOfIdx, idxOfNat]
  | cons b k ih =>
    cases b
    · simp only [natOfIdx, idxOfNat]
      have hmod : (2 * natOfIdx k) % 2 = 0 := by omega
      have hdiv : (2 * natOfIdx k) / 2 = natOfIdx k := by omega
      simp [hmod, hdiv, ih]
    · simp only [natOfIdx, idxOfNat]
      have hmod : (2 * natOfIdx k + 1) % 2 = 1 := by omega
      have hdiv : (2 * natOfIdx k + 1) / 2 = natOfIdx k := by omega
      simp [hmod, hdiv, ih]

private theorem natOfIdx_idxOfNat (n : Nat) : natOfIdx (idxOfNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [idxOfNat, natOfIdx]
    | succ m =>
      simp only [idxOfNat]
      have hih := ih (m / 2) (by omega)
      by_cases hmod : m % 2 = 1
      · simp [hmod, natOfIdx, hih]; omega
      · have hm0 : m % 2 = 0 := by omega
        simp [hm0, natOfIdx, hih]; omega

private def natOfTy : Ty → Nat
  | .base => 0
  | .arr ρ σ => Nat.pair (natOfTy ρ) (natOfTy σ) + 1

private def tyOfNat (n : Nat) : Ty :=
  match n with
  | 0 => .base
  | m + 1 =>
    have _ : m.unpair.1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
    have _ : m.unpair.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    .arr (tyOfNat m.unpair.1) (tyOfNat m.unpair.2)

private theorem tyOfNat_natOfTy (ρ : Ty) : tyOfNat (natOfTy ρ) = ρ := by
  induction ρ with
  | base => simp [natOfTy, tyOfNat]
  | arr ρ σ ihρ ihσ =>
    simp [natOfTy, tyOfNat, Nat.unpair_pair, ihρ, ihσ]

private theorem natOfTy_tyOfNat (n : Nat) : natOfTy (tyOfNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [tyOfNat, natOfTy]
    | succ m =>
      unfold tyOfNat
      simp only [natOfTy]
      rw [ih m.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le m)),
          ih m.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le m)),
          Nat.pair_unpair]

private def natOfVarName : VarName → Nat
  | .indexed k => 2 * natOfIdx k
  | .named n => 2 * n + 1

private def varNameOfNat (n : Nat) : VarName :=
  if n % 2 = 0 then .indexed (idxOfNat (n / 2)) else .named (n / 2)

private theorem varNameOfNat_natOfVarName (v : VarName) : varNameOfNat (natOfVarName v) = v := by
  cases v with
  | indexed k =>
    simp [natOfVarName, varNameOfNat, idxOfNat_natOfIdx]
  | named n =>
    simp only [natOfVarName, varNameOfNat]
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [hmod, hdiv]

private theorem natOfVarName_varNameOfNat (n : Nat) : natOfVarName (varNameOfNat n) = n := by
  simp only [varNameOfNat]
  split
  · simp [natOfVarName, natOfIdx_idxOfNat]; omega
  · simp [natOfVarName]; omega

private def natOfVar (v : Var) : Nat :=
  Nat.pair (natOfVarName v.name) (natOfTy v.ty)

private def varOfNat (n : Nat) : Var :=
  ⟨varNameOfNat n.unpair.1, tyOfNat n.unpair.2⟩

private theorem varOfNat_natOfVar (v : Var) : varOfNat (natOfVar v) = v := by
  cases v
  simp [natOfVar, varOfNat, Nat.unpair_pair, varNameOfNat_natOfVarName, tyOfNat_natOfTy]

private theorem natOfVar_varOfNat (n : Nat) : natOfVar (varOfNat n) = n := by
  simp [natOfVar, varOfNat, natOfVarName_varNameOfNat, natOfTy_tyOfNat, Nat.pair_unpair]

private def natOfTerm : Term → Nat
  | .var v => 3 * natOfVar v
  | .app r s => 3 * Nat.pair (natOfTerm r) (natOfTerm s) + 1
  | .lam v r => 3 * Nat.pair (natOfVar v) (natOfTerm r) + 2

private def termOfNat (n : Nat) : Term :=
  if h0 : n % 3 = 0 then
    .var (varOfNat (n / 3))
  else if h1 : n % 3 = 1 then
    have _ : (n / 3).unpair.1 < n := by
      have := Nat.unpair_left_le (n / 3); omega
    have _ : (n / 3).unpair.2 < n := by
      have := Nat.unpair_right_le (n / 3); omega
    .app (termOfNat (n / 3).unpair.1) (termOfNat (n / 3).unpair.2)
  else
    have _ : (n / 3).unpair.2 < n := by
      have := Nat.unpair_right_le (n / 3); omega
    .lam (varOfNat (n / 3).unpair.1) (termOfNat (n / 3).unpair.2)

private theorem termOfNat_natOfTerm (r : Term) : termOfNat (natOfTerm r) = r := by
  induction r with
  | var v =>
    unfold termOfNat
    simp [natOfTerm, varOfNat_natOfVar]
  | app r s ihr ihs =>
    unfold termOfNat
    have hm : (3 * Nat.pair (natOfTerm r) (natOfTerm s) + 1) % 3 = 1 := by omega
    have hd : (3 * Nat.pair (natOfTerm r) (natOfTerm s) + 1) / 3 = Nat.pair (natOfTerm r) (natOfTerm s) := by omega
    simp [natOfTerm, hm, hd, Nat.unpair_pair, ihr, ihs]
  | lam v r ihr =>
    unfold termOfNat
    have hm : (3 * Nat.pair (natOfVar v) (natOfTerm r) + 2) % 3 = 2 := by omega
    have hd : (3 * Nat.pair (natOfVar v) (natOfTerm r) + 2) / 3 = Nat.pair (natOfVar v) (natOfTerm r) := by omega
    simp [natOfTerm, hm, hd, Nat.unpair_pair, varOfNat_natOfVar, ihr]

private theorem natOfTerm_termOfNat (n : Nat) : natOfTerm (termOfNat n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold termOfNat
    split_ifs with h0 h1
    · simp [natOfTerm, natOfVar_varOfNat]; omega
    · simp only [natOfTerm]
      have hlt1 : (n / 3).unpair.1 < n := by have := Nat.unpair_left_le (n / 3); omega
      have hlt2 : (n / 3).unpair.2 < n := by have := Nat.unpair_right_le (n / 3); omega
      rw [ih _ hlt1, ih _ hlt2, Nat.pair_unpair]
      omega
    · simp only [natOfTerm]
      have hlt2 : (n / 3).unpair.2 < n := by have := Nat.unpair_right_le (n / 3); omega
      rw [natOfVar_varOfNat, ih _ hlt2, Nat.pair_unpair]
      omega

private theorem add_le_nat_pair (a b : Nat) : a + b ≤ Nat.pair a b := by
  simp only [Nat.pair]
  split_ifs with h
  · have hb : 1 ≤ b := by omega
    have hsq : b ≤ b * b := Nat.le_mul_self b
    omega
  · have hsq : a ≤ a * a := Nat.le_mul_self a
    omega

private theorem rawSize_le_two_natOfTerm_succ (r : Term) : rawSize r ≤ 2 * natOfTerm r + 1 := by
  induction r with
  | var _ => simp [rawSize]
  | app r s ihr ihs =>
    simp only [rawSize, natOfTerm]
    have hp := add_le_nat_pair (natOfTerm r) (natOfTerm s)
    omega
  | lam v r ihr =>
    simp only [rawSize, natOfTerm]
    have hp := add_le_nat_pair (natOfVar v) (natOfTerm r)
    omega

/-! ## Section 3: Primitive recursiveness of the 7 operations -/

private theorem primrec_natOfIdx_list : Primrec natOfIdx := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × Nat) =>
      if p.1 = true then 2 * p.2 + 2 else 2 * p.2 + 1) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))
  have h : Primrec (fun l : List Bool => l.foldr (fun b acc => if b = true then 2 * acc + 2 else 2 * acc + 1) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
  refine h.of_eq (fun l => ?_)
  induction l with
  | nil => rfl
  | cons b k ih => cases b <;> simp [natOfIdx, ih]

private theorem primrec_idxOfNat_list : Primrec idxOfNat := by
  let tab : Nat → List (List Bool) :=
    Nat.rec [[]] (fun m acc => acc ++ [((m % 2 == 1) :: (acc[m / 2]?.getD []))])
  have htab : Primrec tab :=
    Primrec.nat_rec₁ [[]]
      (Primrec.list_append.comp Primrec.snd
        (Primrec.list_cons.comp
          (Primrec.list_cons.comp
            (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1))
            (Primrec.option_getD.comp
              (Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)))
              (Primrec.const [])))
          (Primrec.const [])))
  have hlen : ∀ n, (tab n).length = n + 1 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => simp [tab, ih]
  have hget : ∀ n i, i ≤ n → (tab n)[i]? = some (idxOfNat i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i = 0 := by omega
      subst this; simp [tab, idxOfNat]
    | succ m ih =>
      intro i hi
      by_cases hle : i ≤ m
      · simp only [tab]
        rw [List.getElem?_append_left (by rw [hlen]; omega)]
        exact ih i hle
      · have him : i = m + 1 := by omega
        subst him
        simp only [tab]
        rw [List.getElem?_append_right (by rw [hlen])]
        rw [hlen]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        rw [ih (m / 2) (by omega)]
        simp [idxOfNat]
  have hout : Primrec (fun n : Nat => ((tab n)[n]?).getD []) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp htab Primrec.id) (Primrec.const [])
  exact hout.of_eq (fun n => by rw [hget n n (Nat.le_refl _)]; rfl)

private theorem append_prim_aux :
    IsBinaryPrimRec (fun n m => natOfIdx (appendIdx (idxOfNat n) (idxOfNat m))) := by
  apply mathlibPrimrec2_to_isBinary
  exact primrec_natOfIdx_list.comp
    (Primrec.list_append.comp (primrec_idxOfNat_list.comp Primrec.fst) (primrec_idxOfNat_list.comp Primrec.snd))

private theorem mvar_prim_aux (ρ : Ty) :
    IsUnaryPrimRec (fun n => natOfTerm (.var (indexedVar ρ (idxOfNat n)))) := by
  apply mathlibPrimrec_to_isUnary
  have h : Primrec (fun n : Nat => 3 * Nat.pair (2 * n) (natOfTy ρ)) :=
    Primrec.nat_mul.comp (Primrec.const 3)
      (primrec2_nat_pair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const (natOfTy ρ)))
  exact h.of_eq (fun n => by simp [natOfTerm, natOfVar, indexedVar, natOfVarName, natOfIdx_idxOfNat])

private theorem app_prim_aux :
    IsBinaryPrimRec (fun n m => natOfTerm (.app (termOfNat n) (termOfNat m))) := by
  apply mathlibPrimrec2_to_isBinary
  have h : Primrec₂ (fun n m : Nat => 3 * Nat.pair n m + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec2_nat_pair.comp Primrec.fst Primrec.snd))
      (Primrec.const 1)
  exact h.of_eq (fun n m => by simp [natOfTerm, natOfTerm_termOfNat])

private theorem abst_prim_aux (ρ : Ty) :
    IsBinaryPrimRec (fun n m => natOfTerm (.lam (indexedVar ρ (idxOfNat n)) (termOfNat m))) := by
  apply mathlibPrimrec2_to_isBinary
  have h : Primrec₂ (fun n m : Nat => 3 * Nat.pair (Nat.pair (2 * n) (natOfTy ρ)) m + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 3)
        (primrec2_nat_pair.comp
          (primrec2_nat_pair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const (natOfTy ρ)))
          Primrec.snd))
      (Primrec.const 2)
  exact h.of_eq (fun n m => by
    simp [natOfTerm, natOfVar, indexedVar, natOfVarName, natOfIdx_idxOfNat, natOfTerm_termOfNat])

/-! ### `indext_prim`: computing `canonicalFreshIndex` primitively recursively -/

private def varIdxLen (v : Var) : Nat :=
  match v.name with
  | .indexed l => l.length
  | .named _ => 0

private def termMaxIdxLen : Term → Nat
  | .var v => varIdxLen v
  | .app r s => Nat.max (termMaxIdxLen r) (termMaxIdxLen s)
  | .lam v r => Nat.max (varIdxLen v) (termMaxIdxLen r)

private theorem maxIdxLength_append (l₁ l₂ : List Index) :
    maxIdxLength (l₁ ++ l₂) = Nat.max (maxIdxLength l₁) (maxIdxLength l₂) := by
  induction l₁ with
  | nil => simp [maxIdxLength]
  | cons a t ih => simp [maxIdxLength, ih, Nat.max_assoc]

private theorem termMaxIdxLen_eq (r : Term) :
    termMaxIdxLen r = maxIdxLength (allIndices r) := by
  induction r with
  | var v =>
    rcases v with ⟨vn, vt⟩
    cases vn <;> simp [termMaxIdxLen, varIdxLen, allIndices, allVars, maxIdxLength]
  | app r s ihr ihs =>
    simp [termMaxIdxLen, allIndices, allVars, List.filterMap_append, maxIdxLength_append, ihr, ihs]
  | lam v r ihr =>
    rcases v with ⟨vn, vt⟩
    cases vn <;> simp [termMaxIdxLen, varIdxLen, allIndices, allVars, maxIdxLength, ihr]

private theorem natOfIdx_replicate_false (len : Nat) :
    natOfIdx (List.replicate len false) = 2 ^ len - 1 := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, natOfIdx, ih]
    have hge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

private theorem primrec_idxLenOfNat : Primrec (fun n : Nat => (idxOfNat n).length) :=
  Primrec.list_length.comp primrec_idxOfNat_list

private theorem primrec_varIdxLenOfNat : Primrec (fun n : Nat => varIdxLen (varOfNat n)) := by
  have h : Primrec (fun n : Nat =>
      if n.unpair.1 % 2 = 0 then (idxOfNat (n.unpair.1 / 2)).length else 0) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2)) (Primrec.const 0))
      (primrec_idxLenOfNat.comp (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2)))
      (Primrec.const 0)
  refine h.of_eq (fun n => ?_)
  simp only [varOfNat, varNameOfNat, varIdxLen]
  split <;> rfl

private theorem primrec_termMaxIdxLenOfNat : Primrec (fun n : Nat => termMaxIdxLen (termOfNat n)) := by
  let stepFn : Nat → List Nat → Nat := fun m acc =>
    let k := m + 1
    if k % 3 = 0 then varIdxLen (varOfNat (k / 3))
    else if k % 3 = 1 then
      Nat.max ((acc[(k / 3).unpair.1]?).getD 0) ((acc[(k / 3).unpair.2]?).getD 0)
    else
      Nat.max (varIdxLen (varOfNat (k / 3).unpair.1)) ((acc[(k / 3).unpair.2]?).getD 0)
  have hstep : Primrec₂ stepFn := by
    have hk : Primrec (fun p : Nat × List Nat => p.1 + 1) := Primrec.succ.comp Primrec.fst
    have hk3 : Primrec (fun p : Nat × List Nat => (p.1 + 1) / 3) :=
      Primrec.nat_div.comp hk (Primrec.const 3)
    have hget1 : Primrec (fun p : Nat × List Nat => (p.2[((p.1 + 1) / 3).unpair.1]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hk3)))
        (Primrec.const 0)
    have hget2 : Primrec (fun p : Nat × List Nat => (p.2[((p.1 + 1) / 3).unpair.2]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hk3)))
        (Primrec.const 0)
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 3)) (Primrec.const 0))
      (primrec_varIdxLenOfNat.comp hk3)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 3)) (Primrec.const 1))
        (primrec2_nat_max.comp hget1 hget2)
        (primrec2_nat_max.comp (primrec_varIdxLenOfNat.comp (Primrec.fst.comp (Primrec.unpair.comp hk3))) hget2))
  let tab : Nat → List Nat :=
    Nat.rec [varIdxLen (varOfNat 0)] (fun m acc => acc ++ [stepFn m acc])
  have htab : Primrec tab :=
    Primrec.nat_rec₁ [varIdxLen (varOfNat 0)]
      (Primrec.list_append.comp Primrec.snd
        (Primrec.list_cons.comp (hstep.comp Primrec.fst Primrec.snd) (Primrec.const [])))
  have hlen : ∀ n, (tab n).length = n + 1 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => simp [tab, ih]
  have hget : ∀ n i, i ≤ n → (tab n)[i]? = some (termMaxIdxLen (termOfNat i)) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : i = 0 := by omega
      subst this
      simp [tab, termOfNat, termMaxIdxLen]
    | succ m ih =>
      intro i hi
      by_cases hle : i ≤ m
      · simp only [tab]
        rw [List.getElem?_append_left (by rw [hlen]; omega)]
        exact ih i hle
      · have him : i = m + 1 := by omega
        subst him
        simp only [tab]
        rw [List.getElem?_append_right (by rw [hlen])]
        rw [hlen]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        dsimp only [stepFn]
        unfold termOfNat
        split_ifs with h0 h1
        · rfl
        · have hlt1 : ((m + 1) / 3).unpair.1 ≤ m := by have := Nat.unpair_left_le ((m + 1) / 3); omega
          have hlt2 : ((m + 1) / 3).unpair.2 ≤ m := by have := Nat.unpair_right_le ((m + 1) / 3); omega
          rw [ih _ hlt1, ih _ hlt2]
          rfl
        · have hlt2 : ((m + 1) / 3).unpair.2 ≤ m := by have := Nat.unpair_right_le ((m + 1) / 3); omega
          rw [ih _ hlt2]
          rfl
  have hout : Primrec (fun n => ((tab n)[n]?).getD 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp htab Primrec.id) (Primrec.const 0)
  exact hout.of_eq (fun n => by rw [hget n n (Nat.le_refl _)]; rfl)

private def indextFn (n m : Nat) : Nat :=
  2 ^ (Nat.max (termMaxIdxLen (termOfNat n)) (termMaxIdxLen (termOfNat m)) + 1) - 1

private theorem indext_prim_aux :
    ∃ indext : Nat → Nat → Nat,
      IsBinaryPrimRec indext ∧
      ∀ r : Term,
        let n := natOfTerm (EMB r epsIdx)
        let m := natOfTerm (EMB r zeroIdx)
        EXTRACT (EMB r) = EMB r (idxOfNat (indext n m)) := by
  refine ⟨indextFn, ?_, ?_⟩
  · apply mathlibPrimrec2_to_isBinary
    have hlen : Primrec₂ (fun n m => Nat.max (termMaxIdxLen (termOfNat n)) (termMaxIdxLen (termOfNat m)) + 1) :=
      Primrec.succ.comp (primrec2_nat_max.comp
        (primrec_termMaxIdxLenOfNat.comp Primrec.fst)
        (primrec_termMaxIdxLenOfNat.comp Primrec.snd))
    exact Primrec.nat_sub.comp (primrec2_nat_pow.comp (Primrec.const 2) hlen) (Primrec.const 1)
  · intro r
    simp only [EXTRACT, canonicalFreshIndex, indextFn, termOfNat_natOfTerm, termMaxIdxLen_eq]
    rw [← natOfIdx_replicate_false, idxOfNat_natOfIdx]

/-! ### `alpha_prim`: computing `EMB` via a first-order stack evaluator -/

private def alphaGo (k : Index) (scope : List (Var × Index)) (p : Index) : Term → Term
  | .var v =>
      match binderPath v scope with
      | none => .var v
      | some q => .var (indexedVar v.ty (k ++ q))
  | .app r s => .app (alphaGo k scope (p ++ zeroIdx) r) (alphaGo k scope (p ++ oneIdx) s)
  | .lam x r => .lam (indexedVar x.ty (k ++ p)) (alphaGo k ((x, p) :: scope) (p ++ zeroIdx) r)

private theorem alphaGo_eq (k : Index) (scope : List (Var × Index)) (p : Index) (r : Term) :
    alphaGo k scope p r = nameBindings k p (abstractBindings scope p r) := by
  induction r generalizing scope p with
  | var v =>
    simp only [alphaGo, abstractBindings]
    cases binderPath v scope <;> rfl
  | app r s ihr ihs =>
    simp only [alphaGo, abstractBindings, nameBindings, ihr, ihs]
  | lam x r ihr =>
    simp only [alphaGo, abstractBindings, nameBindings, ihr]

/-! Tag-encoded stack commands: `StackCmd := Nat × List (Nat × Nat) × Nat × Nat`
- `tag = 0`: `mkApp`
- `tag = 1`: `mkLam vCode` (`vCode = cmd.2.2.1`)
- `tag = 2`: `eval sc pCode rCode` (`sc = cmd.2.1, pCode = cmd.2.2.1, rCode = cmd.2.2.2`) -/

private abbrev StackCmd := Nat × List (Nat × Nat) × Nat × Nat
private abbrev StackState := List StackCmd × List Nat

private def cmdMkApp : StackCmd := (0, [], 0, 0)
private def cmdMkLam (vCode : Nat) : StackCmd := (1, [], vCode, 0)
private def cmdEval (sc : List (Nat × Nat)) (pCode rCode : Nat) : StackCmd := (2, sc, pCode, rCode)

private def lookupScopeNat (vCode : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (xCode, qCode) :: tl => if vCode = xCode then some qCode else lookupScopeNat vCode tl

private theorem lookupScopeNat_eq (v : Var) (sc : List (Var × Index)) :
    lookupScopeNat (natOfVar v) (sc.map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) =
      (binderPath v sc).map natOfIdx := by
  induction sc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, q⟩
    simp only [List.map_cons, lookupScopeNat, binderPath]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hne : natOfVar v ≠ natOfVar x := fun h => hvx (by
        have := congrArg varOfNat h; simpa [varOfNat_natOfVar] using this)
      simp [hvx, hne, ih]

private def appendCode (a b : Nat) : Nat :=
  natOfIdx (appendIdx (idxOfNat a) (idxOfNat b))

private theorem primrec2_appendCode : Primrec₂ appendCode :=
  primrec_natOfIdx_list.comp
    (Primrec.list_append.comp (primrec_idxOfNat_list.comp Primrec.fst) (primrec_idxOfNat_list.comp Primrec.snd))

private def stackStep (kCode : Nat) (st : StackState) : StackState :=
  let cmds := st.1
  let vs := st.2
  match cmds.head? with
  | none => st
  | some c =>
    let cs := cmds.tail
    let tag := c.1
    if tag = 0 then
      let uCode := vs.head?.getD 0
      let tCode := vs.tail.head?.getD 0
      (cs, (3 * Nat.pair tCode uCode + 1) :: vs.tail.tail)
    else if tag = 1 then
      let vCode := c.2.2.1
      let bCode := vs.head?.getD 0
      (cs, (3 * Nat.pair vCode bCode + 2) :: vs.tail)
    else
      let sc := c.2.1
      let pCode := c.2.2.1
      let rCode := c.2.2.2
      if rCode % 3 = 0 then
        let vCode := rCode / 3
        let outCode := match lookupScopeNat vCode sc with
          | none => 3 * vCode
          | some qCode => 3 * Nat.pair (2 * appendCode kCode qCode) vCode.unpair.2
        (cs, outCode :: vs)
      else if rCode % 3 = 1 then
        let tCode := (rCode / 3).unpair.1
        let uCode := (rCode / 3).unpair.2
        let p0 := appendCode pCode (natOfIdx zeroIdx)
        let p1 := appendCode pCode (natOfIdx oneIdx)
        (cmdEval sc p0 tCode :: cmdEval sc p1 uCode :: cmdMkApp :: cs, vs)
      else
        let xCode := (rCode / 3).unpair.1
        let bCode := (rCode / 3).unpair.2
        let p0 := appendCode pCode (natOfIdx zeroIdx)
        let xNewCode := Nat.pair (2 * appendCode kCode pCode) xCode.unpair.2
        (cmdEval ((xCode, pCode) :: sc) p0 bCode :: cmdMkLam xNewCode :: cs, vs)

private def stepsOf : Term → Nat
  | .var _ => 1
  | .app r s => 1 + stepsOf r + stepsOf s + 1
  | .lam _ r => 1 + stepsOf r + 1

private theorem stepsOf_le (r : Term) : stepsOf r ≤ 2 * rawSize r := by
  induction r with
  | var _ => simp [stepsOf, rawSize]
  | app r s ihr ihs => simp [stepsOf, rawSize]; omega
  | lam _ r ihr => simp [stepsOf, rawSize]; omega

private theorem stackStep_iter_nil (kCode : Nat) (n : Nat) (vs : List Nat) :
    (stackStep kCode)^[n] ([], vs) = ([], vs) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private theorem stackStep_correct (k : Index) (r : Term) :
    ∀ (sc : List (Var × Index)) (p : Index) (cs : List StackCmd) (vs : List Nat),
      (stackStep (natOfIdx k))^[stepsOf r]
        (cmdEval (sc.map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) (natOfIdx p) (natOfTerm r) :: cs, vs) =
      (cs, natOfTerm (alphaGo k sc p r) :: vs) := by
  induction r with
  | var v =>
    intro sc p cs vs
    simp only [stepsOf, Function.iterate_one, stackStep, cmdEval, natOfTerm, List.head?_cons, List.tail_cons]
    have hmod : (3 * natOfVar v) % 3 = 0 := by omega
    have hdiv : (3 * natOfVar v) / 3 = natOfVar v := by omega
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, hmod, hdiv, lookupScopeNat_eq]
    cases hbp : binderPath v sc with
    | none => simp [alphaGo, hbp, natOfTerm]
    | some q =>
      simp only [Option.map_some, alphaGo, hbp, natOfTerm, natOfVar, indexedVar, natOfVarName,
        Nat.unpair_pair, appendCode, idxOfNat_natOfIdx, appendIdx]
  | app r s ihr ihs =>
    intro sc p cs vs
    have hsplit : stepsOf (.app r s) = 1 + (stepsOf s + (stepsOf r + 1)) := by simp [stepsOf]; omega
    rw [hsplit]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    simp only [Function.iterate_one]
    have h1 : stackStep (natOfIdx k)
        (cmdEval (sc.map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) (natOfIdx p) (natOfTerm (.app r s)) :: cs, vs) =
      (cmdEval (sc.map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) (natOfIdx (p ++ zeroIdx)) (natOfTerm r) ::
       cmdEval (sc.map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) (natOfIdx (p ++ oneIdx)) (natOfTerm s) ::
       cmdMkApp :: cs, vs) := by
      simp only [stackStep, cmdEval, cmdMkApp, natOfTerm, List.head?_cons, List.tail_cons]
      have hm : (3 * Nat.pair (natOfTerm r) (natOfTerm s) + 1) % 3 = 1 := by omega
      have hd : (3 * Nat.pair (natOfTerm r) (natOfTerm s) + 1) / 3 = Nat.pair (natOfTerm r) (natOfTerm s) := by omega
      simp [hm, hd, Nat.unpair_pair, appendCode, idxOfNat_natOfIdx, appendIdx]
    rw [h1, ihr, ihs]
    simp [stackStep, cmdMkApp, alphaGo, natOfTerm]
  | lam x r ihr =>
    intro sc p cs vs
    have hsplit : stepsOf (.lam x r) = 1 + (stepsOf r + 1) := by simp [stepsOf]; omega
    rw [hsplit]
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    simp only [Function.iterate_one]
    have h1 : stackStep (natOfIdx k)
        (cmdEval (sc.map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) (natOfIdx p) (natOfTerm (.lam x r)) :: cs, vs) =
      (cmdEval (((x, p) :: sc).map (fun vp => (natOfVar vp.1, natOfIdx vp.2))) (natOfIdx (p ++ zeroIdx)) (natOfTerm r) ::
       cmdMkLam (natOfVar (indexedVar x.ty (k ++ p))) :: cs, vs) := by
      simp only [stackStep, cmdEval, cmdMkLam, natOfTerm, List.head?_cons, List.tail_cons]
      have hm : (3 * Nat.pair (natOfVar x) (natOfTerm r) + 2) % 3 = 2 := by omega
      have hd : (3 * Nat.pair (natOfVar x) (natOfTerm r) + 2) / 3 = Nat.pair (natOfVar x) (natOfTerm r) := by omega
      rw [hm, hd, Nat.unpair_pair]
      simp [appendCode, idxOfNat_natOfIdx, appendIdx, natOfVar, indexedVar, natOfVarName]
    rw [h1, ihr]
    simp [stackStep, cmdMkLam, alphaGo, natOfTerm]

private theorem primrec2_lookupScopeNat : Primrec₂ lookupScopeNat := by
  have hstep : Primrec₂ (fun (a : Nat × List (Nat × Nat)) (p : (Nat × Nat) × Option Nat) =>
      if a.1 = p.1.1 then some p.1.2 else p.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have h : Primrec₂ (fun (vCode : Nat) (sc : List (Nat × Nat)) =>
      sc.foldr (fun (p : Nat × Nat) (acc : Option Nat) => if vCode = p.1 then some p.2 else acc) none) :=
    Primrec.list_foldr Primrec.snd (Primrec.const none) hstep
  refine h.of_eq (fun vCode sc => ?_)
  induction sc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, q⟩
    simp only [List.foldr_cons, lookupScopeNat, ih]

private theorem primrec2_stackStep : Primrec₂ stackStep := by
  let Q := (Nat × StackState) × StackCmd
  have hkCode : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hcs : Primrec (fun q : Q => q.1.2.1.tail) :=
    Primrec.list_tail.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hvs : Primrec (fun q : Q => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htag : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hsc : Primrec (fun q : Q => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpCode : Primrec (fun q : Q => q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrCode : Primrec (fun q : Q => q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hr3 : Primrec (fun q : Q => q.2.2.2.2 / 3) := Primrec.nat_div.comp hrCode (Primrec.const 3)
  have hr3_1 : Primrec (fun q : Q => (q.2.2.2.2 / 3).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hr3)
  have hr3_2 : Primrec (fun q : Q => (q.2.2.2.2 / 3).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hr3)
  have hp0 : Primrec (fun q : Q => appendCode q.2.2.2.1 (natOfIdx zeroIdx)) :=
    primrec2_appendCode.comp hpCode (Primrec.const (natOfIdx zeroIdx))
  have hp1 : Primrec (fun q : Q => appendCode q.2.2.2.1 (natOfIdx oneIdx)) :=
    primrec2_appendCode.comp hpCode (Primrec.const (natOfIdx oneIdx))
  have hvsHead : Primrec (fun q : Q => q.1.2.2.head?.getD 0) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp hvs) (Primrec.const 0)
  have hvsTail : Primrec (fun q : Q => q.1.2.2.tail) := Primrec.list_tail.comp hvs
  have hvsTailHead : Primrec (fun q : Q => q.1.2.2.tail.head?.getD 0) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp hvsTail) (Primrec.const 0)
  have hvsTail2 : Primrec (fun q : Q => q.1.2.2.tail.tail) := Primrec.list_tail.comp hvsTail
  have htag0 : Primrec (fun q : Q =>
      (q.1.2.1.tail, (3 * Nat.pair (q.1.2.2.tail.head?.getD 0) (q.1.2.2.head?.getD 0) + 1) :: q.1.2.2.tail.tail)) :=
    Primrec.pair hcs
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) (primrec2_nat_pair.comp hvsTailHead hvsHead)) (Primrec.const 1))
        hvsTail2)
  have htag1 : Primrec (fun q : Q =>
      (q.1.2.1.tail, (3 * Nat.pair q.2.2.2.1 (q.1.2.2.head?.getD 0) + 2) :: q.1.2.2.tail)) :=
    Primrec.pair hcs
      (Primrec.list_cons.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) (primrec2_nat_pair.comp hpCode hvsHead)) (Primrec.const 2))
        hvsTail)
  have hbr0_some : Primrec₂ (fun (q : Q) (qCode : Nat) =>
      3 * Nat.pair (2 * appendCode q.1.1 qCode) (q.2.2.2.2 / 3).unpair.2) :=
    Primrec.nat_mul.comp (Primrec.const 3)
      (primrec2_nat_pair.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec2_appendCode.comp (hkCode.comp Primrec.fst) Primrec.snd))
        (hr3_2.comp Primrec.fst))
  have hbr0 : Primrec (fun q : Q =>
      let vCode := q.2.2.2.2 / 3
      let outCode := match lookupScopeNat vCode q.2.2.1 with
        | none => 3 * vCode
        | some qCode => 3 * Nat.pair (2 * appendCode q.1.1 qCode) vCode.unpair.2
      (q.1.2.1.tail, outCode :: q.1.2.2)) :=
    (Primrec.pair hcs
      (Primrec.list_cons.comp
        (Primrec.option_casesOn (primrec2_lookupScopeNat.comp hr3 hsc)
          (Primrec.nat_mul.comp (Primrec.const 3) hr3)
          hbr0_some)
        hvs)).of_eq (fun q => by dsimp only; cases lookupScopeNat (q.2.2.2.2 / 3) q.2.2.1 <;> rfl)
  have hbr1 : Primrec (fun q : Q =>
      (cmdEval q.2.2.1 (appendCode q.2.2.2.1 (natOfIdx zeroIdx)) (q.2.2.2.2 / 3).unpair.1 ::
       cmdEval q.2.2.1 (appendCode q.2.2.2.1 (natOfIdx oneIdx)) (q.2.2.2.2 / 3).unpair.2 ::
       cmdMkApp :: q.1.2.1.tail, q.1.2.2)) :=
    Primrec.pair
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 2) (Primrec.pair hsc (Primrec.pair hp0 hr3_1)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 2) (Primrec.pair hsc (Primrec.pair hp1 hr3_2)))
          (Primrec.list_cons.comp (Primrec.const cmdMkApp) hcs)))
      hvs
  have hbr2 : Primrec (fun q : Q =>
      let xCode := (q.2.2.2.2 / 3).unpair.1
      let bCode := (q.2.2.2.2 / 3).unpair.2
      let xNewCode := Nat.pair (2 * appendCode q.1.1 q.2.2.2.1) xCode.unpair.2
      (cmdEval ((xCode, q.2.2.2.1) :: q.2.2.1) (appendCode q.2.2.2.1 (natOfIdx zeroIdx)) bCode ::
       cmdMkLam xNewCode :: q.1.2.1.tail, q.1.2.2)) :=
    Primrec.pair
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 2)
          (Primrec.pair (Primrec.list_cons.comp (Primrec.pair hr3_1 hpCode) hsc) (Primrec.pair hp0 hr3_2)))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 1)
            (Primrec.pair (Primrec.const [])
              (Primrec.pair
                (primrec2_nat_pair.comp
                  (Primrec.nat_mul.comp (Primrec.const 2) (primrec2_appendCode.comp hkCode hpCode))
                  (Primrec.snd.comp (Primrec.unpair.comp hr3_1)))
                (Primrec.const 0))))
          hcs))
      hvs
  have hsome : Primrec₂ (fun (p : Nat × StackState) (c : StackCmd) =>
      if c.1 = 0 then
        (p.2.1.tail, (3 * Nat.pair (p.2.2.tail.head?.getD 0) (p.2.2.head?.getD 0) + 1) :: p.2.2.tail.tail)
      else if c.1 = 1 then
        (p.2.1.tail, (3 * Nat.pair c.2.2.1 (p.2.2.head?.getD 0) + 2) :: p.2.2.tail)
      else if c.2.2.2 % 3 = 0 then
        let vCode := c.2.2.2 / 3
        let outCode := match lookupScopeNat vCode c.2.1 with
          | none => 3 * vCode
          | some qCode => 3 * Nat.pair (2 * appendCode p.1 qCode) vCode.unpair.2
        (p.2.1.tail, outCode :: p.2.2)
      else if c.2.2.2 % 3 = 1 then
        (cmdEval c.2.1 (appendCode c.2.2.1 (natOfIdx zeroIdx)) (c.2.2.2 / 3).unpair.1 ::
         cmdEval c.2.1 (appendCode c.2.2.1 (natOfIdx oneIdx)) (c.2.2.2 / 3).unpair.2 ::
         cmdMkApp :: p.2.1.tail, p.2.2)
      else
        let xCode := (c.2.2.2 / 3).unpair.1
        let bCode := (c.2.2.2 / 3).unpair.2
        let xNewCode := Nat.pair (2 * appendCode p.1 c.2.2.1) xCode.unpair.2
        (cmdEval ((xCode, c.2.2.1) :: c.2.1) (appendCode c.2.2.1 (natOfIdx zeroIdx)) bCode ::
         cmdMkLam xNewCode :: p.2.1.tail, p.2.2)) :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) htag0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) htag1
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hrCode (Primrec.const 3)) (Primrec.const 0)) hbr0
          (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hrCode (Primrec.const 3)) (Primrec.const 1)) hbr1 hbr2)))
  exact (Primrec.option_casesOn
    (Primrec.list_head?.comp (Primrec.fst.comp Primrec.snd))
    Primrec.snd
    hsome).of_eq (fun p => by
      rcases p with ⟨kCode, cmds, vs⟩
      cases cmds with
      | nil => rfl
      | cons c cs => rfl)

private theorem alpha_prim_aux :
    IsBinaryPrimRec (fun n m => natOfTerm (EMB (termOfNat n) (idxOfNat m))) := by
  apply mathlibPrimrec2_to_isBinary
  let run : Nat → Nat → Nat := fun n m =>
    let init : StackState := ([cmdEval [] (natOfIdx epsIdx) n], [])
    let fuel := 4 * n + 2
    let res := (stackStep m)^[fuel] init
    res.2.head?.getD 0
  have hrun : Primrec₂ run := by
    have hinit : Primrec (fun p : Nat × Nat => ([cmdEval [] (natOfIdx epsIdx) p.1], ([] : List Nat))) :=
      Primrec.pair
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 2)
            (Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const (natOfIdx epsIdx)) Primrec.fst)))
          (Primrec.const []))
        (Primrec.const [])
    have hfuel : Primrec (fun p : Nat × Nat => 4 * p.1 + 2) :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst) (Primrec.const 2)
    have hstep_iter : Primrec₂ (fun (p : Nat × Nat) (st : StackState) => stackStep p.2 st) :=
      primrec2_stackStep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hiter : Primrec (fun p : Nat × Nat =>
        (stackStep p.2)^[4 * p.1 + 2] ([cmdEval [] (natOfIdx epsIdx) p.1], ([] : List Nat))) :=
      Primrec.nat_iterate hfuel hinit hstep_iter
    exact Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.snd.comp hiter)) (Primrec.const 0)
  refine hrun.of_eq (fun n m => ?_)
  dsimp only [run]
  have hsteps : stepsOf (termOfNat n) ≤ 4 * n + 2 := by
    have h1 := stepsOf_le (termOfNat n)
    have h2 := rawSize_le_two_natOfTerm_succ (termOfNat n)
    rw [natOfTerm_termOfNat] at h2
    omega
  have hdiff : 4 * n + 2 = (4 * n + 2 - stepsOf (termOfNat n)) + stepsOf (termOfNat n) := by omega
  rw [hdiff, Function.iterate_add_apply]
  have hcorr := stackStep_correct (idxOfNat m) (termOfNat n) [] epsIdx [] []
  simp only [List.map_nil, natOfIdx_idxOfNat, natOfTerm_termOfNat] at hcorr
  rw [hcorr, stackStep_iter_nil]
  simp [EMB, alphaRename, alphaGo_eq, epsIdx]

private theorem exemb_prim_aux :
    IsUnaryPrimRec (fun n => natOfTerm (EXTRACT (EMB (termOfNat n)))) := by
  obtain ⟨indext, hindext_pr, hindext_spec⟩ := indext_prim_aux
  have halpha := alpha_prim_aux
  have h1 : IsPrimRec (k := 1) (fun v =>
      let n := v ⟨0, by decide⟩
      let a0 := natOfTerm (EMB (termOfNat n) (idxOfNat (natOfIdx epsIdx)))
      let a1 := natOfTerm (EMB (termOfNat n) (idxOfNat (natOfIdx zeroIdx)))
      natOfTerm (EMB (termOfNat n) (idxOfNat (indext a0 a1)))) :=
    isPrimRec_binary_comp halpha (.proj ⟨0, by decide⟩)
      (isPrimRec_binary_comp hindext_pr
        (isPrimRec_binary_comp halpha (.proj ⟨0, by decide⟩) (isPrimRec_const (natOfIdx epsIdx)))
        (isPrimRec_binary_comp halpha (.proj ⟨0, by decide⟩) (isPrimRec_const (natOfIdx zeroIdx))))
  refine isPrimRec_of_eq h1 (fun v => ?_)
  dsimp only
  simp only [idxOfNat_natOfIdx]
  rw [← hindext_spec (termOfNat (v ⟨0, by decide⟩))]

private def canonicalNumbering : EffectiveNumbering where
  termOfNat := termOfNat
  natOfTerm := natOfTerm
  idxOfNat := idxOfNat
  natOfIdx := natOfIdx
  term_left_inv := termOfNat_natOfTerm
  term_right_inv := natOfTerm_termOfNat
  idx_left_inv := idxOfNat_natOfIdx
  idx_right_inv := natOfIdx_idxOfNat
  append_prim := append_prim_aux
  mvar_prim := mvar_prim_aux
  app_prim := app_prim_aux
  abst_prim := abst_prim_aux
  exemb_prim := exemb_prim_aux
  alpha_prim := alpha_prim_aux
  indext_prim := indext_prim_aux

/-! ## Section 4: Constructing an `AdmissibleModel` from `canonicalNumbering` and any `PRModel` -/

theorem solution :
    ∃ N : EffectiveNumbering,
      ∀ M : PRModel.{u},
        ∃ A : AdmissibleModel.{u},
          A.toLambdaModel = M.toLambdaModel ∧
          A.tyF = .base ∧ A.tyIdx = .base ∧
          (∀ r : Term, HEq (A.codeTerm r) (M.nu (N.natOfTerm r))) ∧
          (∀ k : Index, HEq (A.codeIdx k) (M.nu (N.natOfIdx k))) := by
  refine ⟨canonicalNumbering, fun M => ?_⟩
  let N := canonicalNumbering
  obtain ⟨appendBar, happend⟩ := M.reprBinary _ N.append_prim
  have hmvar_ex : ∀ ρ : Ty, ∃ f : M.Dom (.arr .base .base),
      ∀ n : Nat, M.eqM .base (M.appM f (M.nu n)) (M.nu (N.natOfTerm (.var (indexedVar ρ (N.idxOfNat n))))) :=
    fun ρ => M.reprUnary _ (N.mvar_prim ρ)
  let mvarBar : (ρ : Ty) → M.Dom (.arr .base .base) := fun ρ => Classical.choose (hmvar_ex ρ)
  have hmvar : ∀ (ρ : Ty) (n : Nat),
      M.eqM .base (M.appM (mvarBar ρ) (M.nu n)) (M.nu (N.natOfTerm (.var (indexedVar ρ (N.idxOfNat n))))) :=
    fun ρ => Classical.choose_spec (hmvar_ex ρ)
  obtain ⟨appBar, happ⟩ := M.reprBinary _ N.app_prim
  have habst_ex : ∀ ρ : Ty, ∃ f : M.Dom (.arr .base (.arr .base .base)),
      ∀ n m : Nat, M.eqM .base (M.appM (M.appM f (M.nu n)) (M.nu m))
        (M.nu (N.natOfTerm (.lam (indexedVar ρ (N.idxOfNat n)) (N.termOfNat m)))) :=
    fun ρ => M.reprBinary _ (N.abst_prim ρ)
  let abstBar : (ρ : Ty) → M.Dom (.arr .base (.arr .base .base)) := fun ρ => Classical.choose (habst_ex ρ)
  have habst : ∀ (ρ : Ty) (n m : Nat),
      M.eqM .base (M.appM (M.appM (abstBar ρ) (M.nu n)) (M.nu m))
        (M.nu (N.natOfTerm (.lam (indexedVar ρ (N.idxOfNat n)) (N.termOfNat m)))) :=
    fun ρ => Classical.choose_spec (habst_ex ρ)
  obtain ⟨embBar, hemb⟩ := M.reprUnary _ N.exemb_prim
  obtain ⟨funBar, hfun⟩ := M.reprBinary _ N.alpha_prim
  obtain ⟨indext, hindext_pr, hindext_spec⟩ := N.indext_prim
  obtain ⟨indextBar, hindext⟩ := M.reprBinary indext hindext_pr
  let extractBar : M.Dom (.arr (.arr .base .base) .base) :=
    M.toLambdaModel.extractFromIndex indextBar (M.nu (N.natOfIdx epsIdx)) (M.nu (N.natOfIdx zeroIdx))
  refine ⟨{
    toLambdaModel := M.toLambdaModel
    tyF := .base
    tyIdx := .base
    codeTerm := fun r => M.nu (N.natOfTerm r)
    codeIdx := fun k => M.nu (N.natOfIdx k)
    append := appendBar
    mvar := mvarBar
    appCode := appBar
    abst := abstBar
    emb := embBar
    funOp := funBar
    extract := extractBar
    law_append := fun k l => by
      simpa [N.idx_left_inv] using happend (N.natOfIdx k) (N.natOfIdx l)
    law_mvar := fun ρ k => by
      simpa [N.idx_left_inv] using hmvar ρ (N.natOfIdx k)
    law_app := fun r s => by
      simpa [N.term_left_inv] using happ (N.natOfTerm r) (N.natOfTerm s)
    law_abst := fun ρ k r => by
      simpa [N.idx_left_inv, N.term_left_inv] using habst ρ (N.natOfIdx k) (N.natOfTerm r)
    law_code_inj := fun r s h => by
      have hnat := M.nu_inj _ _ h
      have heq : r = s := by
        have := congrArg N.termOfNat hnat
        simpa [N.term_left_inv] using this
      rw [heq]
    law_emb_congr := fun r s h => by
      have hr := hemb (N.natOfTerm r)
      have hs := hemb (N.natOfTerm s)
      rw [N.term_left_inv] at hr hs
      rw [h] at hr
      exact M.eqM_trans _ hr (M.eqM_symm _ hs)
    law_fun := fun r k => by
      have hr := hemb (N.natOfTerm r)
      rw [N.term_left_inv] at hr
      have h1 := M.appM_congr (M.appM_congr (M.eqM_refl _ funBar) hr) (M.eqM_refl _ (M.nu (N.natOfIdx k)))
      have h2 := hfun (N.natOfTerm (EXTRACT (EMB r))) (N.natOfIdx k)
      rw [N.term_left_inv, N.idx_left_inv] at h2
      have hα : AlphaEq (EXTRACT (EMB r)) r := lemma_2.2.1 r
      have hemb_eq : EMB (EXTRACT (EMB r)) = EMB r := (lemma_2.1 (EXTRACT (EMB r)) r).1 hα
      have h3 : EMB (EXTRACT (EMB r)) k = EMB r k := congrFun hemb_eq k
      rw [h3] at h2
      exact M.eqM_trans _ h1 h2
    law_extract := fun a r ha => by
      have hspec := M.toLambdaModel.extractFromIndex_spec indextBar
        (M.nu (N.natOfIdx epsIdx)) (M.nu (N.natOfIdx zeroIdx)) a
      have ha0 := ha epsIdx
      have ha1 := ha zeroIdx
      have hi1 := M.appM_congr (M.appM_congr (M.eqM_refl _ indextBar) ha0) ha1
      have hi2 := hindext (N.natOfTerm (EMB r epsIdx)) (N.natOfTerm (EMB r zeroIdx))
      have hi := M.eqM_trans _ hi1 hi2
      have harg := M.appM_congr (M.eqM_refl _ a) hi
      let idx := N.idxOfNat (indext (N.natOfTerm (EMB r epsIdx)) (N.natOfTerm (EMB r zeroIdx)))
      have ha_idx := ha idx
      rw [N.idx_right_inv] at ha_idx
      have hfinal := M.eqM_trans _ hspec (M.eqM_trans _ harg ha_idx)
      rw [← hindext_spec r] at hfinal
      exact hfinal
  }, rfl, rfl, rfl, fun _ => HEq.rfl, fun _ => HEq.rfl⟩
