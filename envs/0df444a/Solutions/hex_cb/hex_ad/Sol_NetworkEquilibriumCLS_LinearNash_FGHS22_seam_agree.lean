-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.seam_agree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:00:23.966194+00:00
-- url     : https://prove2.me/submissions/9977eb9e-44da-43a6-ac4d-e5d2d2bac67f

import Mathlib
import Definitions.hex_62.hex_9f.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Seam

namespace NetworkEquilibriumCLS.LinearNash.FGHS22
namespace SeamAgree
open Seam

theorem col1 (I : AbsInst) (y : ℕ) : Tcls (I.bigType 1 y) = 3 ∧ e2s (I.bigType 1 y) = true := by
  unfold AbsInst.bigType; split_ifs <;> simp_all [Tcls, e2s]

theorem col1B (I : AbsInst) (y : ℕ) (hy : 2 ≤ y) : Bcls (I.bigType 1 y) = 3 := by
  have : (1 : ℕ) ≠ y := by omega
  unfold AbsInst.bigType; simp [this, Bcls]

theorem colge2 (I : AbsInst) (x y : ℕ) (hx : 2 ≤ x) : e2s (I.bigType x y) = false := by
  unfold AbsInst.bigType; split_ifs <;> simp [e2s] <;> omega

theorem Sp_mem (I : AbsInst) (hI : I.Valid) (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ I.V) :
    1 ≤ I.Sp v ∧ I.Sp v ≤ I.V := by
  unfold AbsInst.Sp; have := hI.S_mem v h1 h2; split_ifs <;> omega

theorem Pp_mem (I : AbsInst) (hI : I.Valid) (v : ℕ) (h1 : 1 ≤ v) (h2 : v ≤ I.V) :
    1 ≤ I.Pp v ∧ I.Pp v ≤ I.V := by
  unfold AbsInst.Pp; have := hI.P_mem v h1 h2; split_ifs <;> omega

theorem sp_pp (I : AbsInst) (v : ℕ) (h : I.Sp v ≠ v) : I.Pp (I.Sp v) = v := by
  unfold AbsInst.Sp at *
  split_ifs at * with h1
  · exact absurd rfl h
  · have hP : I.P (I.S v) = v := by
      by_contra hc; exact h1 ⟨h, hc⟩
    unfold AbsInst.Pp
    rw [if_neg (by rw [hP]; tauto), hP]

theorem pp_sp (I : AbsInst) (v : ℕ) (h : I.Pp v ≠ v) : I.Sp (I.Pp v) = v := by
  unfold AbsInst.Pp at *
  split_ifs at * with h1
  · exact absurd rfl h
  · have hS : I.S (I.P v) = v := by
      by_contra hc; exact h1 ⟨h, hc⟩
    unfold AbsInst.Sp
    rw [if_neg (by rw [hS]; tauto), hS]

theorem cons1 (I : AbsInst) (v w : ℕ) (h : I.Sp v = w) (hw : w ≠ v) : I.Pp w = v := by
  subst h; exact sp_pp I v hw
theorem cons2 (I : AbsInst) (v w : ℕ) (h : I.Pp v = w) (hw : w ≠ v) : I.Sp w = v := by
  subst h; exact pp_sp I v hw

theorem pp_one (I : AbsInst) (hI : I.Valid) : I.Pp 1 = 1 := by
  unfold AbsInst.Pp; rw [hI.P_one]; simp

theorem sp_ne_one (I : AbsInst) (hI : I.Valid) (v : ℕ) (hv : v ≠ 1) : I.Sp v ≠ 1 := by
  intro h
  have := cons1 I v 1 h (Ne.symm hv)
  rw [pp_one I hI] at this; exact hv this.symm

theorem R_cls (I : AbsInst) (hI : I.Valid) (x y : ℕ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hyV : y ≤ I.V) :
    (Rcls (I.bigType x y) = 1 → y ≤ x ∧ x < I.Sp y) ∧ (y ≤ x ∧ x < I.Sp y → Rcls (I.bigType x y) = 1) ∧
    (Rcls (I.bigType x y) = 2 → 1 < x ∧ x < y ∧ I.Sp y ≤ x) ∧
    (1 < x ∧ x < y ∧ I.Sp y ≤ x → Rcls (I.bigType x y) = 2) ∧ Rcls (I.bigType x y) ≤ 2 := by
  have sy := Sp_mem I hI y hy1 hyV
  unfold AbsInst.bigType
  split_ifs <;> simp only [Rcls] <;> subst_vars <;>
    (try simp only [true_implies, implies_true, and_true, true_and, forall_const, true_or, or_true]) <;> omega

theorem L_cls (I : AbsInst) (hI : I.Valid) (x y : ℕ) (hx2 : 2 ≤ x) (hy1 : 1 ≤ y) (hyV : y ≤ I.V) :
    (Lcls (I.bigType x y) = 1 → y < x ∧ x ≤ I.Sp y) ∧ (y < x ∧ x ≤ I.Sp y → Lcls (I.bigType x y) = 1) ∧
    (Lcls (I.bigType x y) = 2 → x ≤ y ∧ I.Sp y < x) ∧
    (x ≤ y ∧ I.Sp y < x → Lcls (I.bigType x y) = 2) ∧ Lcls (I.bigType x y) ≤ 2 := by
  have sy := Sp_mem I hI y hy1 hyV
  unfold AbsInst.bigType
  split_ifs <;> simp only [Lcls] <;> subst_vars <;>
    (try simp only [true_implies, implies_true, and_true, true_and, forall_const, true_or, or_true]) <;> omega

theorem T_cls (I : AbsInst) (x y : ℕ) (hx2 : 2 ≤ x)
    (hc : I.Sp y ≠ x ∨ x = y ∨ I.Pp x = y) :
    (Tcls (I.bigType x y) = 1 → y < x ∧ (I.Sp y = x ∨ I.Pp x < y)) ∧
    (y < x ∧ (I.Sp y = x ∨ I.Pp x < y) → Tcls (I.bigType x y) = 1) ∧
    (Tcls (I.bigType x y) = 2 → (x = y ∧ x < I.Pp x) ∨ (x < y ∧ y < I.Pp x)) ∧
    ((x = y ∧ x < I.Pp x) ∨ (x < y ∧ y < I.Pp x) → Tcls (I.bigType x y) = 2) ∧
    Tcls (I.bigType x y) ≤ 2 := by
  unfold AbsInst.bigType
  split_ifs <;> simp only [Tcls] <;> subst_vars <;>
    (try simp only [true_implies, implies_true, and_true, true_and, forall_const, true_or, or_true]) <;> omega

theorem B_cls (I : AbsInst) (x y : ℕ) (hx2 : 2 ≤ x) (hy2 : 2 ≤ y)
    (hc : I.Sp y ≠ x ∨ x = y ∨ I.Pp x = y) :
    (Bcls (I.bigType x y) = 1 → y ≤ x ∧ I.Pp x < y) ∧
    (y ≤ x ∧ I.Pp x < y → Bcls (I.bigType x y) = 1) ∧
    (Bcls (I.bigType x y) = 2 → x < y ∧ (I.Sp y = x ∨ y < I.Pp x)) ∧
    (x < y ∧ (I.Sp y = x ∨ y < I.Pp x) → Bcls (I.bigType x y) = 2) ∧
    Bcls (I.bigType x y) ≤ 2 := by
  unfold AbsInst.bigType
  split_ifs <;> simp only [Bcls] <;> subst_vars <;>
    (try simp only [true_implies, implies_true, and_true, true_and, forall_const, true_or, or_true]) <;> omega

theorem agreeH (I : AbsInst) (hI : I.Valid) (x y : ℕ) (hx1 : 1 ≤ x) (hxV : x + 1 ≤ I.V)
    (hy1 : 1 ≤ y) (hyV : y ≤ I.V) : Rcls (I.bigType x y) = Lcls (I.bigType (x + 1) y) := by
  have R := R_cls I hI x y hx1 hy1 hyV
  have L := L_cls I hI (x + 1) y (by omega) hy1 hyV
  have sy := Sp_mem I hI y hy1 hyV
  have h1 : y = 1 ∨ I.Sp y ≠ 1 := by
    by_cases hy : y = 1
    · exact Or.inl hy
    · exact Or.inr (sp_ne_one I hI y hy)
  simp only [imp_iff_not_or] at R L
  omega

theorem agreeV (I : AbsInst) (x y : ℕ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) :
    Tcls (I.bigType x y) = Bcls (I.bigType x (y + 1)) := by
  rcases Nat.lt_or_ge x 2 with hx | hx
  · obtain rfl : x = 1 := by omega
    rw [(col1 I y).1, col1B I (y + 1) (by omega)]
  have dc : ∀ v w : ℕ, I.Sp v ≠ w ∨ w = v ∨ I.Pp w = v := fun v w => by
    by_cases h1 : I.Sp v = w
    · by_cases h2 : w = v
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (cons1 I v w h1 h2))
    · exact Or.inl h1
  have dp : ∀ v w : ℕ, I.Pp v ≠ w ∨ w = v ∨ I.Sp w = v := fun v w => by
    by_cases h1 : I.Pp v = w
    · by_cases h2 : w = v
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (cons2 I v w h1 h2))
    · exact Or.inl h1
  have T := T_cls I x y hx (dc y x)
  have B := B_cls I x (y + 1) hx (by omega) (dc (y + 1) x)
  have c1 := dp x y
  have c2 := dp x (y + 1)
  have c3 := dc (y + 1) x
  have c4 := dc y x
  simp only [imp_iff_not_or] at T B
  omega

end SeamAgree
end NetworkEquilibriumCLS.LinearNash.FGHS22

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (I : AbsInst) (hI : I.Valid) :
    (∀ x y : ℕ, 1 ≤ x → x + 1 ≤ I.V → 1 ≤ y → y ≤ I.V →
      Seam.Rcls (I.bigType x y) = Seam.Lcls (I.bigType (x + 1) y)) ∧
    (∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Seam.Tcls (I.bigType x y) = Seam.Bcls (I.bigType x (y + 1))) :=
  ⟨fun x y h1 h2 h3 h4 => SeamAgree.agreeH I hI x y h1 h2 h3 h4, fun x y h1 h2 => SeamAgree.agreeV I x y h1 h2⟩
