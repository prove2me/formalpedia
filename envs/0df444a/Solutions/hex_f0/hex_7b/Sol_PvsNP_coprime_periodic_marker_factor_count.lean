-- Prove2me | solution 1 for PvsNP.coprime_periodic_marker_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:38:25.786998+00:00
-- url     : https://prove2.me/submissions/8f7c76cc-9fa1-4687-9a31-39daf0c6ca3c

import Mathlib

set_option autoImplicit false

namespace PvsNP.CoprimeMarkerFactors

def marker (period address : ℕ) : Bool :=
  decide (address % period = 0)

theorem equal_marker_windows_implies_same_phase {period x y : ℕ}
    (positive : 0 < period)
    (windows : ∀ j < period, marker period (x + j) = marker period (y + j)) :
    x ≡ y [MOD period] := by
  let j := (period - x % period) % period
  have valid : j < period := Nat.mod_lt _ positive
  have first : (x + j) % period = 0 := by
    dsimp only [j]
    rw [Nat.add_mod_mod, Nat.add_mod x, Nat.add_mod_mod,
      Nat.add_sub_of_le (Nat.mod_lt _ positive).le, Nat.mod_self]
  have second : (y + j) % period = 0 := by
    have equal := windows j valid
    unfold marker at equal
    exact of_decide_eq_true (equal.symm.trans (decide_eq_true first))
  exact Nat.ModEq.add_right_cancel' j (first.trans second.symm)

theorem two_period_factors_injective (p q : ℕ) (pPositive : 0 < p) (qPositive : 0 < q)
    (coprime : p.Coprime q) :
    Function.Injective fun start : Fin (p * q) => fun offset : Fin (max p q) =>
      (marker p (start.val + offset.val), marker q (start.val + offset.val)) := by
  intro x y equal
  have first : x.val ≡ y.val [MOD p] := equal_marker_windows_implies_same_phase pPositive
    fun j hj => congrArg Prod.fst (congrFun equal (⟨j, hj.trans_le (le_max_left _ _)⟩ : Fin (max p q)))
  have second : x.val ≡ y.val [MOD q] := equal_marker_windows_implies_same_phase qPositive
    fun j hj => congrArg Prod.snd (congrFun equal (⟨j, hj.trans_le (le_max_right _ _)⟩ : Fin (max p q)))
  have combined := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨first, second⟩
  apply Fin.ext
  unfold Nat.ModEq at combined
  simpa only [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using combined

/-- A library of exact factor records for two locked periodic tracks
needs one record for every possible joint phase. -/
theorem pair_factor_records_at_least_period_product {Record : Type*} [Fintype Record]
    (p q : ℕ) (pPositive : 0 < p) (qPositive : 0 < q) (coprime : p.Coprime q)
    (record : Fin (p * q) → Record) (read : Record → Fin (max p q) → Bool × Bool)
    (exact : ∀ start offset,
      read (record start) offset =
        (marker p (start.val + offset.val), marker q (start.val + offset.val))) :
    p * q ≤ Fintype.card Record := by
  apply Nat.le_trans (le_of_eq (Fintype.card_fin (p * q)).symm)
  apply Fintype.card_le_of_injective record
  intro x y eq
  apply two_period_factors_injective p q pPositive qPositive coprime
  funext offset
  change (marker p (x.val + offset.val), marker q (x.val + offset.val)) =
    (marker p (y.val + offset.val), marker q (y.val + offset.val))
  rw [← exact x offset, ← exact y offset, eq]

end PvsNP.CoprimeMarkerFactors

theorem solution {Record : Type} [Fintype Record] (p q : ℕ) (pPositive : 0 < p) (qPositive : 0 < q)
    (coprime : p.Coprime q) (record : Fin (p * q) → Record)
    (read : Record → Fin (max p q) → Bool × Bool)
    (reads : ∀ start offset, read (record start) offset =
      (decide ((start.val + offset.val) % p = 0), decide ((start.val + offset.val) % q = 0))) :
    p * q ≤ Fintype.card Record := by
  exact PvsNP.CoprimeMarkerFactors.pair_factor_records_at_least_period_product p q pPositive qPositive coprime record read reads
