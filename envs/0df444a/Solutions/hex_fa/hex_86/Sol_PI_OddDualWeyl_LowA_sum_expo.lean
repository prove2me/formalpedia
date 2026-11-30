-- Prove2me | solution 1 for PI.OddDualWeyl.LowA.sum_expo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:36.344221+00:00
-- url     : https://prove2.me/submissions/082c0a71-5c14-4cba-98df-e611815ef22f

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_48.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_MnrUpdateEqZero
import Definitions.hex_2e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_HighestWeightDualOf
import Theorems.hex_66.hex_b4.Thm_PI_OddDualWeyl_LowA_nuNext_castSucc
import Theorems.hex_5e.hex_eb.Thm_PI_OddDualWeyl_LowA_nu_anti
import Theorems.hex_f3.hex_b7.Thm_PI_OddDualWeyl_LowA_expo_castSucc
import Theorems.hex_e8.hex_90.Thm_PI_OddDualWeyl_LowA_expo_star_last
import Theorems.hex_2e.hex_2a.Thm_PI_OddDualWeyl_LowA_tele

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl PI.OddDualWeyl.LowA
variable {R : Type*} [CommRing R]
namespace PI.OddDualWeyl.LowA
theorem _root_.solution {m : ℕ} (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) :
    ∑ s : Fin (m + 1), s.val * (nuOf (lamStar lam) s - nuNext (nuOf (lamStar lam)) s) = expM lam := by
  have hsplit : ∑ s : Fin (m + 1), s.val * (PI.OddDualWeyl.nuOf (PI.OddDualWeyl.lamStar lam) s -
      PI.OddDualWeyl.nuNext (PI.OddDualWeyl.nuOf (PI.OddDualWeyl.lamStar lam)) s) =
      ∑ t : Fin m, (m - 1 - t.val) * (PI.OddDualWeyl.nuOf lam t.castSucc - PI.OddDualWeyl.nuOf lam t.succ) := by
    rw [Fin.sum_univ_castSucc, expo_star_last, mul_zero, add_zero]
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun s => ?_)
    have hr : (Fin.revPerm s : Fin m) = s.rev := rfl
    rw [hr, expo_castSucc lam hlam s, nuNext_castSucc]
    congr 1
    have hs := s.isLt
    simp only [Fin.val_castSucc, Fin.val_rev]
    omega
  have hle : ∀ t : Fin m, PI.OddDualWeyl.nuOf lam t.succ ≤ PI.OddDualWeyl.nuOf lam t.castSucc :=
    nu_anti lam hlam
  have h0 : ∀ t, PI.OddDualWeyl.nuOf lam t ≤ PI.OddDualWeyl.nuOf lam 0 := fun t =>
    Int.toNat_le_toNat (by have := hlam (Fin.zero_le t); omega)
  have hlast : PI.OddDualWeyl.nuOf lam (Fin.last m) = 0 := by simp [PI.OddDualWeyl.nuOf]
  have hsum : ∑ t, PI.OddDualWeyl.nuOf lam t = ∑ t : Fin m, PI.OddDualWeyl.nuOf lam t.castSucc := by
    rw [Fin.sum_univ_castSucc, hlast, add_zero]
  have hbound : ∑ t : Fin m, PI.OddDualWeyl.nuOf lam t.castSucc ≤ m * PI.OddDualWeyl.nuOf lam 0 := by
    calc ∑ t : Fin m, PI.OddDualWeyl.nuOf lam t.castSucc ≤ ∑ _t : Fin m, PI.OddDualWeyl.nuOf lam 0 :=
          Finset.sum_le_sum fun t _ => h0 _
      _ = m * PI.OddDualWeyl.nuOf lam 0 := by simp
  let G : ℕ → ℤ := fun j => if h : j < m + 1 then (PI.OddDualWeyl.nuOf lam ⟨j, h⟩ : ℤ) else 0
  have hG : ∀ t : Fin m, G t.val = PI.OddDualWeyl.nuOf lam t.castSucc := fun t => by
    have := t.isLt
    show (if h : t.val < m + 1 then _ else _) = _
    rw [dif_pos (by omega)]
    rfl
  have hG1 : ∀ t : Fin m, G (t.val + 1) = PI.OddDualWeyl.nuOf lam t.succ := fun t => by
    have := t.isLt
    show (if h : t.val + 1 < m + 1 then _ else _) = _
    rw [dif_pos (by omega)]
    rfl
  have hG0 : G 0 = PI.OddDualWeyl.nuOf lam 0 := by simp [G]
  have key : ((∑ t : Fin m, (m - 1 - t.val) * (PI.OddDualWeyl.nuOf lam t.castSucc - PI.OddDualWeyl.nuOf lam t.succ) : ℕ) : ℤ) =
      (m : ℤ) * PI.OddDualWeyl.nuOf lam 0 - ∑ t : Fin m, (PI.OddDualWeyl.nuOf lam t.castSucc : ℤ) := by
    have e1 : ((∑ t : Fin m, (m - 1 - t.val) * (PI.OddDualWeyl.nuOf lam t.castSucc - PI.OddDualWeyl.nuOf lam t.succ) : ℕ) : ℤ) =
        ∑ j ∈ Finset.range m, ((m : ℤ) - 1 - j) * (G j - G (j + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ((m : ℤ) - 1 - j) * (G j - G (j + 1))) m, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 := t.isLt
      have h2 := hle t
      have c1 : ((m - 1 - t.val : ℕ) : ℤ) = (m : ℤ) - 1 - t.val := by omega
      have c2 : ((PI.OddDualWeyl.nuOf lam t.castSucc - PI.OddDualWeyl.nuOf lam t.succ : ℕ) : ℤ) =
          (PI.OddDualWeyl.nuOf lam t.castSucc : ℤ) - PI.OddDualWeyl.nuOf lam t.succ := by omega
      rw [Nat.cast_mul, c1, c2, hG, hG1]
    rw [e1, tele, ← Fin.sum_univ_eq_sum_range G m, hG0]
    simp only [hG]
  rw [hsplit, PI.OddDualWeyl.expM, hsum, ← Nat.cast_inj (R := ℤ), key, Nat.cast_sub hbound, Nat.cast_mul, Nat.cast_sum]
end PI.OddDualWeyl.LowA
