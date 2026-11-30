-- Prove2me | solution 1 for Formalism.L2.Th1.E.shifted_points_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:08.777259+00:00
-- url     : https://prove2.me/submissions/ca6e2db2-f391-4eec-8b14-fce2dc09c6f5

import Definitions.hex_d0.hex_ec.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementS
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_c2.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_OneLtNormXOfInKernel
import Theorems.hex_d7.hex_70.Thm_Formalism_L2_Th1_E_Shift_in_kernel_of_one_lt_norm_x
import Theorems.hex_76.hex_b5.Thm_Formalism_L2_Th1_E_Shift_py_int
import Theorems.hex_47.hex_bf.Thm_Formalism_L2_Th1_E_Shift_card_kill
import Theorems.hex_ef.hex_7e.Thm_Formalism_ELL_formal_group_points_no_torsion
import Theorems.hex_5e.hex_35.Thm_Formalism_ELL_formal_group_points_subgroup
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_8d.hex_fd.Thm_Formalism_L2_Th1_E_Main_norm_natCast_of_dvd
import Theorems.hex_3a.hex_2b.Thm_Formalism_L2_Th1_E_torsion_integral
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Shift
namespace Formalism.L2.Th1.E
theorem _root_.solution : ShiftPtsInt := by
  intro K _ _ inst W hW A _ hcard S hSA hSS hSx hSy
  have hTor := torsion_integral K W hW
  obtain ⟨h1, h2, h3, h4, h6, hΔ⟩ := hW
  have hM : Formalism.ELL.IntegralModel W := ⟨h1, h2, h3, h4, h6⟩
  have hSub : ∀ P Q : W.toAffine.Point, Formalism.ELL.InFormalGroupPoints P → Formalism.ELL.InFormalGroupPoints Q →
      Formalism.ELL.InFormalGroupPoints (P + Q) ∧ Formalism.ELL.InFormalGroupPoints (-P) := by
    have e : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    subst e
    exact Formalism.ELL.formal_group_points_subgroup.{0} K W hM hΔ
  have hNoT : ∀ (n : ℕ), ‖(n : K)‖ = 1 → ∀ P : W.toAffine.Point, Formalism.ELL.InFormalGroupPoints P → n • P = 0 →
      P = 0 := by
    have e : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
    subst e
    exact Formalism.ELL.formal_group_points_no_torsion.{0} K W hM hΔ
  refine ⟨fun Q hQ hQ0 => hTor Q _ hcard (card_kill A Q hQ) hQ0, fun P hP => ?_⟩
  have hS0 : S ≠ 0 := fun h => hSA (h ▸ A.zero_mem)
  have hPS0 : P + S ≠ 0 := by
    intro h
    apply hSA
    have : S = -P := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    rw [this]
    exact A.neg_mem hP
  have hx : ‖px W (P + S)‖ ≤ 1 := by
    by_contra hx
    push Not at hx
    have hE : Formalism.ELL.InFormalGroupPoints (P + S) := in_kernel_of_one_lt_norm_x W _ hx
    have hE2 : Formalism.ELL.InFormalGroupPoints ((P + S) + (P + S)) := (hSub _ _ hE hE).1
    have e2 : (P + S) + (P + S) = P + P := by
      have : (P + S) + (P + S) = (P + P) + (S + S) := by abel
      rw [this, hSS, add_zero]
    have hPP : P + P = 0 := by
      rw [e2] at hE2
      exact hNoT _ hcard _ hE2 (card_kill A _ (A.add_mem hP hP))
    by_cases h2 : 2 ∣ Nat.card A
    · have hn2 : ‖((2 : ℕ) : K)‖ = 1 := Main.norm_natCast_of_dvd h2 hcard
      apply hPS0
      apply hNoT 2 hn2 _ hE
      rw [two_nsmul, e2, hPP]
    · have hP0 : P = 0 := by
        have hd1 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, hPP])
        have hd2 : addOrderOf P ∣ Nat.card A := addOrderOf_dvd_of_nsmul_eq_zero (card_kill A P hP)
        have hco : Nat.Coprime 2 (Nat.card A) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
        have := Nat.eq_one_of_dvd_coprimes hco hd1 hd2
        exact AddMonoid.addOrderOf_eq_one_iff.1 this
      rw [hP0, zero_add] at hx
      exact absurd hSx (not_le.2 hx)
  exact ⟨hx, py_int W hM _ hx⟩
end Formalism.L2.Th1.E
