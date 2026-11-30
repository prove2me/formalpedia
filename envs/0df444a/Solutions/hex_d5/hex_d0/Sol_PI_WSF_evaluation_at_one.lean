-- Prove2me | solution 1 for PI.WSF.evaluation_at_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:27:55.626688+00:00
-- url     : https://prove2.me/submissions/407fc07b-2411-4fe6-8bec-4bd69d7a29a9

import Definitions.hex_67.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_InstMeasurableSpaceMat
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b5.hex_15.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwinLemmas
import Definitions.hex_55.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SchurOrthogonality_ConstructionA
import Theorems.hex_9f.hex_ba.Thm_PI_WSF_evA_weight_rowW
import Theorems.hex_7d.hex_20.Thm_PI_WSF_evA_dom
import Theorems.hex_8a.hex_81.Thm_PI_WSF_evA_ht
import Theorems.hex_90.hex_ec.Thm_PI_WSF_evA_fock_right
import Theorems.hex_c5.hex_07.Thm_PI_WSF_evA_diag
import Theorems.hex_e9.hex_6c.Thm_PI_WSF_evA_hw_one
import Theorems.hex_73.hex_eb.Thm_Formalism_GradedWeylDivisibility_dualWeylRowGraded
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_77.hex_c2.Thm_Formalism_GradedWeylDivisibility_hwLine
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_3b.hex_1b.Thm_Formalism_GradedWeylDivisibility_hwRowWeight
import Theorems.hex_51.hex_96.Thm_Formalism_GradedWeylDivisibility_lhwin_rowDiv_shift
import Theorems.hex_02.hex_25.Thm_Formalism_GradedWeylDivisibility_lhwin_weight_ht
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.WSF
open Formalism.BasicNotions MvPolynomial MeasureTheory
namespace PI.WSF
theorem _root_.solution : EvalOne := by
  intro N lam s hs
  classical
  set ν := lam.natW with hνdef
  have hν : Antitone ν := fun i j hij => by
    simp only [hνdef, Formalism.BasicNotions.DomWeight.natW]
    exact Int.toNat_le_toNat (sub_le_sub_right (lam.anti hij) _)
  have hs' : s ∈ Formalism.GradedWeylDivisibility.dualWeyl ℂ N N ν := hs
  have hscol : IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.colW N N) s ν :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).mp (Submodule.mem_inf.mp hs').1
  set P := weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW N N) ν s with hP
  have hPmem : P ∈ Formalism.GradedWeylDivisibility.dualWeyl ℂ N N ν := Formalism.GradedWeylDivisibility.dualWeylRowGraded ℂ N N ν ν s hs'
  have hPht : IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.lhwinHt N N) P
      (∑ a : Fin N, (a.val : ℤ) * (ν a : ℤ)) := by
    intro d hd
    rw [hP, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with hw
    · rw [Formalism.GradedWeylDivisibility.lhwin_weight_ht, hw]
    · exact absurd rfl hd
  have hkill : ∀ a b : Fin N, a < b → ∀ k : ℕ, 1 ≤ k → Formalism.GradedWeylDivisibility.rowDiv ℂ a b k P = 0 := by
    intro a b hab k hk
    by_contra hne
    have hQ := Formalism.GradedWeylDivisibility.lhwin_rowDiv_shift ℂ _ a b k P hPht
    have hQmem := Formalism.GradedWeylDivisibility.rowDivStable ℂ N N ν a b k P hPmem
    obtain ⟨d, hd⟩ := ne_zero_iff.mp hne
    obtain ⟨h1, h2⟩ := evA_dom ν _ hQmem d (mem_support_iff.mpr hd)
    have hge := evA_ht (Formalism.GradedWeylDivisibility.rowDeg d) ν h1 h2
    have hwt := hQ hd
    rw [Formalism.GradedWeylDivisibility.lhwin_weight_ht] at hwt
    simp only [evA_weight_rowW] at hwt
    have hab' : (a.val : ℤ) < b.val := by exact_mod_cast (Fin.lt_def.mp hab)
    have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨c, hc⟩ := Formalism.GradedWeylDivisibility.hwLine ℂ N N le_rfl ν hν P hPmem hkill
  have he : extremal ℂ N lam = Formalism.GradedWeylDivisibility.hw ℂ (le_refl N) ν := rfl
  have heRow : IsWeightedHomogeneous (Formalism.GradedWeylDivisibility.rowW N N) (Formalism.GradedWeylDivisibility.hw ℂ (le_refl N) ν) ν := by
    have h := Formalism.GradedWeylDivisibility.hwRowWeight ℂ N N le_rfl ν hν
    have hr : (Formalism.GradedWeylDivisibility.rowNu (r := N) ν) = ν := by
      funext a; simp [Formalism.GradedWeylDivisibility.rowNu, a.isLt]
    rwa [hr] at h
  have hsub : P.support ⊆ s.support := fun d hd => by
    rw [mem_support_iff] at hd ⊢
    rw [hP, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with h
    · exact hd
    · exact absurd rfl hd
  have hev : evalM 1 s = evalM 1 P := by
    unfold evalM
    rw [eval_eq, eval_eq]
    symm
    rw [Finset.sum_subset hsub (fun d _ hd => by rw [mem_support_iff, not_not] at hd; simp [hd])]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hw : Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) d = ν
    · rw [hP, coeff_weightedHomogeneousComponent, if_pos hw]
    · have hcol : Finsupp.weight (Formalism.GradedWeylDivisibility.colW N N) d = ν := hscol (mem_support_iff.mp hd)
      have hz : (∏ v ∈ d.support, ((1 : Matrix (Fin N) (Fin N) ℂ) v.1 v.2) ^ d v) = 0 := by
        by_contra hne
        exact hw ((evA_diag d hne).trans hcol)
      rw [hz, mul_zero, mul_zero]
  have hfse : Formalism.REAL.fockF s (Formalism.GradedWeylDivisibility.hw ℂ (le_refl N) ν) =
      Formalism.REAL.fockF P (Formalism.GradedWeylDivisibility.hw ℂ (le_refl N) ν) := by
    rw [evA_fock_right s, evA_fock_right P]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hw : Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) m = ν := heRow (mem_support_iff.mp hm)
    rw [hP, coeff_weightedHomogeneousComponent, if_pos hw]
  have hfce : ∀ e : MvPolynomial (Fin N × Fin N) ℂ,
      Formalism.REAL.fockF (c • e) e = c * Formalism.REAL.fockF e e := by
    intro e
    rw [evA_fock_right, evA_fock_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul]; ring
  have hFne : Formalism.REAL.fockF (Formalism.GradedWeylDivisibility.hw ℂ (le_refl N) ν) (Formalism.GradedWeylDivisibility.hw ℂ (le_refl N) ν) ≠ 0 := by
    have h := (Formalism.GradedWeylDivisibility.fockPos (Fin N × Fin N) _ (Formalism.GradedWeylDivisibility.hwNe ℂ N N le_rfl ν)).1
    intro h0; rw [h0] at h; simp at h
  unfold normFock
  rw [he, hev, hfse, hc, hfce, mul_div_assoc, div_self hFne, mul_one]
  unfold evalM
  rw [smul_eq_C_mul, eval_mul, eval_C]
  have h1 := evA_hw_one ν
  unfold evalM at h1
  rw [h1, mul_one]
end PI.WSF
