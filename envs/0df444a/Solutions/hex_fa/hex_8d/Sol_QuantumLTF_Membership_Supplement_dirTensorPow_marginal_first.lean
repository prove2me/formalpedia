-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.dirTensorPow_marginal_first
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T10:07:36.575633+00:00
-- url     : https://prove2.me/submissions/125b35ca-eda9-4535-b000-607def47515c

import Mathlib
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_7f.hex_8c.Def_Section5Verified_Section5GridPhaseMatchesQEX

import Theorems.hex_a0.hex_81.Thm_QuantumLTF_Membership_Supplement_dirTensorPow_state
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement
theorem solution
    {n : ℕ} (s m k : ℕ) (hn : n ≤ 2^s)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (x y : Fin m → Qubits s) :
    (∑ z : Fin k → Qubits s,
       dirTensorPow s (m+k) w (flatReg (m+k) s (Fin.append x z)) (flatReg (m+k) s (Fin.append y z))) =
      dirTensorPow s m w (flatReg m s x) (flatReg m s y) := by
  classical
  have entry (l : ℕ) (u v : Fin l → Qubits s) :
      dirTensorPow s l w (flatReg l s u) (flatReg l s v) =
        ∏ i : Fin l, dirAmp s w (u i) * dirAmp s w (v i) := by
    have hu : splitReg l s (flatReg l s u) = u := (section5_register_equiv l s).symm_apply_apply _
    have hv : splitReg l s (flatReg l s v) = v := (section5_register_equiv l s).symm_apply_apply _
    simp only [dirTensorPow,Matrix.of_apply,hu,hv]
  have hs : ∑ z : Fin k → Qubits s, dirTensorPow s k w (flatReg k s z) (flatReg k s z) = 1 := by
    have ht := (dirTensorPow_state (K := k) hn w hw).2.1
    unfold Matrix.trace at ht
    change (∑ z : Qubits (k*s), dirTensorPow s k w z z) = 1 at ht
    rw [← Equiv.sum_comp (section5_register_equiv k s)
      (fun z => dirTensorPow s k w z z)] at ht
    exact ht
  have hfac (z : Fin k → Qubits s) :
      dirTensorPow s (m+k) w (flatReg (m+k) s (Fin.append x z)) (flatReg (m+k) s (Fin.append y z)) =
        dirTensorPow s m w (flatReg m s x) (flatReg m s y) *
          dirTensorPow s k w (flatReg k s z) (flatReg k s z) := by
    simp only [entry,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  simp_rw [hfac]
  rw [← Finset.mul_sum,hs,mul_one]
