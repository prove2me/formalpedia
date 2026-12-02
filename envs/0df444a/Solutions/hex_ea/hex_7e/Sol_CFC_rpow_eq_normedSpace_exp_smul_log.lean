-- Prove2me | solution 1 for CFC.rpow_eq_normedSpace_exp_smul_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:01.805602+00:00
-- url     : https://prove2.me/submissions/1262cff6-4225-413f-806a-59d615ccd584

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv

set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace CFC
theorem _root_.solution {a : B ℋ} (ha : IsStrictlyPositive a) (s : ℝ) :
    CFC.rpow a s = NormedSpace.exp (s • CFC.log a) := by
  have hclog : ContinuousOn Real.log (spectrum ℝ a) :=
    fun x hx => (Real.continuousAt_log (ne_of_gt (ha.spectrum_pos hx))).continuousWithinAt
  have hcg : ContinuousOn (fun x : ℝ => s * Real.log x) (spectrum ℝ a) :=
    continuousOn_const.mul hclog
  rw [← CFC.real_exp_eq_normedSpace_exp (a := s • CFC.log a)]
  have h1 : s • CFC.log a = cfc (fun x : ℝ => s * Real.log x) a := by
    rw [CFC.log, ← cfc_smul s Real.log a hclog]; simp only [smul_eq_mul]
  rw [h1, ← cfc_comp Real.exp (fun x : ℝ => s * Real.log x) a (hf := hcg)]
  rw [show CFC.rpow a s = cfc (fun x : ℝ => x ^ s) a from CFC.rpow_eq_cfc_real]
  apply cfc_congr
  intro x hx
  have hxpos : 0 < x := ha.spectrum_pos hx
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hxpos s, mul_comm]
end CFC
