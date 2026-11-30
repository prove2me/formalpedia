-- Prove2me | solution 1 for LogSobolev.deriv_deriv_gPlus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:11:58.285172+00:00
-- url     : https://prove2.me/submissions/c2670123-58db-4ef6-a7a5-6a78f7b6623e

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_93.hex_32.Thm_LogSobolev_deriv_gPlus
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.phi_zero

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : -1 < t) : deriv (deriv gPlus) t = 1 / (1 + t) := by
  have h : 0 < 1 + t := by linarith
  have hdiff : (fun s => deriv gPlus s) =ᶠ[𝓝 t] (fun s => log (1 + s) + 1) := by
    have hopen : Ioi (-1 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    filter_upwards [hopen] with s hs
    exact deriv_gPlus hs
  rw [Filter.EventuallyEq.deriv_eq hdiff]
  have h1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have hlog_diff : DifferentiableAt ℝ (fun s => log (1 + s)) t := (differentiableAt_log h.ne').comp t h1
  have h_deriv_add : deriv (fun s => log (1 + s) + 1) t =
      deriv (fun s => log (1 + s)) t + deriv (fun _ => (1 : ℝ)) t :=
    deriv_add hlog_diff (differentiableAt_const 1)
  rw [h_deriv_add]
  simp only [deriv_const, add_zero]
  rw [deriv.log h1 h.ne']
  have d1 : deriv (fun s => 1 + s) t = 1 := by
    have hd : HasDerivAt (fun s => 1 + s) 1 t := by
      simpa [id] using (hasDerivAt_id t).const_add (1 : ℝ)
    exact hd.deriv
  rw [d1]
end LogSobolev
