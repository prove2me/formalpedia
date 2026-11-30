-- Prove2me | solution 1 for LogSobolev.deriv_deriv_gMinus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:05.133715+00:00
-- url     : https://prove2.me/submissions/72c9058d-ff30-44e1-b707-940176bff371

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
import Theorems.hex_00.hex_42.Thm_LogSobolev_deriv_gMinus
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.phi_zero

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t < 1) : deriv (deriv gMinus) t = 1 / (1 - t) := by
  have h : 0 < 1 - t := by linarith
  have hdiff : (fun s => deriv gMinus s) =ᶠ[𝓝 t] (fun s => -log (1 - s) - 1) := by
    have hopen : Iio (1 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht
    filter_upwards [hopen] with s hs
    exact deriv_gMinus hs
  rw [Filter.EventuallyEq.deriv_eq hdiff]
  have h1 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have hlog_diff : DifferentiableAt ℝ (fun s => log (1 - s)) t := (differentiableAt_log h.ne').comp t h1
  have h_deriv_sub : deriv (fun s => -log (1 - s) - 1) t =
      deriv (fun y => -log (1 - y)) t - deriv (fun _ => (1 : ℝ)) t :=
    deriv_sub hlog_diff.neg (differentiableAt_const 1)
  rw [h_deriv_sub]
  simp only [deriv_const, sub_zero]
  have hd_neg : deriv (fun y => -log (1 - y)) t = -deriv (fun s => log (1 - s)) t :=
    hlog_diff.hasDerivAt.neg.deriv
  rw [hd_neg, deriv.log h1 h.ne']
  have d1 : deriv (fun s => 1 - s) t = -1 := by
    have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa [id] using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hd.deriv
  rw [d1]
  ring
end LogSobolev
