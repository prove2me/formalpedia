-- Prove2me | solution 1 for ElliottHalberstam.LSeriesSummable_vmLog
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:56.277134+00:00
-- url     : https://prove2.me/submissions/7ac1337b-f6a2-4de9-98e4-f668af674bc8

import Mathlib
import Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- `(log)^j f` in closed form. -/
theorem logMul_iterate_apply (f : ℕ → ℂ) (j n : ℕ) :
    logMul^[j] f n = ((Real.log n : ℝ) : ℂ) ^ j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', logMul, ih, Complex.natCast_log, pow_succ]; ring

end ElliottHalberstam
end

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (vmLog k χ) s := by
  set f : ℕ → ℂ := (fun n : ℕ ↦ χ n) * (fun n : ℕ ↦ (Λ n : ℂ)) with hf
  have hfabs : LSeries.abscissaOfAbsConv f ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simpa using hy)
  have h : LSeriesSummable (LSeries.logMul^[k] f) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (by rw [LSeries.absicssaOfAbsConv_logPowMul]; exact lt_of_le_of_lt hfabs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 h
  rw [logMul_iterate_apply, hf, Pi.mul_apply, vmLog, mul_comm]
