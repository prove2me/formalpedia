-- Prove2me | solution 1 for ElliottHalberstam.LSeries_logMul_iterate_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:49.315237+00:00
-- url     : https://prove2.me/submissions/e5d1d433-2820-4156-81cb-bb4b2b0de92d

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

section
open Finset LSeries Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The derivative of the `L`-series of `(log)^i f`. -/
theorem hasDerivAt_LSeries_logMul_iterate {f : ℕ → ℂ} (i : ℕ) {s : ℂ}
    (h : abscissaOfAbsConv f < s.re) :
    HasDerivAt (fun z ↦ LSeries (logMul^[i] f) z) (-LSeries (logMul^[i + 1] f) s) s := by
  have h' := LSeries_hasDerivAt (f := logMul^[i] f) (s := s)
    (by rwa [LSeries.absicssaOfAbsConv_logPowMul])
  rwa [← Function.iterate_succ_apply' logMul i f] at h'

end ElliottHalberstam
end

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution {f g : ℕ → ℂ} (hf : abscissaOfAbsConv f ≤ 1)
    (hg : abscissaOfAbsConv g ≤ 1)
    (h0 : ∀ s : ℂ, 1 < s.re → LSeries (logMul g) s = LSeries f s * LSeries g s) :
    ∀ (m : ℕ) (s : ℂ), 1 < s.re → LSeries (logMul^[m + 1] g) s
      = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1] f) s * LSeries (logMul^[ij.2] g) s) := by
  intro m
  induction m with
  | zero => intro s hs; simpa using h0 s hs
  | succ m ih =>
    intro s hs
    have hs' : (1 : EReal) < (s.re : EReal) := by exact_mod_cast hs
    have hfs : abscissaOfAbsConv f < s.re := lt_of_le_of_lt hf hs'
    have hgs : abscissaOfAbsConv g < s.re := lt_of_le_of_lt hg hs'
    have hopen : ∀ᶠ z in 𝓝 s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have hL : HasDerivAt (fun z ↦ LSeries (logMul^[m + 1] g) z)
        (-LSeries (logMul^[m + 1 + 1] g) s) s := hasDerivAt_LSeries_logMul_iterate (m + 1) hgs
    have hR : HasDerivAt (fun z ↦ ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1] f) z * LSeries (logMul^[ij.2] g) z))
        (∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (-LSeries (logMul^[ij.1 + 1] f) s * LSeries (logMul^[ij.2] g) s
            + LSeries (logMul^[ij.1] f) s * -LSeries (logMul^[ij.2 + 1] g) s)) s :=
      HasDerivAt.fun_sum fun ij _ ↦ ((hasDerivAt_LSeries_logMul_iterate ij.1 hfs).mul
        (hasDerivAt_LSeries_logMul_iterate ij.2 hgs)).const_mul _
    have heq := hL.unique (hR.congr_of_eventuallyEq (hopen.mono fun z hz ↦ ih z hz))
    have hP := sum_antidiagonal_choose_succ_mul (R := ℂ)
      (fun i j ↦ LSeries (logMul^[i] f) s * LSeries (logMul^[j] g) s) m
    have hsymm : ∑ ij ∈ antidiagonal m, (m.choose ij.2 : ℂ)
          * (LSeries (logMul^[ij.1 + 1] f) s * LSeries (logMul^[ij.2] g) s)
        = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1 + 1] f) s * LSeries (logMul^[ij.2] g) s) :=
      sum_congr rfl fun ij hij ↦ by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    rw [hP, hsymm, ← sum_add_distrib, neg_eq_iff_eq_neg.1 heq, ← sum_neg_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
