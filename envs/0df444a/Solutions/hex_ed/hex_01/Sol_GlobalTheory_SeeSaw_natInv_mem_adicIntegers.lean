-- Prove2me | solution 1 for GlobalTheory.SeeSaw.natInv_mem_adicIntegers
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:35:01.341974+00:00
-- url     : https://prove2.me/submissions/cc31bce2-cc6c-4290-92ba-f3d1d0ab07ad

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
set_option autoImplicit false
open NumberField IsDedekindDomain

theorem solution (F : Type) [Field F] [NumberField F] (T : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (h : ((T : ℕ) : 𝓞 F) ∉ v.asIdeal) :
    algebraMap F (v.adicCompletion F) ((T : F)⁻¹) ∈ v.adicCompletionIntegers F := by
  have hv : v.valuation F (T : F) = 1 := by
    have hh := (v.valuation_eq_one_iff_notMem (K := F)).mpr h
    simpa only [map_natCast] using hh
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v (↑((T : F)⁻¹) : v.adicCompletion F) ≤ 1
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', map_inv₀, hv, inv_one]
