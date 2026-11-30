-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.iterated_one_respect_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:56:43.976954+00:00
-- url     : https://prove2.me/submissions/b895abd0-cc6d-4a25-86a9-4935e6713da3

import Mathlib
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction
import Theorems.hex_53.hex_4f.Thm_DirectedGlobalMincut_Sampling_iterated_expected_crossings
import Theorems.hex_ad.hex_a5.Thm_DirectedGlobalMincut_Sampling_one_respect_of_expected_crossings

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (S : Finset (Fin n))
    (hS : IsRootedCut r S) :
    2 - ∑ e ∈ G.enteringArcs S, q e - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) ≤
      ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
        (if OneRespects G T S then 1 else 0) := by
  have hsupp := (iterated_marginal_contraction G r q κ hκT hκE T₀ hT₀ t).1
  have hE := (iterated_expected_crossings G r q hq κ hκT hκE T₀ hT₀ t S).2
  have h1 := one_respect_of_expected_crossings G r _ hsupp S hS
  linarith
