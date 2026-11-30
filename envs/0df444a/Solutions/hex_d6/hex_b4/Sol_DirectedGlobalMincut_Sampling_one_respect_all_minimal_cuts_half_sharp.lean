-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_all_minimal_cuts_half_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:13:32.799275+00:00
-- url     : https://prove2.me/submissions/9043f5bb-8117-4c6c-9a39-79712c97c996

import Mathlib
import Theorems.hex_4a.hex_76.Thm_DirectedGlobalMincut_Sampling_one_respect_all_minimal_cuts_sharp

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : n ^ 2 ≤ 2 ^ t) :
    ∑ T, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T).toReal *
      (if ∃ S, IsRootedMinimum G w r S ∧ (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧
          ¬ OneRespects G T S then 1 else 0) ≤ 1 / 2 := by
  refine (one_respect_all_minimal_cuts_sharp G r w hw q κ hκT hκE hq T₀ hT₀ t).trans ?_
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Fin.pos r)
  have ht' : (n : ℝ) ^ 2 ≤ 2 ^ t := by exact_mod_cast ht
  have hp : (0 : ℝ) < 2 ^ t := by positivity
  have e : ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 / 2 ^ t := by
    rw [inv_pow]; field_simp
  rw [e, div_le_iff₀ hp]
  nlinarith
