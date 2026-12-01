-- Prove2me | solution 1 for ExactDFT.sharpUpperBound_iff_uniform_slack
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-01T03:03:58.079616+00:00
-- url     : https://prove2.me/submissions/30c0e6c0-b023-4dcc-b19f-4111705d1da4

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

section -- DFTEndpointSlack


namespace ExactDFT

open Filter
open scoped Topology

theorem sharp_equiv_uniform_checked :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) * Real.sqrt (1 + Real.logb 2 (n : ℝ))) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) *
            (1 + Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2 + ε)) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro ε hε n hn
    obtain ⟨s,p,hp,hs⟩ := h n hn
    refine ⟨s,p,hp,hs.trans ?_⟩
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hN
    rw [Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro n hn
    classical
    let feasible (s : ℕ) := ∃ p : Circuit ℂ (Fin n) (Fin n) s, p.matrix = dftMatrix n
    have hex : ∃ s, feasible s := by
      obtain ⟨s,p,hp,_⟩ := h 1 (by norm_num) n hn
      exact ⟨s,p,hp⟩
    let T := Nat.find hex
    obtain ⟨p,hp⟩ : feasible T := Nat.find_spec hex
    let b := 1 + Real.logb 2 (n : ℝ)
    let bound : ℝ → ℝ := fun ε => C * (n : ℝ) * b ^ ((1 : ℝ)/2 + ε)
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hN
    have hb : b ≠ 0 := by dsimp [b]; linarith
    have hcont : ContinuousAt bound 0 := by
      have hp : ContinuousAt (fun t : ℝ => b ^ t) ((1 : ℝ)/2 + 0) :=
        Real.continuousAt_const_rpow hb
      exact continuousAt_const.mul (hp.comp (continuousAt_const.add continuousAt_id))
    have eventuallyBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (T : ℝ) ≤ bound ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨s,q,hq,hs⟩ := h ε hε n hn
      have hmin : T ≤ s := Nat.find_min' hex (show feasible s from ⟨q,hq⟩)
      exact (show (T : ℝ) ≤ s by exact_mod_cast hmin).trans hs
    have ht : Tendsto bound (𝓝[>] (0 : ℝ)) (𝓝 (bound 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlimit : (T : ℝ) ≤ bound 0 := ge_of_tendsto ht eventuallyBound
    exact ⟨T,p,hp,by simpa only [bound,b,add_zero,← Real.sqrt_eq_rpow] using hlimit⟩

end ExactDFT

end

namespace ExactDFT

theorem _root_.solution :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) * Real.sqrt (1 + Real.logb 2 (n : ℝ))) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 2 ≤ n →
      ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
        p.matrix = dftMatrix n ∧
          (s : ℝ) ≤ C * (n : ℝ) *
            (1 + Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2 + ε)) := sharp_equiv_uniform_checked

end ExactDFT
