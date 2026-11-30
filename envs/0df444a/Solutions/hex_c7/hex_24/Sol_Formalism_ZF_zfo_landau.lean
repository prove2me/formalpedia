-- Prove2me | solution 1 for Formalism.ZF.zfo_landau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T11:56:33.696593+00:00
-- url     : https://prove2.me/submissions/ca39c87e-ad18-456a-8c7f-651a99bde170

import Definitions.hex_56.hex_ef.Def_Formalism_ZeroFreeRegion_SmallHeightLogDeriv
import Definitions.hex_05.hex_48.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZfoTermReNonneg
import Theorems.hex_d5.hex_c0.Thm_Formalism_ZF_zfo_zero_re_lt
import Theorems.hex_75.hex_12.Thm_Formalism_ZF_zfo_term_re_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Metric
noncomputable section
open Formalism Formalism.ZF
namespace Formalism.ZF
theorem _root_.solution (hLL : LandauLocal) {σ τ M : ℝ} (hσ : 1 < σ) (hM : 1 ≤ M)
    (hdiff : DifferentiableOn ℂ riemannZeta (closedBall ((σ : ℂ) + τ * I) (1 / 2)))
    (hbd : ∀ w ∈ closedBall ((σ : ℂ) + τ * I) (1 / 2),
      ‖riemannZeta w‖ ≤ M * ‖riemannZeta ((σ : ℂ) + τ * I)‖) :
    ∃ S : ℝ, 0 ≤ S ∧
      (-(deriv riemannZeta ((σ : ℂ) + τ * I) / riemannZeta ((σ : ℂ) + τ * I))).re
        ≤ 144 * Real.log M - S ∧
      ∀ β : ℝ, riemannZeta ((β : ℂ) + τ * I) = 0 → σ - β ≤ 1 / 6 → 1 / (σ - β) ≤ S := by
  set s : ℂ := (σ : ℂ) + τ * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hs0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hsre]; exact hσ)
  obtain ⟨Z, m, hZ, hm, -, hbound⟩ := hLL riemannZeta s (1 / 2) M (by norm_num) hM hdiff hs0 hbd
  have hZre : ∀ ρ ∈ Z, ρ.re < s.re := fun ρ hρ => by
    rw [hsre]; exact zfo_zero_re_lt hσ ((hZ ρ).1 hρ).2
  refine ⟨∑ ρ ∈ Z, ((m ρ : ℂ) / (s - ρ)).re,
    Finset.sum_nonneg (fun ρ hρ => zfo_term_re_nonneg _ (hZre ρ hρ)), ?_, ?_⟩
  · have hb := hbound s (Metric.mem_closedBall_self (by norm_num)) hs0
    have hw := (abs_le.1 ((Complex.abs_re_le_norm _).trans hb)).1
    rw [Complex.sub_re, Complex.re_sum] at hw
    rw [Complex.neg_re]
    have h72 : 72 * Real.log M / (1 / 2) = 144 * Real.log M := by ring
    linarith
  · intro β hβ hβσ
    set ρ : ℂ := (β : ℂ) + τ * I with hρ
    have hρre : ρ.re = β := by simp [hρ]
    have hβlt : β < σ := by
      have := zfo_zero_re_lt hσ hβ
      rwa [hρre] at this
    have hdiff' : s - ρ = ((σ - β : ℝ) : ℂ) := by
      rw [hs, hρ]; push_cast; ring
    have hρZ : ρ ∈ Z := by
      rw [hZ]
      refine ⟨?_, hβ⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← neg_sub, norm_neg, hdiff', Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hterm : ((m ρ : ℂ) / (s - ρ)).re = (m ρ : ℝ) / (σ - β) := by
      rw [hdiff', ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    calc 1 / (σ - β) ≤ (m ρ : ℝ) / (σ - β) :=
          (div_le_div_iff_of_pos_right (by linarith)).2 (by exact_mod_cast hm ρ hρZ)
      _ = ((m ρ : ℂ) / (s - ρ)).re := hterm.symm
      _ ≤ ∑ ρ' ∈ Z, ((m ρ' : ℂ) / (s - ρ')).re :=
          Finset.single_le_sum (f := fun ρ' => ((m ρ' : ℂ) / (s - ρ')).re)
            (fun ρ' hρ' => zfo_term_re_nonneg _ (hZre ρ' hρ')) hρZ
end Formalism.ZF
