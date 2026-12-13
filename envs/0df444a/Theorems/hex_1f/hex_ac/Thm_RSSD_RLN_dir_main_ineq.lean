-- Prove2me | Theorems.hex_1f.hex_ac.Thm_RSSD_RLN_dir_main_ineq
-- name    : RSSD.RLN.dir_main_ineq
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:54.511178+00:00
-- url     : https://prove2.me/theorems/1fac93a3-d283-5ed5-bb6e-fe3835d623b7
-- title:
--   Step RLN.dir_main_ineq in the proof of dirichlet_unique_upper
-- statement:
--   **Main inequality for the Dirichlet problem** in the shape of `lemma32_ginf`, with the
--   side terms of the Rellich and Green identities on `x₁ = ±A` kept explicit.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `dir_main_ineq (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw) (hH : IsHelmholtzOn (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0) (hu : ℝ) (ψ : ℝ → ℂ) (hψ : MemLp ψ ⊤ volume) (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * ψ t) (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H) (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb) (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) : ∃ C Cs M : ℝ, 0 ≤ C ∧ 0 ≤ Cs ∧ (∀ s, ‖((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)‖ ≤ M) ∧ Continuous (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) ∧ ∀ A, 0 ≤ A → ∫ t in Icc (-A) A, ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖ ^ 2 ≤ C * (∫ s in (Icc (-A) A)ᶜ, (∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) ^ 2) + C * (∫ s in Icc (-A) A, ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) - ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) * ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) + Cs * (‖(∫ y in f A..(H + 1), RLM.RP (fun y => conj (w y)) w (pt A y)) - (∫ y in f (-A)..(H + 1), RLM.RP (fun y => conj (w y)) w (pt (-A) y))‖ + k * ‖(∫ y in f A..(H + 1), RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt A y)) - (∫ y in f (-A)..(H + 1), RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt (-A) y))‖) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD

































section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN









theorem dir_main_ineq (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ)
    (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (hb : IsBC1On (stripPlus f h) w Dw) (hH : IsHelmholtzOn (Dplus f) k w)
    (hw : ∀ s, w (gpt f s) = 0)
    (hu : ℝ) (ψ : ℝ → ℂ) (hψ : MemLp ψ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * ψ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) :
    ∃ C Cs M : ℝ, 0 ≤ C ∧ 0 ≤ Cs ∧
      (∀ s, ‖((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)‖ ≤ M) ∧
      Continuous (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) ∧
      ∀ A, 0 ≤ A →
      ∫ t in Icc (-A) A, ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖ ^ 2 ≤
        C * (∫ s in (Icc (-A) A)ᶜ, (∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) *
          ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) ^ 2) +
        C * (∫ s in Icc (-A) A,
          ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) -
            ∫ t in Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) *
              ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) *
          ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖((1 + deriv f t ^ 2 : ℝ) : ℂ) * Dw (gpt f t) (pt 0 1)‖) +
        Cs * (‖(∫ y in f A..(H + 1), RLM.RP (fun y => conj (w y)) w (pt A y)) -
              (∫ y in f (-A)..(H + 1), RLM.RP (fun y => conj (w y)) w (pt (-A) y))‖ +
          k * ‖(∫ y in f A..(H + 1), RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt A y)) -
              (∫ y in f (-A)..(H + 1), RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt (-A) y))‖) := by sorry

end RLN

end










end RSSD
