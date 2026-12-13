-- Prove2me | Theorems.hex_30.hex_34.Thm_RSSD_RLM_w_bdry_rep
-- name    : RSSD.RLM.w_bdry_rep
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.612414+00:00
-- url     : https://prove2.me/theorems/30345da1-4a5b-5457-bcfd-6eab3ea60b61
-- title:
--   Step RLM.w_bdry_rep in the proof of dirichlet_unique_upper
-- statement:
--   **Boundary representation** (P4 + P7, under the band hypothesis (B1)):
--   `w(x) = -∫ G(gpt s) (1 + f'(s)²) ∂₂w(gpt s) ds`, `G = Φ(·,x) - Φ(·,z)`, for `x` above `Γ_H`.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `w_bdry_rep (hu : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume) (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * φ t) (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H) (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb) (x z : R2) (hHx : H < x 1) (δ : ℝ) (hδ : 0 < δ) (hzf : ∀ s, z 1 + δ ≤ f s) (h0 : z 0 = x 0) : w x = -∫ s, (Phi k (gpt f s) x - Phi k (gpt f s) z) * (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD



















section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM



section P7
variable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h)
  (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
  (hH : IsHelmholtzOn (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
include hf hk hh hc hb hH hw



theorem w_bdry_rep (hu : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * φ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (x z : R2) (hHx : H < x 1) (δ : ℝ) (hδ : 0 < δ) (hzf : ∀ s, z 1 + δ ≤ f s) (h0 : z 0 = x 0) :
    w x = -∫ s, (Phi k (gpt f s) x - Phi k (gpt f s) z) *
        (((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) := by sorry

end P7

end RLM

end
























end RSSD
