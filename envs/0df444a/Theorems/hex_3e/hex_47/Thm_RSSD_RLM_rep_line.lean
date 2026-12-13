-- Prove2me | Theorems.hex_3e.hex_47.Thm_RSSD_RLM_rep_line
-- name    : RSSD.RLM.rep_line
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.089768+00:00
-- url     : https://prove2.me/theorems/3e47a665-9330-5f6d-860a-374d9aa70531
-- title:
--   Step RLM.rep_line in the proof of dirichlet_unique_upper
-- statement:
--   **Representation on a line** (P4): an upward radiating field with the half-plane
--   representation on `Γ_b`, tested against `Φ(·,x) - Φ(·,z)` with `x` above and `z` below `Γ_b`.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `rep_line (k : ℝ) (hk : 0 < k) (h b C CV : ℝ) (hb : h < b) (C0 : 0 ≤ C) (V : R2 → ℂ) (hV : ContDiffOn ℝ 2 V {y : R2 | h < y 1}) (hVH : IsHelmholtzOn {y : R2 | h < y 1} k V) (sV : SommUp k b C V) (hrep : ∀ x : R2, b < x 1 → V x = 2 * ∫ s, dPhi_dy2 k x (pt s b) * V (pt s b)) (hdec : ∀ s : ℝ, ‖V (pt s b)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)) ∧ ‖fderiv ℝ V (pt s b) (pt 0 1)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ))) (x z : R2) (hx : b < x 1) (hz : z 1 < b) : ∫ t, GF V (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = V x `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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















theorem rep_line (k : ℝ) (hk : 0 < k) (h b C CV : ℝ) (hb : h < b) (C0 : 0 ≤ C) (V : R2 → ℂ)
    (hV : ContDiffOn ℝ 2 V {y : R2 | h < y 1}) (hVH : IsHelmholtzOn {y : R2 | h < y 1} k V)
    (sV : SommUp k b C V)
    (hrep : ∀ x : R2, b < x 1 → V x = 2 * ∫ s, dPhi_dy2 k x (pt s b) * V (pt s b))
    (hdec : ∀ s : ℝ, ‖V (pt s b)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)) ∧
      ‖fderiv ℝ V (pt s b) (pt 0 1)‖ ≤ CV * (1 + |s|) ^ (-(3/2:ℝ)))
    (x z : R2) (hx : b < x 1) (hz : z 1 < b) :
    ∫ t, GF V (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = V x := by sorry

end RLM

end





























end RSSD
