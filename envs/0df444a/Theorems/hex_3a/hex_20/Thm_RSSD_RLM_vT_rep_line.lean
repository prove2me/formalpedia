-- Prove2me | Theorems.hex_3a.hex_20.Thm_RSSD_RLM_vT_rep_line
-- name    : RSSD.RLM.vT_rep_line
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.179829+00:00
-- url     : https://prove2.me/theorems/3a2015da-a4a7-5ea5-b3c6-0c6fa5421e5f
-- title:
--   Step RLM.vT_rep_line in the proof of dirichlet_unique_upper
-- statement:
--   **P4 for the truncated field**: for `x` above `Γ_b` and any `z` below it,
--   `∫_{Γ_b} (vT ∂₂G - G ∂₂vT) = vT(x)` with `G = Φ(·,x) - Φ(·,z)`.
--
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `vT_rep_line (k : ℝ) (hk : 0 < k) (h A b : ℝ) (hA : 0 ≤ A) (hb : h + 1 ≤ b) (φ : ℝ → ℂ) (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (x z : R2) (hx : b < x 1) (hz : z 1 < b) : ∫ t, GF (vT k h A φ) (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = vT k h A φ x `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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




theorem vT_rep_line (k : ℝ) (hk : 0 < k) (h A b : ℝ) (hA : 0 ≤ A) (hb : h + 1 ≤ b) (φ : ℝ → ℂ)
    (hφ : AEStronglyMeasurable φ volume) (M : ℝ) (hM : ∀ t, ‖φ t‖ ≤ M) (x z : R2) (hx : b < x 1)
    (hz : z 1 < b) :
    ∫ t, GF (vT k h A φ) (fun y => Phi k y x - Phi k y z) (pt 0 1) (pt t b) = vT k h A φ x := by sorry

end RLM

end




























end RSSD
