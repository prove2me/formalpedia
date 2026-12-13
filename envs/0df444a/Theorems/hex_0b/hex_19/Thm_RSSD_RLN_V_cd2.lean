-- Prove2me | Theorems.hex_0b.hex_19.Thm_RSSD_RLN_V_cd2
-- name    : RSSD.RLN.V_cd2
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.82109+00:00
-- url     : https://prove2.me/theorems/0b19c463-d568-5e58-8ed9-530a0c7caad1
-- title:
--   Step RLN.V_cd2 in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_cd2 : ContDiffOn ℝ 2 (V k c0 f c) (Dplus f) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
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










section VD
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hd : Differentiable ℝ f) (B : ℝ)
  (hB : ∀ t, |deriv f t| ≤ B) (lo hi c0 : ℝ)
  (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo)
  (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)

include hk hd hB hlo hhi hc0 hc hMc in
theorem V_cd2 : ContDiffOn ℝ 2 (V k c0 f c) (Dplus f) := by sorry


end VD


end RLN

end








end RSSD
