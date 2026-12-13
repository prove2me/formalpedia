-- Prove2me | Theorems.hex_21.hex_5d.Thm_RSSD_RLN_V_helm
-- name    : RSSD.RLN.V_helm
-- status  : Open
-- author  : @もち
-- created : 2026-12-13T13:13:53.494472+00:00
-- url     : https://prove2.me/theorems/215d5a49-ddd6-5d9e-b1db-a4bd9252fec8
-- title:
--   Step RLN.V_helm in the proof of dirichlet_unique_upper
-- statement:
--   Intermediate lemma in the proof of uniqueness for the Dirichlet problem for the Helmholtz equation above a rough surface, with hypotheses and conclusion exactly as in the Lean statement `V_helm : IsHelmholtzOn {x : R2 | a < x 1 ∧ x 1 < b} k (V k c0 f c) `. All objects are those of the module RSSD_core and RoughSurfaceScattering.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Definitions.hex_6d.hex_71.Def_RSSD_core

namespace RSSD





























section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2n

namespace RLN

attribute [local instance] instBS2n





















section VF
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 a b : ℝ)
  (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < a)
  (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)



include hk hf hlo hhi hc0 ha hc hMc in
theorem V_helm : IsHelmholtzOn {x : R2 | a < x 1 ∧ x 1 < b} k (V k c0 f c) := by sorry


end VF

end RLN

end














end RSSD
