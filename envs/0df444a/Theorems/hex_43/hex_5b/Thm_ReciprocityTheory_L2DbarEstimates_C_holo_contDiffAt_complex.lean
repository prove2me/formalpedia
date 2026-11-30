-- Prove2me | Theorems.hex_43.hex_5b.Thm_ReciprocityTheory_L2DbarEstimates_C_holo_contDiffAt_complex
-- name    : ReciprocityTheory.L2DbarEstimates.C.holo_contDiffAt_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T14:27:18.806471+00:00
-- url     : https://prove2.me/theorems/435b32cb-fcfe-57dd-87dc-bb7ce35517e2
-- title:
--   C: holo cont Diff At complex
-- statement:
--   The C construction uses the holo cont Diff At complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/HoloContDiffAtComplex.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/HoloContDiffAtComplex.lean#L27-L29

import Definitions.hex_a5.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExistsClmOfI
import Definitions.hex_93.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloContDiffAtComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open Metric Set Filter Topology Complex
open scoped ContDiff

theorem ReciprocityTheory.L2DbarEstimates.C.holo_contDiffAt_complex {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    {x : EuclideanSpace ℂ (Fin n)} (hx : x ∈ Ω) (k : ℕ) : ContDiffAt ℂ k f x := by sorry
