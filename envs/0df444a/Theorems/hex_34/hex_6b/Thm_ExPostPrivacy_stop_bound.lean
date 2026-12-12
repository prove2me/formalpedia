-- Prove2me | Theorems.hex_34.hex_6b.Thm_ExPostPrivacy_stop_bound
-- name    : ExPostPrivacy.stop_bound
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:52:10.13456+00:00
-- url     : https://prove2.me/theorems/346b9b98-fa0a-5f8c-8e5a-82de88a72d76
-- title:
--   Report the stopping index and the prefix
-- statement:
--   Any everywhere-finite measurable causal stop transfers a simultaneous prefix certificate to the full stopped report with the same failure allowance.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Corollary 3.7 and Proposition 4.2, transfer exercise

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem stop_bound {X : Type} {d : ℕ} (adj : X → X → Prop) (M : X → Measure (Trace d))
    (e : ℕ → ℝ) (δ : ℝ) (hm : PrefixBound adj M e δ) (s : Stop d) :
    Certified adj (fun x => (M x).map s.observe) (fun y => e y.1) δ := by sorry

end ExPostPrivacy
