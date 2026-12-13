-- Prove2me | Theorems.hex_44.hex_ac.Thm_RefractedLevy2010_Bridges_mittagLefflerRealLaplace
-- name    : RefractedLevy2010.Bridges.mittagLefflerRealLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:09:52.359665+00:00
-- url     : https://prove2.me/theorems/44ac9657-5e88-5fde-9ec1-7c1fcd6f1d8b
-- title:
--   Exact real Laplace transform of the Mittag-Leffler profile
-- statement:
--   Absolute integrals form a summable geometric series, allowing termwise integration and exact summation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter Real NNReal RefractedLevy2010
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.mittagLefflerRealLaplace (β c θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (h : |c| < θ^β) :
    IntegrableOn (fun t => exp (-θ*t)*mittagLeffler β (-c*t^β)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ),exp (-θ*t)*mittagLeffler β (-c*t^β)) =
      θ⁻¹ * (1+c/(θ^β))⁻¹  := by sorry
