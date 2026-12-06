-- Prove2me | Theorems.hex_10.hex_49.Thm_GlobalTheory_CurveDens_quotGram_pyth_rankTwo
-- name    : GlobalTheory.CurveDens.quotGram_pyth_rankTwo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:12:30.41183+00:00
-- url     : https://prove2.me/theorems/10491cbc-3218-5e58-887d-f4aa0dbc7709
-- title:
--   Curve Dens: quot Gram pyth rank Two
-- statement:
--   The Curve Dens construction uses the quot Gram pyth rank Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMetricNormProductFormula.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMetricNormProductFormula.lean#L11-L45

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_26.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMetricNormProductFormula
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens

theorem GlobalTheory.CurveDens.quotGram_pyth_rankTwo (G : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) (hG : G.PosDef)
    (x : Fin 1 ⊕ Fin 1 → ℂ) (τ : ℂ) (v : Fin 1 → ℂ) (hv : v 0 = x (.inr 0)) :
    (form (quotGram G) v v).re * (form G (Sum.elim (fun _ => τ) 0) (Sum.elim (fun _ => τ) 0)).re =
      (form G x x).re * (form G (Sum.elim (fun _ => τ) 0) (Sum.elim (fun _ => τ) 0)).re -
        ‖form G x (Sum.elim (fun _ => τ) 0)‖ ^ 2 := by sorry
