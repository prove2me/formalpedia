-- Prove2me | Theorems.hex_2f.hex_ed.Thm_GlobalTheory_MixPolar_adjugate_isHomogeneous
-- name    : GlobalTheory.MixPolar.adjugate_isHomogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:52:30.755351+00:00
-- url     : https://prove2.me/theorems/2fedabc5-8426-5b78-a6a7-7d6038aec55a
-- title:
--   Mix Polar: adjugate is Homogeneous
-- statement:
--   The Mix Polar construction uses the adjugate is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctional.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctional.lean#L43-L57

import Mathlib
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctional
import Theorems.hex_59.hex_b2.Thm_GlobalTheory_Harm_adjugate_isHomogeneous
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.MixPolar
variable {κ : Type} [Fintype κ] {D : ℕ}
omit [Fintype κ]

theorem GlobalTheory.MixPolar.adjugate_isHomogeneous (P : Matrix (Fin (D + 1)) (Fin (D + 1)) (MvPolynomial κ ℂ))
    (hP : ∀ i j, (P i j).IsHomogeneous 1) (i j : Fin (D + 1)) : (P.adjugate i j).IsHomogeneous D := by sorry
