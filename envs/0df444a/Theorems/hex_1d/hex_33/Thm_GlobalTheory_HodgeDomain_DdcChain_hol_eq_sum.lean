-- Prove2me | Theorems.hex_1d.hex_33.Thm_GlobalTheory_HodgeDomain_DdcChain_hol_eq_sum
-- name    : GlobalTheory.HodgeDomain.DdcChain.hol_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:48:06.65757+00:00
-- url     : https://prove2.me/theorems/1d33a8d6-3d6a-5c51-bb68-f2140d84d02f
-- title:
--   Ddc Chain: hol eq sum
-- statement:
--   The Ddc Chain construction uses the hol eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcCompositionLeviForm.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcCompositionLeviForm.lean#L27-L36

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_9f.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPfA
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcCompositionLeviForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.HodgeDomain.DdcChain
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.RGF ReciprocityTheory.L2DbarEstimates.Y Topology

theorem GlobalTheory.HodgeDomain.DdcChain.hol_eq_sum (n : ℕ) (D : V n →L[ℝ] ℂ) (c : V n) :
    (D c - Complex.I * D (Complex.I • c)) / 2 =
      ∑ k, (D (bas n k) - Complex.I * D (Complex.I • bas n k)) / 2 * c k := by sorry
