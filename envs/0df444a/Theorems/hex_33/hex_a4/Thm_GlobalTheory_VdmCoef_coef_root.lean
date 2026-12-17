-- Prove2me | Theorems.hex_33.hex_a4.Thm_GlobalTheory_VdmCoef_coef_root
-- name    : GlobalTheory.VdmCoef.coef_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:14:25.820404+00:00
-- url     : https://prove2.me/theorems/33a40b2f-8b98-557f-89af-636d18bfd013
-- title:
--   Vdm Coef: coef root
-- statement:
--   The Vdm Coef construction uses the coef root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeBoundaryTermSumIdentity.lean#L163-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeBoundaryTermSumIdentity.lean#L163-L183

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeBoundaryTermSumIdentity
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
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
open GlobalTheory GlobalTheory.VdmCoef
variable {ι : Type} [Fintype ι] {r : ι → ℕ}
variable {I : Type} [Fintype I] {c : I → ℝ} {n : I → (Σ a, Fin (r a)) → ℝ}

theorem GlobalTheory.VdmCoef.coef_root (h : ∀ x : (Σ a, Fin (r a)) → ℝ,
      ∑ j, c j * (∑ z, n j z * x z) ^ Fintype.card (Σ a, Low (r a)) = ∏ t, root x t)
    (θ : (Σ a, Fin (r a)) → ℝ) (t : Σ a, Low (r a)) :
    ∑ j, c j * ∏ s ∈ Finset.univ.erase (some t), ∑ z, n j z * rootDiag θ z s =
      root θ t * (∑ j, c j * ∏ t', root (n j) t') / 2 := by sorry
