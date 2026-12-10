-- Prove2me | Theorems.hex_29.hex_80.Thm_GlobalTheory_RepBound_mdbar_lie
-- name    : GlobalTheory.RepBound.mdbar_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:30:09.228873+00:00
-- url     : https://prove2.me/theorems/2980a25b-22a5-5833-b1e4-6ad236f50fe5
-- title:
--   Rep Bound: mdbar lie
-- statement:
--   The Rep Bound construction uses the mdbar lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthPolynomialRepresentation.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthPolynomialRepresentation.lean#L112-L121

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_bf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernConnectionCurvaturePolyRepEvalStatement
import Definitions.hex_a8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthPolynomialRepresentation
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_GoodMetric_PolyRep_mdbar_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RepBound
variable {ι : Type} {m : ι → ℕ}
variable [Fintype ι]

theorem GlobalTheory.RepBound.mdbar_lie (ρ : PolyRep m) {n : ℕ} {A : V n → Mat m ℂ} {v : V n}
    (h : ∀ τ, MContDiffAt 1 (fun u => A u τ) v) (ξ : V n) :
    mdbar (fun u => ρ.lie (A u)) v ξ = ρ.lie (fun τ => mdbar (fun u => A u τ) v ξ) := by sorry
