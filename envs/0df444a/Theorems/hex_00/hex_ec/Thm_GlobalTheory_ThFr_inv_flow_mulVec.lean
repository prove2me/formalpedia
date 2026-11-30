-- Prove2me | Theorems.hex_00.hex_ec.Thm_GlobalTheory_ThFr_inv_flow_mulVec
-- name    : GlobalTheory.ThFr.inv_flow_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:31:39.06718+00:00
-- url     : https://prove2.me/theorems/00ec97e5-0cc4-5fd6-a471-8799930ad8d4
-- title:
--   Th Fr: inv flow mul Vec
-- statement:
--   The Th Fr construction uses the inv flow mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L150-L155

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable (ξ : Fin r → E)
variable {X ξ} (hξ : herm X.Gm ξ ξ = 0)
include hξ

theorem GlobalTheory.ThFr.inv_flow_mulVec (s : X.Ψ → ℂ) (x : Frame X.Ψ r) (τ : X.Ψ) (v : Fin r → ℂ) :
    (mat (X.flow ξ s x) τ)⁻¹ *ᵥ v = (mat x τ)⁻¹ *ᵥ v +
      (I * X.c τ * s τ * hermC τ.1 X.Gm v (Data.emb τ.1 ξ)) • ((mat x τ)⁻¹ *ᵥ Data.emb τ.1 ξ) := by sorry
