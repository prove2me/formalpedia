-- Prove2me | Theorems.hex_22.hex_ac.Thm_GlobalTheory_ArchLim_CurvFam_opNorm_curv_pull
-- name    : GlobalTheory.ArchLim.CurvFam.opNorm_curv_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:59:20.273679+00:00
-- url     : https://prove2.me/theorems/22ac7766-cd1b-5236-a89e-30e3315d7d14
-- title:
--   Curv Fam: op Norm curv pull
-- statement:
--   The Curv Fam construction uses the op Norm curv pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L176-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L176-L191

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open Matrix Filter Topology GlobalTheory.HermFrame ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FinChart
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ComplexOrder ContDiff

theorem GlobalTheory.ArchLim.CurvFam.opNorm_curv_pull {n e : ℕ} {q : Type} [Fintype q] [DecidableEq q] {K : (Fin e → ℂ) → Matrix q q ℂ}
    {K' T : V n → Matrix q q ℂ} {φ : V n → Fin e → ℂ} {u : V n} (hφ : AnalyticAt ℂ φ u) (hK : MContDiffAt 2 K (φ u))
    (hK0 : (K (φ u)).PosDef) (hT : ∀ a b, AnalyticAt ℂ (fun v => T v a b) u) (hT0 : IsUnit (T u).det)
    (h : K' =ᶠ[𝓝 u] fun v => (T v)ᵀ * K (φ v) * (T v)ᴴᵀ) (ξ η : V n) :
    opNorm (K' u) (K' u) (curv K' u ξ η) ≤
      opNorm (K (φ u)) (K (φ u)) (curv K (φ u) (fderiv ℂ φ u ξ) (fderiv ℂ φ u η)) := by sorry
