-- Prove2me | Theorems.hex_04.hex_86.Thm_GlobalTheory_WeilWordGrowth_heisDer_om
-- name    : GlobalTheory.WeilWordGrowth.heisDer_om
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:39.561464+00:00
-- url     : https://prove2.me/theorems/0486e2b4-efd7-5386-9e6f-9ad97ecbceb5
-- title:
--   Weil Word Growth: heis Der om
-- statement:
--   The Weil Word Growth construction uses the heis Der om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergWordsWeilOperatorSupNormPolynomialGrow.lean#L143-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergWordsWeilOperatorSupNormPolynomialGrow.lean#L143-L163

import Mathlib
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicHeightGrowthOfCosetGrowthUnitaryPair
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_30.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtEqInfMat
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_fe.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergWordsWeilOperatorSupNormPolynomialGrow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilWordGrowth
open GlobalTheory.Size Formalism.MainNotions.StandardLattice
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}

theorem GlobalTheory.WeilWordGrowth.heisDer_om {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
    (hω : IsWeilDatumO ψ V W χS χT ω) {θ : InfFam D} (hθ : IsInfFam θ) (g : GA D V) (h : GA D W)
    (a : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f) :
    heisDer ψ θ a (ω (g, h) f) = ∑ i, ∑ j,
      ((((moveDir θ a.1 g h (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1)) i j).re : ℝ) : ℂ) •
          ω (g, h) (heisDer ψ θ (a.1, i, j, false) f) +
        (((moveDir θ a.1 g h (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1)) i j).im : ℝ) : ℂ) •
          ω (g, h) (heisDer ψ θ (a.1, i, j, true) f)) := by sorry
