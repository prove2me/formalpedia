-- Prove2me | Theorems.hex_24.hex_4f.Thm_Formalism_IndefR_AutomorphicEvaluation_squareIntegrableTransfer_of_fundamentalDomains
-- name    : Formalism.IndefR.AutomorphicEvaluation.squareIntegrableTransfer_of_fundamentalDomains
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:28.874181+00:00
-- url     : https://prove2.me/theorems/244fc838-60ef-5eb0-845f-cd134a6c0dcb
-- title:
--   Automorphic Evaluation: square Integrable Transfer of fundamental Domains
-- statement:
--   The Automorphic Evaluation construction uses the square Integrable Transfer of fundamental Domains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L72-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L72-L98

import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta Formalism.L2.SG.RowDict
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.AutomorphicEvaluation.squareIntegrableTransfer_of_fundamentalDomains (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0)))
    (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA) (t : GA D (D.sp.Y 0)) (c : ℝ)
    (hι : Measurable ι) (hιs : Measurable ι.symm) (hc : 0 ≤ c)
    (hmap : Measure.map ι.symm (X.B.I.muA X.B.μf) = ENNReal.ofReal c • μ)
    (hH : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain (GQ (D.sp.Y 0)) 𝓕 μ)
    (h𝓕' : IsFundamentalDomain (GQ (D.sp.Y 0)) (ι.symm '' X.B.fund) μ) :
    SquareIntegrableTransfer μ 𝓕 X ι t c := by sorry
