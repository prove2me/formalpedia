-- Prove2me | Theorems.hex_1a.hex_e1.Thm_Formalism_IndefR_AutomorphicEvaluation_lintegral_comp_symm_mul_eq_ofReal_mul_setLIntegral
-- name    : Formalism.IndefR.AutomorphicEvaluation.lintegral_comp_symm_mul_eq_ofReal_mul_setLIntegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:57:24.7423+00:00
-- url     : https://prove2.me/theorems/1ae1415a-52b6-52f0-ab3d-0b2524343c02
-- title:
--   Automorphic Evaluation: lintegral comp symm mul eq of Real mul set LIntegral
-- statement:
--   The Automorphic Evaluation construction uses the lintegral comp symm mul eq of Real mul set LIntegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L14-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransferOfFundamentalDomains.lean#L14-L70

import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem Formalism.IndefR.AutomorphicEvaluation.lintegral_comp_symm_mul_eq_ofReal_mul_setLIntegral (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0)))
    (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA) (t : GA D (D.sp.Y 0)) (c : ℝ)
    (hι : Measurable ι) (hιs : Measurable ι.symm)
    (hmap : Measure.map ι.symm (X.B.I.muA X.B.μf) = ENNReal.ofReal c • μ)
    (hH : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain (GQ (D.sp.Y 0)) 𝓕 μ)
    (h𝓕' : IsFundamentalDomain (GQ (D.sp.Y 0)) (ι.symm '' X.B.fund) μ)
    (f : GA D (D.sp.Y 0) → ENNReal) (hf : ∀ γ ∈ GQ (D.sp.Y 0), ∀ x, f (γ * x) = f x) :
    ∫⁻ x, f (ι.symm x * t) ∂(muX X) = ENNReal.ofReal c * ∫⁻ y in 𝓕, f y ∂μ := by sorry
