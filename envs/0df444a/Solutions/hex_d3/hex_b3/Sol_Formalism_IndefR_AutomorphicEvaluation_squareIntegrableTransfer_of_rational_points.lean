-- Prove2me | solution 1 for Formalism.IndefR.AutomorphicEvaluation.squareIntegrableTransfer_of_rational_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:42:43.630836+00:00
-- url     : https://prove2.me/submissions/08aac277-9097-40b2-af42-b3bfbc0df978

import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_27.hex_3a.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransferOfFundamentalDomains
import Theorems.hex_24.hex_4f.Thm_Formalism_IndefR_AutomorphicEvaluation_squareIntegrableTransfer_of_fundamentalDomains
import Theorems.hex_dd.hex_fb.Thm_Formalism_IndefR_AutomorphicEvaluation_fund_image_of
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
namespace Formalism.IndefR.AutomorphicEvaluation
theorem _root_.solution (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0)))
    (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA) (t : GA D (D.sp.Y 0)) (c : ℝ)
    (hι : Measurable ι) (hιs : Measurable ι.symm) (hc : 0 < c)
    (hmap : Measure.map ι.symm (X.B.I.muA X.B.μf) = ENNReal.ofReal c • μ)
    (hH : μ.IsHaarMeasure)
    (h𝓕 : IsFundamentalDomain (GQ (D.sp.Y 0)) 𝓕 μ)
    (hrat : ∀ g, g ∈ GQ (D.sp.Y 0) ↔ ι g ∈ X.B.I.GFset) :
    SquareIntegrableTransfer μ 𝓕 X ι t c :=
  squareIntegrableTransfer_of_fundamentalDomains μ 𝓕 X ι t c hι hιs hc.le hmap hH h𝓕 (fund_image_of μ X ι c hι hιs hc hmap hH hrat)
end Formalism.IndefR.AutomorphicEvaluation
