-- Prove2me | Theorems.hex_30.hex_84.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_JFam_J_of_not_hc
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam.J_of_not_hc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:56:21.319738+00:00
-- url     : https://prove2.me/theorems/30847eae-3670-5519-85e4-22e540bfaf80
-- title:
--   JFam: J of not hc
-- statement:
--   The JFam construction uses the J of not hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmu.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmu.lean#L101-L105

import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
attribute [instance] JDat.h1 JDat.h2 JDat.h3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam.J_of_not_hc (Bs : B.RealPlaceData k r Wp Wq) (F : JFam k r Wp Wq) (μ : Fin (2 * r + k + 1) → ℤ)
    (h : ¬ Formalism.QuantumDeterminants.IsHCParam (lamOf F.sh μ)) : F.J Bs μ = 0 := by sorry
