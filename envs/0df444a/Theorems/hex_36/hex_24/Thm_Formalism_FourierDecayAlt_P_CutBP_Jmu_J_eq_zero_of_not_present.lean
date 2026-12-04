-- Prove2me | Theorems.hex_36.hex_24.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_J_eq_zero_of_not_present
-- name    : Formalism.FourierDecayAlt.P.CutBP.Jmu.J_eq_zero_of_not_present
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:19:45.45473+00:00
-- url     : https://prove2.me/theorems/3624efe4-22a9-5853-9a47-894eb4468b4c
-- title:
--   Jmu: J eq zero of not present
-- statement:
--   The Jmu construction uses the J eq zero of not present property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJmuDeg.lean#L16-L24

import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu
import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.Jmu.J_eq_zero_of_not_present (Bs : B.RealPlaceData P.k P.r Wp Wq) (F : JFam P.k P.r Wp Wq)
    (μ : Fin (2 * P.r + P.k + 1) → ℤ) (h : ¬ Present F μ) : F.J Bs μ = 0 := by sorry
