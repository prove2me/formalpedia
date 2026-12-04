-- Prove2me | Theorems.hex_40.hex_b3.Thm_Formalism_FourierDecayAlt_P5_HerB_int_dZv_hs
-- name    : Formalism.FourierDecayAlt.P5.HerB.int_dZv_hs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:52.711976+00:00
-- url     : https://prove2.me/theorems/40b33bc8-4b2e-5c9f-9a40-6b67db8b9812
-- title:
--   Her B: int d Zv hs
-- statement:
--   The Her B construction uses the int d Zv hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsRealSmulRight.lean#L66-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsRealSmulRight.lean#L66-L92

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P5.HerB.int_dZv_hs (A G : ℂ → (Wq →L[ℂ] Wp))
    (hA : ∀ x ∈ tsupport G, DifferentiableAt ℝ A x) (hG : ∀ x ∈ tsupport A, DifferentiableAt ℝ G x)
    (h1 : Integrable (fun x => B.hsInner (fderiv ℝ A x 1) (G x)))
    (h2 : Integrable (fun x => B.hsInner (A x) (fderiv ℝ G x 1)))
    (h3 : Integrable (fun x => B.hsInner (fderiv ℝ A x Complex.I) (G x)))
    (h4 : Integrable (fun x => B.hsInner (A x) (fderiv ℝ G x Complex.I)))
    (h5 : Integrable (fun x => B.hsInner (A x) (G x))) :
    ∫ x, B.hsInner (dZv A x) (G x) = -∫ x, B.hsInner (A x) (dZbv G x) := by sorry
