-- Prove2me | Theorems.hex_40.hex_ba.Thm_Formalism_FourierDecayAlt_P_CutSE_four_le_seven
-- name    : Formalism.FourierDecayAlt.P.CutSE.four_le_seven
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:14:35.267484+00:00
-- url     : https://prove2.me/theorems/40baf293-f6e0-57c8-a5ff-155fc8a6b56e
-- title:
--   Cut SE: four le seven
-- statement:
--   The Cut SE construction uses the four le seven property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L70-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSliceAsm.lean#L70-L102

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_ec.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEPairAtDeriv
import Definitions.hex_66.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.CutSE.four_le_seven (X : ActualOps k r z z' π π') (l : Fin r) (Ξ : RadSp k r z z' π π') (p : Fin r → ℂ)
    (g : Mx k r) :
    ‖hsVecR ((Ξ : Fn k r (Wq →L[ℂ] Wp)) p g)‖ ^ 2 + ‖hsVecR ((Dx X l Ξ : Fn k r (Wq →L[ℂ] Wp)) p g)‖ ^ 2 +
      ‖hsVecR ((Dy X l Ξ : Fn k r (Wq →L[ℂ] Wp)) p g)‖ ^ 2 +
      ‖hsVecR ((Dx X l (Dy X l Ξ) : Fn k r (Wq →L[ℂ] Wp)) p g)‖ ^ 2 ≤
    4 * ∑ i, ‖hsVecR ((wd7 X l Ξ i : Fn k r (Wq →L[ℂ] Wp)) p g)‖ ^ 2 := by sorry
