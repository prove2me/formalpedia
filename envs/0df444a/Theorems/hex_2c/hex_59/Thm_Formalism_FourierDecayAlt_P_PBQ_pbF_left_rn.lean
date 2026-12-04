-- Prove2me | Theorems.hex_2c.hex_59.Thm_Formalism_FourierDecayAlt_P_PBQ_pbF_left_rn
-- name    : Formalism.FourierDecayAlt.P.PBQ.pbF_left_rn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:48:48.559337+00:00
-- url     : https://prove2.me/theorems/2c595c8c-dfcd-5352-9452-21ee3eb6547e
-- title:
--   PBQ: pb F left rn
-- statement:
--   The PBQ construction uses the pb F left rn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L276-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L276-L286

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Bj : B.RealPlaceData k ρ Wp Wq}

theorem Formalism.FourierDecayAlt.P.PBQ.pbF_left_rn (B0 : B.RealPlaceData k n Wp Wq) (e : p + ρ = n) (hz : inWb k ρ Bj.z)
    (H : B.Mat k n → (Wq →L[ℂ] Wp)) (d0 : U.RC k p ρ) (g : B.Mat k n) :
    pbF Bj B0 e H (D.castM e (U.Rn k p ρ d0) * g) =
      psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ d0) • pbF Bj B0 e H g := by sorry
