-- Prove2me | Theorems.hex_33.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBQ_characterProduct_shear
-- name    : Formalism.FourierDecayAlt.P.PBQ.characterProduct_shear
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:25.528897+00:00
-- url     : https://prove2.me/theorems/338b01e4-6fa0-5661-9864-6ae8a1ad5218
-- title:
--   PBQ: character Product shear
-- statement:
--   The PBQ construction uses the character Product shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L245-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L245-L260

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

theorem Formalism.FourierDecayAlt.P.PBQ.characterProduct_shear (hz : inWb k ρ Bj.z) {x : XP k p ρ} (hx : GoodP Bj x) (d0 : U.RC k p ρ) :
    cP Bj x = psi k (p + ρ) (liftVec k p ρ Bj.z) cStd (U.Rn k p ρ d0) * cP Bj (shearE d0 x) := by sorry
