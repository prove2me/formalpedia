-- Prove2me | Theorems.hex_23.hex_5e.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_tower_haarW__0abe28bc7793
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_tower_haarW__0abe28bc7793
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:03:52.341527+00:00
-- url     : https://prove2.me/theorems/235e0771-3d88-483b-9fd7-a365bb7addaf
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM tower haar W  0abe28bc7793: P2 M Formalism Fourier Decay Alt P PBM tower haar W  0abe28bc7793
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM tower haar W  0abe28bc7793 construction uses the P2 M Formalism Fourier Decay Alt P PBM tower haar W  0abe28bc7793 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L241-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L241-L244

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_PBM_tower_haarW__0abe28bc7793 (T : D.LevTower k r Wp Wq) (hT : D.TowerNormalised T) (i : ℕ) (hi : i ≤ r)
    (h : i + (r - i) = r) : T.base.μW' = (T.bs i).μW'.map (levMt i (r - i) h) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«tower_haarW'» := P2M_Formalism_FourierDecayAlt_P_PBM_tower_haarW__0abe28bc7793
