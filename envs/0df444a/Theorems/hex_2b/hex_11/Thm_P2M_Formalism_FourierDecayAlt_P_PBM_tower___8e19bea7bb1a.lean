-- Prove2me | Theorems.hex_2b.hex_11.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_tower___8e19bea7bb1a
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_tower___8e19bea7bb1a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:05.854785+00:00
-- url     : https://prove2.me/theorems/2b117def-f93a-5649-9693-6fa1759ad067
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM tower   8e19bea7bb1a: P2 M Formalism Fourier Decay Alt P PBM tower   8e19bea7bb1a
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM tower   8e19bea7bb1a construction uses the P2 M Formalism Fourier Decay Alt P PBM tower   8e19bea7bb1a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L274-L276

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

theorem P2M_Formalism_FourierDecayAlt_P_PBM_tower___8e19bea7bb1a (T : D.LevTower k r Wp Wq) (i : ℕ) (hi : i ≤ r) (h : i + (r - i) = r) (y : Mt k (r - i)) :
    (T.bs i).π (Matrix.of y) = T.base.π (Matrix.of (levMt i (r - i) h y)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«tower_π» := P2M_Formalism_FourierDecayAlt_P_PBM_tower___8e19bea7bb1a
