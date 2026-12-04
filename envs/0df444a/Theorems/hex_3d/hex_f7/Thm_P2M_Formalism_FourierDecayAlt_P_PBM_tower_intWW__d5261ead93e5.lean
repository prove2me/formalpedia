-- Prove2me | Theorems.hex_3d.hex_f7.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_tower_intWW__d5261ead93e5
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_tower_intWW__d5261ead93e5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:50.139106+00:00
-- url     : https://prove2.me/theorems/3df761cf-bae0-5892-b4f0-bc4c7cc51e98
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM tower int WW  d5261ead93e5: P2 M Formalism Fourier Decay Alt P PBM tower int WW  d5261ead93e5
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM tower int WW  d5261ead93e5 construction uses the P2 M Formalism Fourier Decay Alt P PBM tower int WW  d5261ead93e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L267-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L267-L272

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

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

theorem P2M_Formalism_FourierDecayAlt_P_PBM_tower_intWW__d5261ead93e5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : D.LevTower k r Wp Wq)
    (hT : D.TowerNormalised T) (i : ℕ) (hi : i ≤ r) (h : i + (r - i) = r) (f : Mt k r × Mt k r → E) :
    ∫ p, f p ∂(T.base.μW.prod T.base.μW') =
      ∫ q, f (levMt i (r - i) h q.1, levMt i (r - i) h q.2) ∂((T.bs i).μW.prod (T.bs i).μW') := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«tower_intWW'» := P2M_Formalism_FourierDecayAlt_P_PBM_tower_intWW__d5261ead93e5
