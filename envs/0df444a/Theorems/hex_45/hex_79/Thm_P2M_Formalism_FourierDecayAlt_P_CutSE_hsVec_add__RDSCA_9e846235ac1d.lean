-- Prove2me | Theorems.hex_45.hex_79.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_hsVec_add__RDSCA_9e846235ac1d
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_hsVec_add__RDSCA_9e846235ac1d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:49:03.196483+00:00
-- url     : https://prove2.me/theorems/4579bed2-1ba5-57ec-a633-882438a565fa
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE hs Vec add  RDSCA 9e846235ac1d: P2 M Formalism Fourier Decay Alt P Cut SE hs Vec add  RDSCA 9e846235ac1d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE hs Vec add  RDSCA 9e846235ac1d construction uses the P2 M Formalism Fourier Decay Alt P Cut SE hs Vec add  RDSCA 9e846235ac1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSCoordAdj.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSCoordAdj.lean#L123-L126

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_hsVec_add__RDSCA_9e846235ac1d (A A' : Wq →L[ℂ] Wp) : B.hsVec (A + A') = B.hsVec A + B.hsVec A' := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«hsVec_add'_RDSCA» := P2M_Formalism_FourierDecayAlt_P_CutSE_hsVec_add__RDSCA_9e846235ac1d
