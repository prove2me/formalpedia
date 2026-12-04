-- Prove2me | Theorems.hex_0e.hex_fd.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_GA_hsVec_zero__f7da61d0f980
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_JA_GA_hsVec_zero__f7da61d0f980
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:35:54.809087+00:00
-- url     : https://prove2.me/theorems/0efdd435-94bc-56c4-bdc1-3ef5ad6fe90a
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP JA GA hs Vec zero  f7da61d0f980: P2 M Formalism Fourier Decay Alt P Cut MP JA GA hs Vec zero  f7da61d0f980
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP JA GA hs Vec zero  f7da61d0f980 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP JA GA hs Vec zero  f7da61d0f980 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGroupAdjPair.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGroupAdjPair.lean#L15-L18

import Definitions.hex_67.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjCut
import Definitions.hex_10.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBetaFrame
import Definitions.hex_4e.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory
open Formalism.REAL Formalism.QuantumDeterminants
open NumberField
open scoped ContDiff ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.GA
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.En
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_JA_GA_hsVec_zero__f7da61d0f980 {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] : B.hsVec (0 : W →L[ℂ] V) = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«JA».«GA».«hsVec_zero'» := P2M_Formalism_FourierDecayAlt_P_CutMP_JA_GA_hsVec_zero__f7da61d0f980
