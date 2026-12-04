-- Prove2me | Theorems.hex_32.hex_a8.Thm_P2M_Formalism_FourierDecayAlt_P_PBO_continuous_fsv__06dfacb8067c
-- name    : P2M_Formalism_FourierDecayAlt_P_PBO_continuous_fsv__06dfacb8067c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:09:46.306257+00:00
-- url     : https://prove2.me/theorems/32a85173-933b-5a64-9edd-801d17a54185
-- title:
--   P2 M Formalism Fourier Decay Alt P PBO continuous fsv  06dfacb8067c: P2 M Formalism Fourier Decay Alt P PBO continuous fsv  06dfacb8067c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBO continuous fsv  06dfacb8067c construction uses the P2 M Formalism Fourier Decay Alt P PBO continuous fsv  06dfacb8067c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralNormLeDecay.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralNormLeDecay.lean#L20-L23

import Definitions.hex_18.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XiBound
import Definitions.hex_59.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormLeIntegralFsv
import Definitions.hex_71.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralNormLeDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5

theorem P2M_Formalism_FourierDecayAlt_P_PBO_continuous_fsv__06dfacb8067c : Continuous (fun q : ℂ × ℂ => fsv q.1 q.2) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBO».«continuous_fsv₂» := P2M_Formalism_FourierDecayAlt_P_PBO_continuous_fsv__06dfacb8067c
