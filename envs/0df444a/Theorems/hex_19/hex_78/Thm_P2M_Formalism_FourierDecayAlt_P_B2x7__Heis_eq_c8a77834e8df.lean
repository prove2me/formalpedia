-- Prove2me | Theorems.hex_19.hex_78.Thm_P2M_Formalism_FourierDecayAlt_P_B2x7__Heis_eq_c8a77834e8df
-- name    : P2M_Formalism_FourierDecayAlt_P_B2x7__Heis_eq_c8a77834e8df
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T15:38:38.497605+00:00
-- url     : https://prove2.me/theorems/1978f747-8c16-405a-ace6-2473c4fd3e43
-- title:
--   P2 M Formalism Fourier Decay Alt P B2x7  Heis eq c8a77834e8df: P2 M Formalism Fourier Decay Alt P B2x7  Heis eq c8a77834e8df
-- statement:
--   The P2 M Formalism Fourier Decay Alt P B2x7  Heis eq c8a77834e8df construction uses the P2 M Formalism Fourier Decay Alt P B2x7  Heis eq c8a77834e8df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DilationScalesHeisenbergMeasure.lean#L255-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DilationScalesHeisenbergMeasure.lean#L255-L255

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Theorems.hex_04.hex_d8.Thm_P2M_Formalism_FourierDecayAlt_P_B2x5__Heis_eq_adc2ccc881fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open B2x7
open Formalism.FourierDecayAlt.P.B2x7
variable {k r' : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_B2x7__Heis_eq_c8a77834e8df (k r' : ℕ) : μHeis k r' = (volume : Measure (HPar k r')).map (heisF k r') := by sorry

alias «Formalism».«FourierDecayAlt».«P».«B2x7».«μHeis_eq» := P2M_Formalism_FourierDecayAlt_P_B2x7__Heis_eq_c8a77834e8df
