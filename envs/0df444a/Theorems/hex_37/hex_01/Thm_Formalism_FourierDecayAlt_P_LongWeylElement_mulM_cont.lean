-- Prove2me | Theorems.hex_37.hex_01.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mulM_cont
-- name    : Formalism.FourierDecayAlt.P.LongWeylElement.mulM_cont
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T16:26:55.57432+00:00
-- url     : https://prove2.me/theorems/3701e4c6-b348-412d-a4d0-03afb5415091
-- title:
--   Long Weyl Element: mul M cont
-- statement:
--   The Long Weyl Element construction uses the mul M cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L723-L727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LongWeylElement.lean#L723-L727

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_20.hex_7e.Thm_Formalism_FourierDecayAlt_P_B2x2_mulM_cont
import Theorems.hex_76.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x9_mulM_cont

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
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement
variable {k r r' : ℕ}

theorem Formalism.FourierDecayAlt.P.LongWeylElement.mulM_cont : Continuous (mulM : Mt k r × Mt k r → Mt k r) := by sorry
