-- Prove2me | Theorems.hex_14.hex_29.Thm_Formalism_FourierDecayAlt_P_HilbertSchmidtNorm_globalCores
-- name    : Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.globalCores
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:49:38.292149+00:00
-- url     : https://prove2.me/theorems/14296131-bc50-5fff-aeb8-78c4891313d1
-- title:
--   Hilbert Schmidt Norm: global Cores
-- statement:
--   The Hilbert Schmidt Norm construction uses the global Cores property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDerivativeHolds.lean#L47-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SecondDerivativeHolds.lean#L47-L74

import Definitions.hex_15.hex_24.Def_Formalism_HermitianCurvature_StatementPB
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HilbertSchmidtNorm
open Formalism.FourierDecayAlt.PB Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical

theorem Formalism.FourierDecayAlt.P.HilbertSchmidtNorm.globalCores : Formalism.FourierDecayAlt.PB.GlobalCores := by sorry
