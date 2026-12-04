-- Prove2me | Theorems.hex_22.hex_d6.Thm_Formalism_FourierDecayAlt_P_NormChainLemmas_exactCores
-- name    : Formalism.FourierDecayAlt.P.NormChainLemmas.exactCores
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:04:48.893101+00:00
-- url     : https://prove2.me/theorems/22d60540-6438-5db5-b6a0-29605d57824e
-- title:
--   Norm Chain Lemmas: exact Cores
-- statement:
--   The Norm Chain Lemmas construction uses the exact Cores property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormChainLemmas.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormChainLemmas.lean#L16-L18

import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormChainLemmas
open Formalism.FourierDecayAlt.PN Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical

theorem Formalism.FourierDecayAlt.P.NormChainLemmas.exactCores : Formalism.FourierDecayAlt.PN.ExactCores := by sorry
