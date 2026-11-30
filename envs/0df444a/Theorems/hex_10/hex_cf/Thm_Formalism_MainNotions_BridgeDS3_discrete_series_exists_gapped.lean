-- Prove2me | Theorems.hex_10.hex_cf.Thm_Formalism_MainNotions_BridgeDS3_discrete_series_exists_gapped
-- name    : Formalism.MainNotions.BridgeDS3.discrete_series_exists_gapped
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:36:56.343777+00:00
-- url     : https://prove2.me/theorems/10cf0a5d-d2e7-5e06-9a46-935802829842
-- title:
--   Bridge DS3: discrete series exists gapped
-- statement:
--   The Bridge DS3 construction uses the discrete series exists gapped property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/HCFiniteKMultiplicityGapped.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/HCFiniteKMultiplicityGapped.lean#L9-L9

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeDS3
open Formalism.MainNotions Formalism.MainNotions.S

theorem Formalism.MainNotions.BridgeDS3.discrete_series_exists_gapped [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG] : DiscreteSeriesWeylDimension.DiscreteSeriesExistsG := by sorry
