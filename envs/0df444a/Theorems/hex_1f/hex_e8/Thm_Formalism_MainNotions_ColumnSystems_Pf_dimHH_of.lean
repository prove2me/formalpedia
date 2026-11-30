-- Prove2me | Theorems.hex_1f.hex_e8.Thm_Formalism_MainNotions_ColumnSystems_Pf_dimHH_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.dimHH_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:51:37.192011+00:00
-- url     : https://prove2.me/theorems/1fe851f8-945b-5601-8da3-8734d146fcf9
-- title:
--   Pf: dim HH of
-- statement:
--   The Pf construction uses the dim HH of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L155-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L155-L170

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.dimHH_of {D : Formalism.BasicNotions.D7} (h3 : adm3 D) : DimHHAt := by sorry
