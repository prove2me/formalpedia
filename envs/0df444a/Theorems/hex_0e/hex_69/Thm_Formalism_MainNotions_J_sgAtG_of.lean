-- Prove2me | Theorems.hex_0e.hex_69.Thm_Formalism_MainNotions_J_sgAtG_of
-- name    : Formalism.MainNotions.J.sgAtG_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:58:25.466674+00:00
-- url     : https://prove2.me/theorems/0e692416-bb92-5f55-8b01-31a0f8bb2549
-- title:
--   J: sg At G of
-- statement:
--   The J construction uses the sg At G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSaj.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSaj.lean#L13-L15

import Definitions.hex_ee.hex_4e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_PerCol
import Definitions.hex_8b.hex_16.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSx
import Definitions.hex_4e.hex_bf.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSy
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.sgAtG_of {K : Consts} {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {C1 : ℝ} (hF : L.FDef)
    (hE : ErrDefs D L Xe lev K ce) (hC1 : 0 ≤ C1) (hC : 2 * C1 ≤ ce.g) : Formalism.MainNotions.WeightDegreeSizes.SgAtG D L Xe C1 := by sorry
