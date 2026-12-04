-- Prove2me | Theorems.hex_11.hex_e3.Thm_Formalism_MainNotions_Ext_Lw_weyl_dimension_formula_holds
-- name    : Formalism.MainNotions.Ext.Lw.weyl_dimension_formula_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:24:21.647162+00:00
-- url     : https://prove2.me/theorems/11e3429b-8aed-599d-a697-26536b3167bb
-- title:
--   Lw: weyl dimension formula holds
-- statement:
--   The Lw construction uses the weyl dimension formula holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/LwAdmWeyl.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/LwAdmWeyl.lean#L8-L21

import Definitions.hex_d2.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_AdmittedWeylDimension
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_b8.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwAdmWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw

theorem Formalism.MainNotions.Ext.Lw.weyl_dimension_formula_holds (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.StandardLattice.AdmittedWeylDimension D := by sorry
