-- Prove2me | Theorems.hex_08.hex_db.Thm_Formalism_L2_SG_WuDecayPf_wuWeighted_of
-- name    : Formalism.L2.SG.WuDecayPf.wuWeighted_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:20.691919+00:00
-- url     : https://prove2.me/theorems/08db24fe-52b5-58be-bc2f-c5ea46adcf2e
-- title:
--   Wu Decay Pf: wu Weighted of
-- statement:
--   The Wu Decay Pf construction uses the wu Weighted of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L297-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L297-L328

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.WuDecayPf.wuWeighted_of (u : D.what₂.Word) (hD : WuDom X u) (hS : MuSOn X u) (hC : CoefWeighted X) :
    WuWeighted X u := by sorry
