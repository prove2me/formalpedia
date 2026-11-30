-- Prove2me | Theorems.hex_0b.hex_46.Thm_P2M_Formalism_L2_SG_WuDecayPf_wuWeighted_of__209621085289
-- name    : P2M_Formalism_L2_SG_WuDecayPf_wuWeighted_of__209621085289
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:10.987122+00:00
-- url     : https://prove2.me/theorems/0b462dc4-6628-561f-948c-e0860da658b8
-- title:
--   P2 M Formalism L2 SG Wu Decay Pf wu Weighted of  209621085289: P2 M Formalism L2 SG Wu Decay Pf wu Weighted of  209621085289
-- statement:
--   The P2 M Formalism L2 SG Wu Decay Pf wu Weighted of  209621085289 construction uses the P2 M Formalism L2 SG Wu Decay Pf wu Weighted of  209621085289 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L330-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L330-L331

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

theorem P2M_Formalism_L2_SG_WuDecayPf_wuWeighted_of__209621085289 (u : D.what₂.Word) (hD : WuDom X u) (hC : CoefWeighted X) : WuWeighted X u := by sorry

alias «Formalism».«L2».«SG».«WuDecayPf».«wuWeighted_of'» := P2M_Formalism_L2_SG_WuDecayPf_wuWeighted_of__209621085289
