-- Prove2me | Theorems.hex_3a.hex_e3.Thm_termAttrConst_gFun
-- name    : termAttrConst_gFun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:44:46.246543+00:00
-- url     : https://prove2.me/theorems/3ae3e0ce-750a-53c3-8658-6c6487b5a581
-- title:
--   term Attr Const g Fun: term Attr Const g Fun
-- statement:
--   The term Attr Const g Fun construction uses the term Attr Const g Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/TermAttrConst.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/TermAttrConst.lean#L9-L13

import Mathlib
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem termAttrConst_gFun (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word)
    (F0 : Formalism.MainNotions.S.FlagG (Formalism.MainNotions.S.VS D) D.R.rS ((Formalism.MainNotions.S.Lat.Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (NumberField.RingOfIntegers D.host.E) (Formalism.MainNotions.S.VS D).V) (hΛ : Formalism.MainNotions.S.IsRowLat D F0 Λ) :
    Formalism.L2.SG.TermDef.GFun Λ (Formalism.MainNotions.S.lf D F0) (Formalism.L2.SG.TermDef.PD D Λ (Formalism.MainNotions.S.lf D F0) u') := by sorry
