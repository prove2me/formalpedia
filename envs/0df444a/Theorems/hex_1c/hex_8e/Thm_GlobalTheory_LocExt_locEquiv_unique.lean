-- Prove2me | Theorems.hex_1c.hex_8e.Thm_GlobalTheory_LocExt_locEquiv_unique
-- name    : GlobalTheory.LocExt.locEquiv_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:23:44.012923+00:00
-- url     : https://prove2.me/theorems/1c8ef03b-47ef-5292-843a-20182bd637d4
-- title:
--   Loc Ext: loc Equiv unique
-- statement:
--   The Loc Ext construction uses the loc Equiv unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryExtendsLocalIsometry.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryExtendsLocalIsometry.lean#L134-L139

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocExt
variable {D : D7}

theorem GlobalTheory.LocExt.locEquiv_unique (p : PlF D) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (g' : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (h : Ext p γ g') : g' = locEquiv p γ := by sorry
