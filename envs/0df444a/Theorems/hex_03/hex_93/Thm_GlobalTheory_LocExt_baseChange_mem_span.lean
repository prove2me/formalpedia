-- Prove2me | Theorems.hex_03.hex_93.Thm_GlobalTheory_LocExt_baseChange_mem_span
-- name    : GlobalTheory.LocExt.baseChange_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:25:06.938933+00:00
-- url     : https://prove2.me/theorems/039307c2-030a-57ff-88fe-7fba240bf50b
-- title:
--   Loc Ext: base Change mem span
-- statement:
--   The Loc Ext construction uses the base Change mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryExtendsLocalIsometry.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RationalIsometryExtendsLocalIsometry.lean#L47-L53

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

theorem GlobalTheory.LocExt.baseChange_mem_span (p : PlF D) {s : Set (VS D).V} {x : (VS D).V} (hx : x ∈ Submodule.span D.host.E s) :
    baseChange₂ D p x ∈ Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' s) := by sorry
