-- Prove2me | Theorems.hex_3a.hex_60.Thm_GlobalTheory_LocOver_Check_tri_two_iff
-- name    : GlobalTheory.LocOver.Check.tri_two_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:47.086772+00:00
-- url     : https://prove2.me/theorems/3a60c1c6-7fdd-55f5-a3d9-8129cedd397b
-- title:
--   Check: tri two iff
-- statement:
--   The Check construction uses the tri two iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OverOfIsTermOver.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OverOfIsTermOver.lean#L21-L32

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LocOver.Check.tri_two_iff {K W : Type} [Semiring K] [AddCommMonoid W] [Module K W] (f g : Fin 2 → W) :
    Tri K f g ↔ g 0 = f 0 ∧ ∃ c : K, g 1 = c • f 0 + f 1 := by sorry
