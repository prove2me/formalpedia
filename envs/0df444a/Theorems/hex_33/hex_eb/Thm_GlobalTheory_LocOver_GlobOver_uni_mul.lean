-- Prove2me | Theorems.hex_33.hex_eb.Thm_GlobalTheory_LocOver_GlobOver_uni_mul
-- name    : GlobalTheory.LocOver.GlobOver.uni_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:56:37.517987+00:00
-- url     : https://prove2.me/theorems/33eb4e21-e345-557c-a99c-43bc4e5344b9
-- title:
--   Glob Over: uni mul
-- statement:
--   The Glob Over construction uses the uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalTermLiesOverLocalDatumAfterIsometry.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalTermLiesOverLocalDatumAfterIsometry.lean#L22-L39

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_b0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalFramePairsDifferIsometryUnitriangularStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Definitions.hex_a6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermLiesOverLocalDatumAfterIsometry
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.GlobOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LocOver.GlobOver.uni_mul {K : Type} [CommRing K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} (hA : Uni A) (hB : Uni B) :
    Uni (A * B) := by sorry
