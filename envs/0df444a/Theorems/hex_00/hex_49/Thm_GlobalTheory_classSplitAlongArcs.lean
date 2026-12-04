-- Prove2me | Theorems.hex_00.hex_49.Thm_GlobalTheory_classSplitAlongArcs
-- name    : GlobalTheory.classSplitAlongArcs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:30.297157+00:00
-- url     : https://prove2.me/theorems/00496672-e259-51b4-b625-df394e06d8e8
-- title:
--   Global Theory: class Split Along Arcs
-- statement:
--   The Global Theory construction uses the class Split Along Arcs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSplittingAlongArcsOfAdmissible.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSplittingAlongArcsOfAdmissible.lean#L10-L11

import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_6c.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesFinal
import Definitions.hex_15.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSplittingAlongArcsOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.classSplitAlongArcs : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), UnusedSlot80.AdmSplitA D HW F Cm → UnusedSlot80.AdmArcA D HW F Cm → DeltaInvariantLattices.WachLatticeFreeGlobal D HW F → DeltaInvariantLattices.P6 D HW F → LiftingTheory.WachKillsQuotients D HW F → InvariantsGenerators.LitFont D HW F → LiftingTheory.adm23 D HW F → TruncatedSeriesCountingBounds.adm9 D → RamifiedCoefficientChains.adm11 D → UnusedSlot80.SplittingArcLifting D HW F Cm := by sorry
