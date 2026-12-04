-- Prove2me | Theorems.hex_02.hex_69.Thm_GlobalTheory_T_classSplitting_along_arcs_of_admissible
-- name    : GlobalTheory.T.classSplitting_along_arcs_of_admissible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:20:01.454326+00:00
-- url     : https://prove2.me/theorems/026956f2-e84f-53fc-8c23-82e91e71a1ef
-- title:
--   T: class Splitting along arcs of admissible
-- statement:
--   The T construction uses the class Splitting along arcs of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSplittingAlongArcsOfAdmissibleStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassSplittingAlongArcsOfAdmissibleStatement.lean#L9-L10

import Mathlib
import Definitions.hex_15.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSplittingAlongArcsOfAdmissible
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_b3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSplittingAlongArcsOfAdmissibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.classSplitting_along_arcs_of_admissible : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), UnusedSlot80.AdmSplitA D HW F Cm → UnusedSlot80.AdmArcA D HW F Cm → DeltaInvariantLattices.WachLatticeFreeGlobal D HW F → DeltaInvariantLattices.P6 D HW F → LiftingTheory.WachKillsQuotients D HW F → InvariantsGenerators.LitFont D HW F → LiftingTheory.adm23 D HW F → TruncatedSeriesCountingBounds.adm9 D → RamifiedCoefficientChains.adm11 D → UnusedSlot80.SplittingArcLifting D HW F Cm := by sorry
