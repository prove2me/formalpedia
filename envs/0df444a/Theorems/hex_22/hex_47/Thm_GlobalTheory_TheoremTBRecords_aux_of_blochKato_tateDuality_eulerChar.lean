-- Prove2me | Theorems.hex_22.hex_47.Thm_GlobalTheory_TheoremTBRecords_aux_of_blochKato_tateDuality_eulerChar
-- name    : GlobalTheory.TheoremTBRecords.aux_of_blochKato_tateDuality_eulerChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:23:14.394483+00:00
-- url     : https://prove2.me/theorems/22470d6a-87ec-5938-a540-91374e53d697
-- title:
--   Theorem TBRecords: aux of bloch Kato tate Duality euler Char
-- statement:
--   The Theorem TBRecords construction uses the aux of bloch Kato tate Duality euler Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TheoremTbOfLocalBlochKatoDualityEuler.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TheoremTbOfLocalBlochKatoDualityEuler.lean#L12-L18

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedTorsionClassTheoremGoodCaseStatement
import Definitions.hex_03.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiesAndInputsOfDualityEuler
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TheoremTBRecords

theorem GlobalTheory.TheoremTBRecords.aux_of_blochKato_tateDuality_eulerChar :
    GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
      ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
        LocalSituation.Conclusion4 D HW F := by sorry
