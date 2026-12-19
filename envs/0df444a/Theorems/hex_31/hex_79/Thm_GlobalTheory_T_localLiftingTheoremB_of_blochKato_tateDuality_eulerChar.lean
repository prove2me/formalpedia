-- Prove2me | Theorems.hex_31.hex_79.Thm_GlobalTheory_T_localLiftingTheoremB_of_blochKato_tateDuality_eulerChar
-- name    : GlobalTheory.T.localLiftingTheoremB_of_blochKato_tateDuality_eulerChar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:08:16.955588+00:00
-- url     : https://prove2.me/theorems/317936dc-1eb0-5bdd-a5de-1fc7099499d1
-- title:
--   T: local Lifting Theorem B of bloch Kato tate Duality euler Char
-- statement:
--   The T construction uses the local Lifting Theorem B of bloch Kato tate Duality euler Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingTheoremBOfBlochKatoTateDualityEulerCStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLiftingTheoremBOfBlochKatoTateDualityEulerCStatement.lean#L8-L9

import Mathlib
import Definitions.hex_bb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBOfBlochKatoTateDualityEulerC
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_04.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBOfBlochKatoTateDualityEulerCStatement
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

theorem GlobalTheory.T.localLiftingTheoremB_of_blochKato_tateDuality_eulerChar : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), ∀ C : ℝ, (320 : ℝ) ≤ C → ArcLiftingSetup.aux₃ D HW F C := by sorry
