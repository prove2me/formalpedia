-- Prove2me | Theorems.hex_1f.hex_37.Thm_GlobalTheory_AdmissibleDictionary_main
-- name    : GlobalTheory.AdmissibleDictionary.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:07:58.222408+00:00
-- url     : https://prove2.me/theorems/1f37fac4-ccd7-5254-acbf-073e6b194f66
-- title:
--   Admissible Dictionary: main
-- statement:
--   The Admissible Dictionary construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleDictionary.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleDictionary.lean#L7-L9

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_2c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedLift
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleDictionary
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_TameFixedLift_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.AdmissibleDictionary

theorem GlobalTheory.AdmissibleDictionary.main : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.CyclotomicInertiaImage (D := D) i := by sorry
