-- Prove2me | solution 1 for GlobalTheory.T.blochKato_crystalline_extension_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:37:39.383879+00:00
-- url     : https://prove2.me/submissions/5042922d-9c79-4092-9a6f-609ec043d71f

import Mathlib
import Definitions.hex_4c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCrystallineExtensionCriterion
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_03.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoCrystallineExtensionCriterionStatement
import Theorems.hex_93.hex_4f.Thm_GlobalTheory_ExtCrysCrit_blochKato_ext_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.RamifiedCoefficientChains.adm15 D := by
  first | exact @GlobalTheory.ExtCrysCrit.blochKato_ext_all | exact GlobalTheory.ExtCrysCrit.blochKato_ext_all | (intros; apply GlobalTheory.ExtCrysCrit.blochKato_ext_all <;> assumption)
end _root_.GlobalTheory.T
