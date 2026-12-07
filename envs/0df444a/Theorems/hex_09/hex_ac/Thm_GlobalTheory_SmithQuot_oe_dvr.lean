-- Prove2me | Theorems.hex_09.hex_ac.Thm_GlobalTheory_SmithQuot_oe_dvr
-- name    : GlobalTheory.SmithQuot.oe_dvr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:18.228042+00:00
-- url     : https://prove2.me/theorems/09ac15e5-dc23-5d9e-9a22-36a3bc7bc883
-- title:
--   Smith Quot: oe dvr
-- statement:
--   The Smith Quot construction uses the oe dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmithFactorizationEtaleOEModPrimePow.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmithFactorizationEtaleOEModPrimePow.lean#L14-L44

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorization
import Definitions.hex_ce.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmithFormCoefficientRingImageOrPrimeDvdRowStatement
import Definitions.hex_1d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittCompletedTiltColumnsOfRightInverseModPowStatement
import Definitions.hex_68.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmithFactorizationEtaleOEModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.SmithQuot

theorem GlobalTheory.SmithQuot.oe_dvr : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), IsDiscreteValuationRing ↥bk.OE := by sorry
