-- Prove2me | Theorems.hex_1c.hex_79.Thm_GlobalTheory_BKLim_EtaleLimit_cong_iff
-- name    : GlobalTheory.BKLim.EtaleLimit.cong_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:24.601279+00:00
-- url     : https://prove2.me/theorems/1c796832-ead4-58e0-a47c-504556def86b
-- title:
--   Etale Limit: cong iff
-- statement:
--   The Etale Limit construction uses the cong iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEtaleBasisLimitLatticeTower.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEtaleBasisLimitLatticeTower.lean#L20-L32

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_cb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisModPowStatement
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantMapBreuilKisinMatrixStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_6a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LadicDescentStepToOE
import Definitions.hex_17.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEtaleBasisLimitLatticeTower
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
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.EtaleLimit
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BKLim.EtaleLimit.cong_iff {m k : Type} (n : ℕ) (A B : Matrix m k (WCb l)) :
    (∀ i j, (l : WCb l) ^ n ∣ (A - B) i j) ↔
      A.map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ n})) =
        B.map (Ideal.Quotient.mk (Ideal.span {(l : WCb l) ^ n})) := by sorry
