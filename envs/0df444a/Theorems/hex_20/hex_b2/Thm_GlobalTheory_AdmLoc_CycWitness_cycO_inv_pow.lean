-- Prove2me | Theorems.hex_20.hex_b2.Thm_GlobalTheory_AdmLoc_CycWitness_cycO_inv_pow
-- name    : GlobalTheory.AdmLoc.CycWitness.cycO_inv_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:46:56.287452+00:00
-- url     : https://prove2.me/theorems/20b2b9db-f9aa-519b-a66a-9f99645dfe86
-- title:
--   Cyc Witness: cyc O inv pow
-- statement:
--   The Cyc Witness construction uses the cyc O inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L257-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousCycOInvPow.lean#L257-L261

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AdmLoc.CycWitness.cycO_inv_pow (P : LocPrime l) (K LL : FinExt l) (a : ℕ) (g : ↥(GK K)) :
    algebraMap ↥(OL LL) ↥LL.1 (((cycO P K LL)⁻¹ ^ a) g) =
      algebraMap ℚ_[l] ↥LL.1 ((((P.PD K).χ g)⁻¹ ^ a : ℚ_[l]ˣ) : ℚ_[l]) := by sorry
