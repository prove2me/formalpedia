-- Prove2me | solution 1 for GlobalTheory.AdmLoc.CycWitness.continuous_cycO_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:25:58.928915+00:00
-- url     : https://prove2.me/submissions/820d110b-d2f6-4d73-a6bc-2f2f165a12ef

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_20.hex_b2.Thm_GlobalTheory_AdmLoc_CycWitness_cycO_inv_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
namespace GlobalTheory.AdmLoc.CycWitness
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) (a : ℕ) :
    Continuous fun g => algebraMap ↥(OL LL) ↥LL.1 (((cycO P K LL)⁻¹ ^ a) g) := by
  have h := ((GlobalTheory.Survey.SlowDecayFunctions.continuous_cyc P K LL).comp continuous_inv).pow a
  refine h.congr fun g => ?_
  rw [cycO_inv_pow, ← map_inv, Units.val_pow_eq_pow_val, map_pow]
  rfl
end GlobalTheory.AdmLoc.CycWitness
