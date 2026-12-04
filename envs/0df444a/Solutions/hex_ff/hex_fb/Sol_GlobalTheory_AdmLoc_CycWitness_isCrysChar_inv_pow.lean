-- Prove2me | solution 1 for GlobalTheory.AdmLoc.CycWitness.isCrysChar_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:49.929123+00:00
-- url     : https://prove2.me/submissions/0f9ec8c8-0568-4d0e-854b-ad5cc1096e7a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_10.hex_f6.Thm_GlobalTheory_AdmLoc_CycWitness_isCrys_pow
import Theorems.hex_6c.hex_8a.Thm_GlobalTheory_AdmLoc_CycWitness_multV_pow
import Theorems.hex_20.hex_b2.Thm_GlobalTheory_AdmLoc_CycWitness_cycO_inv_pow
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_AdmLoc_CycWitness_continuous_cycO_inv_pow
import Theorems.hex_d2.hex_0a.Thm_GlobalTheory_AdmLoc_CycWitness_surj_bot
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
theorem _root_.solution {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (LL : FinExt l) {n : ℕ}
    (emb : ZMod n → (↥(K0 (Formalism.MainNotions.LocalSituation.botExt l)) →ₐ[ℚ_[l]] ↥LL.1)) (a : ℕ) :
    IsCrysChar (P.PD (Formalism.MainNotions.LocalSituation.botExt l)) emb ((cycO P (Formalism.MainNotions.LocalSituation.botExt l) LL)⁻¹ ^ a)
      (fun _ => (a : ℤ)) := by
  refine ⟨continuous_cycO_inv_pow P _ LL a, isCrys_pow _ surj_bot a _ (cycO_inv_pow P _ LL a),
    fun i τ _ b => multV_pow _ surj_bot a _ (cycO_inv_pow P _ LL a) ?_ τ b⟩
  rw [P.PD_ι, P.period_datum_t_eq]
  exact GlobalTheory.ThetaTie.exists_inverse_fontaineElement_mem_fil_neg_one T
end GlobalTheory.AdmLoc.CycWitness
