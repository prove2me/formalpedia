-- Prove2me | solution 1 for GlobalTheory.AdmLoc.CycWitness.exists_premises_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:25.973311+00:00
-- url     : https://prove2.me/submissions/8e46d695-0c87-4ca8-bca2-0a4dc80cafa0

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow
import Theorems.hex_b9.hex_b4.Thm_GlobalTheory_AdmLoc_CycWitness_lowData_T1_T2_T3_of_seventeen_le
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_AdmLoc_CycWitness_cycO_val
import Theorems.hex_ff.hex_fb.Thm_GlobalTheory_AdmLoc_CycWitness_isCrysChar_inv_pow
import Theorems.hex_5c.hex_3e.Thm_GlobalTheory_AdmLoc_CycWitness_exists_standing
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
theorem _root_.solution (hl : 17 ≤ l) (P : LocPrime l) (AI : LocAinf l P)
    (hT : Nonempty (LocTied l P AI)) (t : ℕ) (h1 : 1 ≤ t) (h4 : t ≤ 4) :
    ∃ (K LL : FinExt l) (emb : ZMod 1 → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)) (D : TopData 1 1)
      (Γ : GalData ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)),
      D.t = t ∧ Standing P K LL emb Γ.lam ∧ IsTopGal (P.PD K) emb D Γ ∧ D.T1 l ∧ D.T2 l ∧ D.T3 l := by
  obtain ⟨T⟩ := hT
  obtain ⟨LL, emb, lam, hS⟩ := exists_standing (by omega) P
  have h7 := isCrysChar_inv_pow T LL emb 7
  refine ⟨Formalism.MainNotions.LocalSituation.botExt l, LL, emb, lowData t h1 h4,
    ⟨lam, charLat ℚ_[l] Subtype.val_injective _ h7.1, (cycO P _ LL)⁻¹ ^ 1, cycO P _ LL⟩, rfl, hS,
    ⟨finrank_self ↥LL.1, h7.2, isCrysChar_inv_pow T LL emb 1, cycO_val P _ LL⟩, lowData_T1_T2_T3_of_seventeen_le h1 h4 hl⟩
end GlobalTheory.AdmLoc.CycWitness
