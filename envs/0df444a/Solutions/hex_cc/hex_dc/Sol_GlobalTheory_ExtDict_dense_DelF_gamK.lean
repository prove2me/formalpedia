-- Prove2me | solution 1 for GlobalTheory.ExtDict.dense_DelF_gamK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:07:07.47658+00:00
-- url     : https://prove2.me/submissions/c0526616-e749-4a73-b5da-18e2bcb039ff

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_fe.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFixingSubgroupMaxUnramifiedOfMemLocalGalois
import Theorems.hex_fc.hex_8d.Thm_GlobalTheory_ExtDict_closed_eq_top
import Theorems.hex_53.hex_59.Thm_GlobalTheory_ExtDict_norm_le_of_v_le
import Theorems.hex_1e.hex_11.Thm_GlobalTheory_ExtDict_chi_res
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_ExtDict_res_pow_eq_one_iff
import Theorems.hex_99.hex_e4.Thm_GlobalTheory_ExtDict_res_mem_DelF_iff
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_ExtDict_pow_card_DelF
import Theorems.hex_f2.hex_58.Thm_GlobalTheory_ExtDict_one_mem_DelF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ExtDict
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
namespace GlobalTheory.ExtDict
theorem _root_.solution (AI : LocAinf l P) (h2 : l = 2 → GK K ≤ Gj K 2)
    (A : Subgroup ↥(GK K)) (hA : IsClosed (A : Set ↥(GK K)))
    (hΔ : ∀ g, W.resΓ g ∈ W.DelF → g ∈ A) (hγ : ∀ g, W.resΓ g = W.gamK → g ∈ A)
    (g : ↥(GK K)) : g ∈ A := by
  obtain ⟨γ, hγ'⟩ := W.resΓ_onto W.gamK
  refine closed_eq_top AI.actC P.χQ ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K h2 W.DelF.card
    (Finset.card_pos.2 ⟨1, one_mem_DelF P W⟩) (fun a ha => ?_) γ (fun a => ?_) A hA
    (fun a ha => hΔ a ((res_mem_DelF_iff P W a).2 ha)) (hγ γ hγ') g
  · exact (res_pow_eq_one_iff P W a _).1 (pow_card_DelF P W _ ((res_mem_DelF_iff P W a).2 ha))
  · apply norm_le_of_v_le P LL
    have := W.gamK_gen (W.resΓ a)
    rw [← hγ', chi_res, chi_res] at this
    rw [map_sub (algebraMap ℚ_[l] ↥LL.1), map_sub (algebraMap ℚ_[l] ↥LL.1), map_one]
    exact this
end GlobalTheory.ExtDict
