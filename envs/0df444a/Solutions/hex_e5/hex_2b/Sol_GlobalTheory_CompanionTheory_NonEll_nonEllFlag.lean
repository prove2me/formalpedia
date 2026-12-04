-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NonEll.nonEllFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:06.752697+00:00
-- url     : https://prove2.me/submissions/91cf4d8c-e0bb-4f00-8e0c-a32f32518b09

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Theorems.hex_f0.hex_e2.Thm_GlobalTheory_CompanionTheory_NonEll_locFlag
import Theorems.hex_73.hex_87.Thm_GlobalTheory_CompanionTheory_NonEll_nrmC_locGL
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.NonEll
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.NonEllFlag := by
  intro E _ _ _ n d hreg hell
  have hnot : ∃ (τ : E →+* ℂ) (z : ℂ), ((nrm d).val.charpoly.map τ).IsRoot z ∧ ‖z‖ ≠ 1 := by
    by_contra hno
    push_neg at hno
    exact hell ⟨hreg, fun τ z hz => hno τ z hz⟩
  obtain ⟨τ, z, hz, hz1⟩ := hnot
  refine ⟨InfinitePlace.mk τ, ?_⟩
  set v := InfinitePlace.mk τ with hv
  have hcp : (nrmC (locGL v d)).val.charpoly = (nrm d).val.charpoly.map v.embedding := by
    rw [nrmC_locGL, Matrix.charpoly_map]
  have hs : (nrmC (locGL v d)).val.charpoly.Separable := by
    rw [hcp]; exact Polynomial.Separable.map hreg
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · exact locFlag (locGL v d) hs (z := z) (by rw [hcp, hv, h]; exact hz) hz1
  · refine locFlag (locGL v d) hs (z := conj z) ?_ (by rwa [Complex.norm_conj])
    rw [hcp, hv, h]
    have e : (nrm d).val.charpoly.map (ComplexEmbedding.conjugate τ) =
        ((nrm d).val.charpoly.map τ).map (starRingEnd ℂ) := by
      rw [Polynomial.map_map]; rfl
    rw [e]
    exact Polynomial.IsRoot.map hz
end GlobalTheory.CompanionTheory.NonEll
