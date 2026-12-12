-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CapScal.sum_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:17:04.255417+00:00
-- url     : https://prove2.me/submissions/065c83fa-c15b-4798-882c-8ae29d24e498

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial
namespace GlobalTheory.CompanionTheory.CapScal
theorem _root_.solution {n : ℕ} (L : Fin n → ℝ) (S B : Finset (Fin n)) (hc : S.card = B.card)
    (hsep : ∀ b ∈ B, ∀ s ∈ S, s ∉ B → L s < L b) :
    ∑ a ∈ S, L a ≤ ∑ a ∈ B, L a ∧ (∑ a ∈ S, L a = ∑ a ∈ B, L a → S = B) := by
  have h1 : ∑ a ∈ S, L a = ∑ a ∈ S \ B, L a + ∑ a ∈ S ∩ B, L a := by rw [add_comm]; exact (Finset.sum_inter_add_sum_sdiff S B L).symm
  have h2 : ∑ a ∈ B, L a = ∑ a ∈ B \ S, L a + ∑ a ∈ S ∩ B, L a := by
    rw [Finset.inter_comm, add_comm]; exact (Finset.sum_inter_add_sum_sdiff B S L).symm
  have hk : (S \ B).card = (B \ S).card := Finset.card_sdiff_comm hc
  by_cases he : (S \ B).Nonempty
  · have he' : (B \ S).Nonempty := Finset.card_pos.1 (hk ▸ Finset.card_pos.2 he)
    obtain ⟨s0, hs0, hs⟩ := Finset.exists_max_image (S \ B) L he
    obtain ⟨b0, hb0, hb⟩ := Finset.exists_min_image (B \ S) L he'
    have hlt : L s0 < L b0 := hsep b0 (Finset.mem_sdiff.1 hb0).1 s0 (Finset.mem_sdiff.1 hs0).1 (Finset.mem_sdiff.1 hs0).2
    have a1 : ∑ a ∈ S \ B, L a ≤ (S \ B).card • L s0 := Finset.sum_le_card_nsmul _ _ _ hs
    have a2 : (B \ S).card • L b0 ≤ ∑ a ∈ B \ S, L a := Finset.card_nsmul_le_sum _ _ _ hb
    have a3 : (S \ B).card • L s0 < (B \ S).card • L b0 := by
      rw [hk]
      exact nsmul_lt_nsmul_right (Finset.card_pos.2 he').ne' hlt
    have : ∑ a ∈ S, L a < ∑ a ∈ B, L a := by rw [h1, h2]; linarith
    exact ⟨this.le, fun h => absurd h this.ne⟩
  · have e1 : S \ B = ∅ := Finset.not_nonempty_iff_eq_empty.1 he
    have e2 : B \ S = ∅ := Finset.card_eq_zero.1 (by rw [← hk, e1]; rfl)
    have hSB : S = B := (Finset.sdiff_eq_empty_iff_subset.1 e1).antisymm (Finset.sdiff_eq_empty_iff_subset.1 e2)
    exact ⟨by rw [hSB], fun _ => hSB⟩
end GlobalTheory.CompanionTheory.CapScal
