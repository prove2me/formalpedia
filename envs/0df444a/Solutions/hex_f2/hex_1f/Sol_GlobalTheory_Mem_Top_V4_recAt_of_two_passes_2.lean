-- Prove2me | solution 2 for GlobalTheory.Mem.Top.V4.recAt_of_two_passes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:52:56.379106+00:00
-- url     : https://prove2.me/submissions/ca7487f8-a7f4-4510-8a77-192b9e246b64

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_9c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpreadLamOfLe
import Definitions.hex_52.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLayerParametersOkStatement
import Definitions.hex_59.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RecAtOfTwoPasses
import Theorems.hex_9a.hex_a5.Thm_GlobalTheory_Mem_Top_V4_TwoPass_ev_and
import Theorems.hex_b5.hex_19.Thm_GlobalTheory_Mem_Top_V4_TwoPass_ev_mono
import Theorems.hex_a8.hex_6f.Thm_GlobalTheory_Mem_Top_V4_TwoPass_congr_frame
import Theorems.hex_67.hex_bf.Thm_GlobalTheory_Mem_Top_V4_TwoPass_untw_set
import Theorems.hex_24.hex_02.Thm_GlobalTheory_Mem_Top_V4_TwoPass_exists_base_over
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_EX_DQ_TwAllAt_twAt
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_5c.hex_0e.Thm_GlobalTheory_Mem_Top_Enl_KsC_eq
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Mem_Top_Enl_fixedCoefficientField_eq
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_Mem_Top_LayOfCore_untw
import Theorems.hex_32.hex_f4.Thm_GlobalTheory_Mem_Top_ev_preX_frame
import Theorems.hex_87.hex_e5.Thm_GlobalTheory_T_exists_layer_sizeData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4
open TwoPass
namespace GlobalTheory.Mem.Top.V4
theorem _root_.solution : StandardLattice.SiegelMassRatioCM → (∀ D : D7, Formalism.L2.Theta.VolTieG D → StandardLattice.VolumeEqMass₂ D) →
    ∀ (KP : ∀ B : Base, Fr B.toPre → Prop) (Q Q' : V4.Slot), V4.KsCond KP → V4.ExTrue KP Q → V4.Export Q → V4.Retwist Q Q' →
      RecAt (fun D Y => V4.FromCore Q' D Y ∧ DQ.TupUsedAt D ∧ DQ.TwAllAt D Y.nch Y.xd ∧ DQ.MtStableAt D) := by
  intro h2b h2v KP Q Q' hK hE hX hR
  refine ev_mono ?_ (ev_and (ev_and (ev_and (ev_preX_frame h2b) hK.ex) (ev_and hE hX)) (ev_and hR GlobalTheory.T.exists_layer_sizeData))
  rintro K ⟨⟨⟨hfr, hks⟩, ⟨S₁, P₁, A, S₂, a₁, a₂, hlg⟩, hex⟩, hre, hlay⟩
  obtain ⟨B₀, hB₀⟩ := exists_base_over K
  obtain ⟨f₀⟩ := (hfr _ hB₀).2
  obtain ⟨B, f, hB, hf, hKP, hH₁, hH₂⟩ := hks B₀ f₀ (S₁ B₀.toPre f₀)
    (fun F F₀ => S₂ B₀.toPre f₀ F F₀ {1, f₀.del, f₀.del'}) hB₀ (a₁ _ _) (fun F F₀ => a₂ _ _ F F₀ _)
  have hO : K.Over B.toPre := hB ▸ hB₀
  rw [← congr_frame S₁ hB hf] at hH₁
  have e₂ := congr_frame (fun P g => S₂ P g B.KsC B.fixedCoefficientFieldInComplex {1, g.del, g.del'}) hB hf
  rw [← e₂] at hH₂
  obtain ⟨C, W, V, S, N, G, c, hQ⟩ := hlg B f (TwDat.untw B (P₁ B.toPre f B.KsC B.fixedCoefficientFieldInComplex)) hO
    ⟨hH₁, by rw [untw_set]; exact hH₂⟩ (Finset.Subset.refl _) (fun w v hv => absurd hv (Finset.notMem_empty _)) hKP
  obtain ⟨B', f', T', hEnl, hf', hpl, hAv, hS, hfin⟩ := hre ⟨B, C, W, V, S, N, G⟩ f _ c hQ (hex ⟨B, C, W, V, S, N, G⟩ f _ c hQ)
    (A B.toPre f B.KsC B.fixedCoefficientFieldInComplex) (fun P g Ξ => S₂ P g B.KsC B.fixedCoefficientFieldInComplex Ξ) (fun P g Ξ => a₂ P g _ _ Ξ)
  have hP : B'.toPre = B.toPre := hEnl.1
  have hk : B'.KsC = B.KsC := hEnl.KsC_eq
  have hl : B'.fixedCoefficientFieldInComplex = B.fixedCoefficientFieldInComplex := hEnl.fixedCoefficientField_eq
  have hO' : K.Over B'.toPre := hP ▸ hO
  obtain ⟨C', W', V', S', N', G', c', hQ'⟩ := hlg B' f' T' hO'
    ⟨by rw [hk, hl, congr_frame S₁ hP hf']; exact hH₁, by rw [hk, hl]; exact hS⟩
    (by rw [hk, hl, congr_frame P₁ hP hf', hpl]; exact Finset.Subset.refl _)
    (by rw [hk, hl, congr_frame A hP hf']; exact hAv) (hK.enl B B' f f' hEnl hf' hKP)
  obtain ⟨hTw, hQ''⟩ := hfin C' W' V' S' N' G' c' hQ'
  obtain ⟨Y, hY, h1, h2, h3, h4⟩ := hlay ⟨B', C', W', V', S', N', G'⟩ f' T' c' (h2v _ c'.real.vol)
  have hTw' : DQ.TwAllAt (Stages.toD7 ⟨B', C', W', V', S', N', G'⟩) Y.nch Y.xd := by
    have e1 : Y.nch = c'.O.nch := by rw [← hY]; rfl
    have e2 : Y.xd = c'.O.xd := by rw [← hY]; rfl
    rw [e1, e2]
    exact hTw
  exact ⟨_, Y, h1, h2, h3, hTw'.twAt, ⟨K, _, f', T', c', hQ'', by rw [hY]⟩, h4, hTw', c'.mtStable⟩
end GlobalTheory.Mem.Top.V4
