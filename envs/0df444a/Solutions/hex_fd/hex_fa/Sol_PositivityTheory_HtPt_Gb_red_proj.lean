-- Prove2me | solution 1 for PositivityTheory.HtPt.Gb.red_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:57:17.435969+00:00
-- url     : https://prove2.me/submissions/7f289aa2-4a5d-40ba-b35a-622483faa7e9

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_ea.hex_d2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeneratesDiffMap
import Theorems.hex_26.hex_78.Thm_P2M_PositivityTheory_HtPt_Gb_om__le_om_69bcb04e3cbe
import Theorems.hex_7c.hex_be.Thm_P2M_PositivityTheory_HtPt_Gb_span_om__b2334f2f1137
import Theorems.hex_fc.hex_65.Thm_PositivityTheory_HtPt_Gb_transfer_mul
import Theorems.hex_25.hex_e1.Thm_PositivityTheory_HtPt_Gb_generatesDiff_map
import Theorems.hex_dc.hex_ab.Thm_PositivityTheory_HtPt_Gb_smul_eigProj_eq
import Theorems.hex_6a.hex_8b.Thm_PositivityTheory_HtPt_Gb_span_eigQuot
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_HT_different_generator_dualInt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
namespace PositivityTheory.HtPt.Gb
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [Field K] [Algebra A K] [CharZero K] (hAK : Function.Injective (algebraMap A K)) (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (hv : v.Integers O) (κ' : O) (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (Ω' : Type) [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω'] (φ : A →+* O) (P : HTPoint C O c κ' N V Ω') (ι : D.om →ₛₗ[φ] Ω') (hred : D.ReducesTo φ P ι) (σ : E →+* K) (σ' : E →+* C) (d : A), (∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap A K).range) → (∀ (a : 𝓞 E) (a' : A), algebraMap A K a' = σ (a : E) → algebraMap O C (φ a') = σ' (a : E)) → GeneratesDiff σ d → κ' ∣ (p : O) ^ R → GeneratesDiff σ' (φ d) ∧ (∀ x ∈ D.om, d • eigProj D.ρΩ σ x ∈ D.om) ∧ (∀ (x y : D.om), (y : Ω) = d • eigProj D.ρΩ σ x → ι y = φ d • eigProj P.ρΩ σ' (ι x)) ∧ Submodule.span O (ι '' {y : D.om | ∃ z ∈ D.omHT σ, (y : Ω) = d • z}) = (P.omHT σ').map (φ d • LinearMap.id) ∧ Submodule.span O (ι '' {y : D.om | ∃ z ∈ eigQuot D.ρΩ σ D.om, (y : Ω) = d • z}) = (P.omRec σ').map (φ d • LinearMap.id) := by
  intro A K _ _ _ _ hAK E _ _ c hc p R N _ Ω _ _ _ _ D C _ _ _ v O _ _ hv κ' V _ _ _ _ Ω' _ _ _ _
    φ P ι hred σ σ' d hσ hφ hd hκ
  obtain ⟨-, hcc, -⟩ := different_generator_dualInt A K E σ d hAK hσ hd
  choose cc hcc using hcc
  have h1 : ∀ x ∈ D.om, d • eigProj D.ρΩ σ x ∈ D.om := by
    intro x hx
    rw [smul_eigProj_eq _ hcc]
    exact D.om.sum_mem fun k _ => D.om.smul_mem _ (D.om_stable _ x hx)
  have h2 : ∀ (x y : D.om), (y : Ω) = d • eigProj D.ρΩ σ x →
      ι y = φ d • eigProj P.ρΩ σ' (ι x) := by
    intro x y e
    have hy : y = ∑ k, cc k • (⟨D.ρΩ (RingOfIntegers.basis E k) x, D.om_stable _ x x.2⟩ : D.om) := by
      apply Subtype.ext
      rw [e, smul_eigProj_eq _ hcc]
      simp
    rw [hy, map_sum, smul_eigProj_eq (cc := fun k => φ (cc k)) _
      (fun k => transfer_mul hAK hσ hφ (hcc k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ι.map_smulₛₗ, hred.lin]
  refine ⟨generatesDiff_map hAK hσ hφ hd, h1, h2,
    span_eigQuot h1 h2 (om'_le_om D) (span_om' hred hκ), span_eigQuot h1 h2 le_rfl ?_⟩
  rw [← hred.span_eq]
  congr 1
  ext w
  simp
end PositivityTheory.HtPt.Gb
