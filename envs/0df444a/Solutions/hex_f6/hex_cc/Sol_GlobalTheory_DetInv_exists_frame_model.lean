-- Prove2me | solution 1 for GlobalTheory.DetInv.exists_frame_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:46:43.378499+00:00
-- url     : https://prove2.me/submissions/66b9953f-df66-4d0c-81d8-6c15dbb4f0ab

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonStatement
import Definitions.hex_6d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjectionStatement
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionIntertwiningStatement
import Definitions.hex_17.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTensorExists
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantProperty
import Theorems.hex_ca.hex_21.Thm_GlobalTheory_DetInv_exists_poly_of_adjoin
import Theorems.hex_8b.hex_6e.Thm_GlobalTheory_DetInv_exists_poly_of_elt
import Theorems.hex_bc.hex_c7.Thm_GlobalTheory_DetInv_exists_elt_of_poly
import Theorems.hex_88.hex_ec.Thm_GlobalTheory_DetInv_surjective_of_pow_mem_range
import Theorems.hex_b4.hex_03.Thm_GlobalTheory_AinfXi_ainf_local_xi_order
import Theorems.hex_5b.hex_71.Thm_GlobalTheory_DetInv_theta_tensor_exists
import Theorems.hex_d0.hex_3d.Thm_GlobalTheory_T_determinant_frame_comparison
import Theorems.hex_8c.hex_03.Thm_GlobalTheory_T_exists_theta_projection
import Theorems.hex_3b.hex_b0.Thm_GlobalTheory_T_theta_projection_intertwining
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_card_ringHom_to_integers_eq_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (α : Λ), Algebra.adjoin ℤ_[p] {α} = ⊤ → ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ D : Datum ε h Λ, ∃ Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C), (∀ l z σ, Φ ((actH D l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ) ∧ ∀ z, (∀ i, z i ∈ (algebraMap O C).range) ↔ ∀ i, ∃ f : Polynomial O, ∀ σ, Φ z σ i = algebraMap O C (f.eval (σ α)) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ α hα N h hh D
  obtain ⟨-, -, -, hθ, -⟩ := GlobalTheory.AinfXi.ainf_local_xi_order p C v O hv ε hε
  obtain ⟨-, eM, -, hM, -⟩ := GlobalTheory.T.determinant_frame_comparison p C v O hv ε hε Λ N h hh D
  have hf : ∀ σ : Λ →+* O, ∃ f : RL p O Λ →+* O, IsTheta σ f := fun σ =>
    (theta_tensor_exists p C v O hv ε hε Λ σ).imp fun f hf => hf.1
  choose f hf using hf
  have hπ : ∀ σ : Λ →+* O, ∃ π, IsProj C eM (f σ) π := fun σ =>
    GlobalTheory.T.exists_theta_projection p O C Λ N h σ (f σ) eM (hf σ)
  choose π hπ using hπ
  obtain ⟨hfin, hcard⟩ := GlobalTheory.card_ringHom_to_integers_eq_finrank p C v O hv Λ
  have hinj : Function.Injective fun σ : Λ →+* O => algebraMap O C (σ α) := by
    intro σ τ hστ
    have h1 : σ α = τ α := hv.hom_inj hστ
    ext l
    obtain ⟨g, hg⟩ := exists_poly_of_adjoin (O := O) α hα l
    rw [hg σ _ (hf σ), hg τ _ (hf τ), h1]
  have hsurj : Function.Surjective (LinearMap.pi π) := by
    refine surjective_of_pow_mem_range _ _ hinj fun i k => ?_
    refine ⟨fun j => algebraMap O C (WittVector.fontaineTheta O p
      (eM (Pi.single i ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] (α ^ k))) j)), ?_⟩
    funext σ
    rw [LinearMap.pi_apply, hπ σ]
    funext j
    simp only [Pi.single_apply]
    split_ifs
    · rw [hf σ]; simp
    · simp
  have hrk : Module.finrank C (Fin h → C) = Module.finrank C ((Λ →+* O) → Fin N → C) := by
    haveI := Fintype.ofFinite (Λ →+* O)
    rw [Module.finrank_pi_fintype C (M := fun _ : Λ →+* O => Fin N → C)]
    rw [Nat.card_eq_fintype_card] at hcard
    simp [hcard, hh]
  have hi : Function.Injective (LinearMap.pi π) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).mpr hsurj
  have hb : Function.Bijective (LinearMap.pi π) := ⟨hi, hsurj⟩
  refine ⟨LinearEquiv.ofBijective (LinearMap.pi π) hb, ?_, ?_⟩
  · intro l z σ
    have hmat : IsMat eM eM (D.ρM l)
        (Matrix.diagonal fun _ : Fin N => ((1 : Ainf p O) ⊗ₜ[ℤ_[p]] l : RL p O Λ)) := by
      intro w
      rw [← hM l w]
      congr 1
      funext j
      simp [Matrix.mulVec_diagonal]
    have key := GlobalTheory.T.theta_projection_intertwining p O C Λ N h (f σ) eM eM (π σ) (π σ) _ _ (hπ σ) (hπ σ) hmat z
    simp only [LinearEquiv.ofBijective_apply, LinearMap.pi_apply]
    have e1 : (actH D l).map (algebraMap O C) *ᵥ z = redC C (D.ρM l) z := by
      simp only [actH, redC, Matrix.map_map, Matrix.toLin'_apply, RingHom.coe_comp]
    rw [e1, key, Matrix.diagonal_map (map_zero _)]
    funext j
    rw [Matrix.mulVec_diagonal, RingHom.comp_apply, hf σ]
    simp
  · intro z
    simp only [LinearEquiv.ofBijective_apply, LinearMap.pi_apply]
    constructor
    · intro hz i
      choose t ht using hz
      choose a ha using fun j => hθ (t j)
      have e : z = fun j => algebraMap O C (WittVector.fontaineTheta O p (eM (eM.symm a) j)) := by
        funext j
        rw [eM.apply_symm_apply, ha, ht]
      obtain ⟨P, hP⟩ := exists_poly_of_elt α hα (eM.symm a i)
      refine ⟨P, fun σ => ?_⟩
      rw [e, hπ σ, ← hP σ _ (hf σ)]
    · intro hz
      choose P hP using hz
      choose r hr using fun i => exists_elt_of_poly hθ α (P i)
      have e : z = fun j => algebraMap O C (WittVector.fontaineTheta O p (eM r j)) := by
        apply hi
        funext σ
        rw [LinearMap.pi_apply, LinearMap.pi_apply, hπ σ]
        funext i
        rw [hP, hr i σ _ (hf σ)]
      intro j
      rw [e]
      exact ⟨_, rfl⟩
end GlobalTheory.DetInv
