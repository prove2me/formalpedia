-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfN.perfNoeth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:09:50.867364+00:00
-- url     : https://prove2.me/submissions/96a67f41-407c-4b47-bb98-df53899d3412

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_03.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyProjectorComplexBoundedStatement
import Definitions.hex_d7.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjectorStatement
import Definitions.hex_e6.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteChains
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_CompanionTheory_PerfN_QIsoAt_transport
import Theorems.hex_73.hex_e1.Thm_GlobalTheory_CompanionTheory_PerfN_flat_Cn
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_9d.hex_58.Thm_GlobalTheory_T_chain_homotopy_finite_projector
import Theorems.hex_59.hex_6e.Thm_GlobalTheory_T_homotopy_projector_complex_bounded
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfN
namespace GlobalTheory.CompanionTheory.PerfN
theorem _root_.solution : CxSt → DictSt → PerfNoethSt := by
  intro hCx hD R _ P _ _ F hN hfl hf0 hfs
  obtain ⟨hd, -⟩ := hCx R Pᵒᵖ F
  obtain ⟨e₀, e₁, e₂, e₃, -, -, -, -, h0, h1, h2⟩ := hD R Pᵒᵖ F
  obtain ⟨e, h, B, i1, i2, i3, i4, i5⟩ := GlobalTheory.T.chain_homotopy_finite_projector P F
  have := fun n ↦ flat_Cn P F hfl n
  obtain ⟨Q, ψ, f1, f2, f3, f4⟩ := GlobalTheory.T.homotopy_projector_complex_bounded (fun n ↦ Cn F n) (dn F) hd e h B i1 i2 i3 i4 i5 hf0 hfs
  have g₀ : ∀ x, e₁ (dn F 0 x) = d0 F (e₀ x) := h0
  have g₁ : ∀ x, e₂ (dn F 1 x) = d1 F (e₁ x) := h1
  have g₂ : ∀ x, e₃ (dn F 2 x) = d2 F (e₂ x) := h2
  have k : ∀ n x, ψ (n + 1) ((Q.d n (n + 1)).hom x) = dn F n (ψ n x) := fun n x ↦
    LinearMap.congr_fun (f3 n) x
  have lt : ∀ {A B A' B' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B'] [Module R A]
      [Module R B] [Module R A'] [Module R B'] (M : ModuleCat.{0} R) (u : A ≃ₗ[R] A') (v : B ≃ₗ[R] B')
      (b : A →ₗ[R] B) (b' : A' →ₗ[R] B'), (∀ x, v (b x) = b' (u x)) →
      ∀ x, (v : B →ₗ[R] B').lTensor M (b.lTensor M x) = b'.lTensor M ((u : A →ₗ[R] A').lTensor M x) := by
    intro A B A' B' _ _ _ _ _ _ _ _ M u v b b' h x
    have : (v : B →ₗ[R] B') ∘ₗ b = b' ∘ₗ (u : A →ₗ[R] A') := LinearMap.ext h
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, this]
  have bij : ∀ {A A' : Type} [AddCommGroup A] [AddCommGroup A'] [Module R A] [Module R A'] (M : ModuleCat.{0} R)
      (u : A ≃ₗ[R] A'), Function.Bijective ((u : A →ₗ[R] A').lTensor M) := fun M u ↦
    (u.lTensor M).bijective
  refine ⟨Q.X 0, Q.X 1, Q.X 2, Q.X 3, (Q.d 0 1).hom, (Q.d 1 2).hom, (Q.d 2 3).hom, (e₀ : _ →ₗ[R] _) ∘ₗ ψ 0,
    (e₁ : _ →ₗ[R] _) ∘ₗ ψ 1, (e₂ : _ →ₗ[R] _) ∘ₗ ψ 2, ⟨f1 0, f2 0⟩, ⟨f1 1, f2 1⟩, ⟨f1 2, f2 2⟩, ⟨f1 3, f2 3⟩,
    ?_, ?_, ?_, ?_, ⟨(e₃ : _ →ₗ[R] _) ∘ₗ ψ 3, ?_⟩, fun M ↦ ?_⟩
  · exact congrArg ModuleCat.Hom.hom (Q.d_comp_d 0 1 2)
  · exact congrArg ModuleCat.Hom.hom (Q.d_comp_d 1 2 3)
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, k]
    exact g₀ _
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [k 1]; exact g₁ _
  · refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [k 2]; exact g₂ _
  · obtain ⟨q0, qs⟩ := f4 M
    rw [LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.lTensor_comp]
    exact ⟨QIsoAt.transport LinearMap.id _ _ Function.surjective_id (bij M e₀) (bij M e₁).1
        (fun x ↦ by simp) (lt M e₀ e₁ _ _ g₀) q0,
      QIsoAt.transport _ _ _ (bij M e₀).2 (bij M e₁) (bij M e₂).1 (lt M e₀ e₁ _ _ g₀) (lt M e₁ e₂ _ _ g₁) (qs 0),
      QIsoAt.transport _ _ _ (bij M e₁).2 (bij M e₂) (bij M e₃).1 (lt M e₁ e₂ _ _ g₁) (lt M e₂ e₃ _ _ g₂) (qs 1)⟩
end GlobalTheory.CompanionTheory.PerfN
