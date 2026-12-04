-- Prove2me | solution 1 for GlobalTheory.PosOne.symDbl_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:36:30.107635+00:00
-- url     : https://prove2.me/submissions/e94d3bf1-659a-44ba-8498-ae8e7595b969

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulOfSupport
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenbergStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegralStatement
import Definitions.hex_e5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearPositionMiddleVertexStatement
import Definitions.hex_7a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearIsQuotIntTIntStatement
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Theorems.hex_1a.hex_01.Thm_GlobalTheory_PosOne_bilPos_exUp_exists
import Theorems.hex_59.hex_5e.Thm_GlobalTheory_PosOne_exists_fj_of_exUp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FourierJacobiAverage_app_coe
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
import Theorems.hex_ea.hex_92.Thm_GlobalTheory_QuotInt_quotInt_unique_exists
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_1c.hex_8f.Thm_GlobalTheory_T_exists_bilinear_position_middle_vertex
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_T_exists_linear_isQuotInt_tInt_alt
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_T_fourierJacobi_target_bilinear_form_integral
import Theorems.hex_90.hex_eb.Thm_GlobalTheory_T_schwartzBruhat_self_average_heisenberg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.PosOneIntegral.omRight_apply



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth)
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.PosOne
namespace GlobalTheory.PosOne
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n₀ n₁ n₂ : Type) [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (c ρ : ℕ) (_ : c + 1 = 2 * ρ) (ψ : AddChar k Circle) (_ : Continuous ψ) (_ : ψ ≠ 1) (ν : Measure k) (_ : IsSelfDual ψ ν) (μ₁ μ₂ : kˣ →* ℂˣ) (_ : IsOpen (μ₁.ker : Set kˣ)) (_ : IsOpen (μ₂.ker : Set kˣ)) (m₁ : Measure (GL n₁ k)) [m₁.IsHaarMeasure] (G₁ : Measure (GL (n₁ ⊕ Fin (c + 1)) k)) [G₁.IsHaarMeasure] (m₂ : Measure (GL n₂ k)) [m₂.IsHaarMeasure] (G₂ : Measure (GL (n₂ ⊕ Fin c) k)) [G₂.IsHaarMeasure] (A : Type) [AddCommGroup A] [Module ℂ A] (σ : Representation ℂ (GL (n₂ ⊕ Fin c) k) A) (_ : IsSmoothRep σ) (T : SB (Matrix n₁ n₀ k) →ₗ[ℂ] SB (Matrix n₂ n₁ k) →ₗ[ℂ] A →ₗ[ℂ] ℂ) (_ : TriPos ψ μ₁ μ₂ ρ σ T) (F : A) (Φ₁ : SB (Matrix (n₁ ⊕ Fin (c + 1)) (n₀ ⊕ Fin (c + 1 + 1)) k)) (Φ₂ : SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k)), ∃! z, SymDbl ψ ν m₁ G₁ m₂ G₂ μ₁ μ₂ ρ σ T F Φ₁.1 Φ₂.1 z := by
  intro k _ _ _ _ _ _ n₀ n₁ n₂ _ _ _ _ _ _ c ρ hcρ ψ hψ hψ1 ν hν μ₁ μ₂ hμ₁ hμ₂ m₁ _ G₁ _ m₂ _ G₂ _ A _ _ σ hσ
    T hT F Φ₁ Φ₂
  have := hν.1
  have h1 : 1 ≤ ρ := by omega
  have hρc : ρ ≤ c := by omega

  let ρ₁ : Representation ℂ (GL (n₁ ⊕ Fin (c + 1)) k) (SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k)) :=
    (omR μ₂).comp (MonoidHom.inl (GL (n₁ ⊕ Fin (c + 1)) k) (GL (n₂ ⊕ Fin c) k))
  have hρ₁v : ∀ g (Φ : SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k)), (ρ₁ g Φ).1 = om μ₂ g 1 Φ.1 :=
    fun _ _ => rfl
  have hρ₁s : IsSrc μ₂ ρ₁ := hρ₁v
  have hρ₁ : IsSmoothRep ρ₁ := by
    intro Φ
    have := omR_smooth (a := n₁ ⊕ Fin (c + 1)) (b := n₂ ⊕ Fin c) hμ₂ Φ
    exact this.preimage (continuous_id.prodMk continuous_const)

  let ρ₀ : Representation ℂ (GL (n₀ ⊕ Fin (c + 1 + 1)) k)
      (SB (Matrix (n₁ ⊕ Fin (c + 1)) (n₀ ⊕ Fin (c + 1 + 1)) k)) :=
    (omR μ₁).comp (MonoidHom.inl (GL (n₀ ⊕ Fin (c + 1 + 1)) k) (GL (n₁ ⊕ Fin (c + 1)) k))
  have hρ₀s : IsSrc μ₁ ρ₀ := fun _ _ => rfl

  obtain ⟨b, hbpos, hbq, -⟩ := GlobalTheory.T.exists_bilinear_position_middle_vertex k n₀ n₁ n₂ c ρ hcρ ψ hψ hψ1 ν hν μ₁ μ₂ hμ₁ hμ₂ m₁ G₁ m₂ G₂ A σ hσ
    T hT F ρ₁ hρ₁s

  obtain ⟨B, hBpos, hBb⟩ := bilPos_exUp_exists (c := c + 1) h1 (by omega) hψ hψ1 ν hρ₁ hbpos
  obtain ⟨fj, hrep, hfj⟩ := exists_fj_of_exUp (c := c + 1) h1 (by omega) hψ hψ1 hν hρ₁ hbpos.1 hBpos.1 hBb

  have hw : ∀ h Ψ (Φ₀ : SB (n₁ → k)), IsQuotInt ν m₂ G₂ ρ
      (fun h' => app (T Ψ) (opEFJ ψ ν ρ Φ₀.1 (om μ₂ h h' Φ₂.1)) (σ h' F)) (fj Ψ (ρ₁ h Φ₂) Φ₀) := by
    intro h Ψ Φ₀
    obtain ⟨-, hav⟩ := GlobalTheory.T.schwartzBruhat_self_average_heisenberg k n₂ n₁ c ρ h1 hρc ψ hψ hψ1 ν hν μ₂ hμ₂ (ρ₁ h Φ₂)
    obtain ⟨hmem, hop, hL⟩ := hav Φ₀
    have e1 := hbq Ψ ⟨_, hmem⟩
    have e2 : b Ψ ⟨_, hmem⟩ = fj Ψ (ρ₁ h Φ₂) Φ₀ := by
      rw [hfj, ← hL ρ₁ hρ₁s (b Ψ)]
      exact (GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage.app_coe (b Ψ) ⟨_, hmem⟩).symm
    rw [e2] at e1
    convert e1 using 2 with h'
    simp only [tInt, hop]
    congr 3
    rw [hρ₁v]
    have := congrArg Subtype.val (omR_mul μ₂ (1 : GL (n₁ ⊕ Fin (c + 1)) k) h h' 1 Φ₂)
    simp only [omR_val, one_mul, mul_one] at this
    exact this.symm

  have hiff := GlobalTheory.T.fourierJacobi_target_bilinear_form_integral k n₁ n₀ (c + 1) ρ h1 (by omega) ψ hψ hψ1 ν hν μ₁ hμ₁ m₁ G₁ _ ρ₁ hρ₁ fj B hrep hBpos
    Φ₂ Φ₁
  obtain ⟨Rr, hRr, -⟩ := GlobalTheory.T.exists_linear_isQuotInt_tInt_alt k n₁ n₀ (c + 1) (ρ + 1) (by omega) (by omega) ψ hψ hψ1 ν μ₁ hμ₁ m₁ G₁ _ ρ₁
    hρ₁ B hBpos Φ₂ ρ₀ hρ₀s
  refine ⟨Rr Φ₁, ⟨_, hw, (hiff _).1 (hRr Φ₁)⟩, ?_⟩
  rintro z ⟨w, hw', hz⟩
  have ew : w = fun h Ψ Φ₀ => fj Ψ (ρ₁ h Φ₂) Φ₀ := by
    funext h Ψ Φ₀
    exact (GlobalTheory.QuotInt.quotInt_unique_exists k n₂ c ρ h1 hρc ν m₂ G₂ _).1 _ _ (hw' h Ψ Φ₀) (hw h Ψ Φ₀)
  subst ew
  exact (GlobalTheory.QuotInt.quotInt_unique_exists k n₁ (c + 1) (ρ + 1) (by omega) (by omega) ν m₁ G₁ _).1 _ _
    ((hiff z).2 hz) (hRr Φ₁)
end GlobalTheory.PosOne
