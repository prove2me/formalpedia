-- Prove2me | solution 1 for GlobalTheory.DblInv.tensorVal_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:20:26.29986+00:00
-- url     : https://prove2.me/submissions/d0eed3c4-bc34-40e7-9526-d2d736e42a6a

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Definitions.hex_9e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegral
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenberg
import Definitions.hex_ce.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFourierJacobiSubgroupIffParabolicMulColumn
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAvgForm
import Theorems.hex_3e.hex_3b.Thm_P2M_GlobalTheory_DblInv_om_smul__686a4fb7401b
import Theorems.hex_ad.hex_9f.Thm_GlobalTheory_DblInv_tInt_left
import Theorems.hex_a8.hex_dd.Thm_GlobalTheory_DblInv_tInt_right
import Theorems.hex_a6.hex_91.Thm_GlobalTheory_DblInv_avg_RFJ
import Theorems.hex_72.hex_65.Thm_GlobalTheory_DblInv_exists_avg_form
import Theorems.hex_91.hex_ff.Thm_GlobalTheory_DblInv_pair_last
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FourierJacobiAverage_app_coe
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_0a.hex_9a.Thm_GlobalTheory_RootEx_Unfolding_orbit_locallyConstant
import Theorems.hex_58.hex_26.Thm_GlobalTheory_SplitWeil_Model_om_mem_SB
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_74.hex_ec.Thm_GlobalTheory_SplitWeil_om_mem_SB
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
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
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents RFJ app_coe)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth orbit_locallyConstant opL)
noncomputable section
open GlobalTheory GlobalTheory.DblInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {n₀ n₁ n₂ : Type} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
namespace GlobalTheory.DblInv
theorem _root_.solution {ρ : ℕ} (hcρ : c + 1 = 2 * ρ) {ψ : AddChar k Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    {ν : Measure k} (hν : IsSelfDual ψ ν) {μ₁ μ₂ : kˣ →* ℂˣ} (hμ₂ : IsOpen (μ₂.ker : Set kˣ))
    {τ : Representation ℂ (GL (n₂ ⊕ Fin c) k) A}
    {T : SB (Matrix n₁ n₀ k) →ₗ[ℂ] SB (Matrix n₂ n₁ k) →ₗ[ℂ] A →ₗ[ℂ] ℂ} (hT : TriPos ψ μ₁ μ₂ ρ τ T) (F : A)
    {L₀ : Level (GL (n₀ ⊕ Fin (c + 1 + 1)) k)} {L₁ : Level (GL (n₁ ⊕ Fin (c + 1)) k)} {L₂ : Level (GL (n₂ ⊕ Fin c) k)}
    (Φ₁ : SB (Matrix (n₁ ⊕ Fin (c + 1)) (n₀ ⊕ Fin (c + 1 + 1)) k)) (Φ₂ : SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k))
    (t₁ : HasTypes μ₁ L₀ L₁ Φ₁.1) (t₂ : HasTypes μ₂ L₁ L₂ Φ₂.1)
    (hF : ∀ j : L₂.J, τ (j : GL (n₂ ⊕ Fin c) k) F = (L₂.lam j : ℂ) • F) (a x y)
    {r} (hr : r ∈ RFJ k n₁ (c + 1) ρ) {j} (hj : j ∈ L₁.J) {r'} (hr' : r' ∈ R k n₂ c ρ) {j'} (hj' : j' ∈ L₂.J) {z z' : ℂ}
    (hz' : HasTensorVal (fun Ψ Φ₀ => app (T Ψ) (opEFJ ψ ν ρ Φ₀.1 (om μ₂ (r * x * j) (r' * y * j') Φ₂.1)) (τ (r' * y * j') F))
      (fl ψ ν μ₁ ρ (om μ₁ a (r * x * j) Φ₁.1)) z')
    (hz : HasTensorVal (fun Ψ Φ₀ => app (T Ψ) (opEFJ ψ ν ρ Φ₀.1 (om μ₂ x y Φ₂.1)) (τ y F))
      (fl ψ ν μ₁ ρ (om μ₁ a x Φ₁.1)) z) : z' = z := by
  have := hν.1
  simp only [pair_last hcρ hψ hψ1 hν hμ₂ (hT.1 _) F Φ₂ j' (L₂.lam ⟨j', hj'⟩) (t₂.2 ⟨j', hj'⟩) (hF ⟨j', hj'⟩) hr'] at hz'
  obtain ⟨ρ₁, B, hρ₁, hB, H⟩ := exists_avg_form hcρ hψ hψ1 hν hμ₂ hT (τ y F)
  let Φ₁' : SB (Matrix (n₁ ⊕ Fin (c + 1)) (n₀ ⊕ Fin (c + 1 + 1)) k) := ⟨om μ₁ a 1 Φ₁.1, om_mem_SB μ₁ a 1 Φ₁.2⟩
  let Φ₂' : SB (Matrix (n₂ ⊕ Fin c) (n₁ ⊕ Fin (c + 1)) k) := ⟨om μ₂ 1 y Φ₂.1, om_mem_SB μ₂ 1 y Φ₂.2⟩
  have e1 : ∀ h, om μ₁ a h Φ₁.1 = om μ₁ 1 h Φ₁'.1 := fun h => by
    rw [show Φ₁'.1 = om μ₁ a 1 Φ₁.1 from rfl, ← om_mul, one_mul, mul_one]
  have e2 : ∀ h, om μ₂ h y Φ₂.1 = om μ₂ h 1 Φ₂'.1 := fun h => by
    rw [show Φ₂'.1 = om μ₂ 1 y Φ₂.1 from rfl, ← om_mul, one_mul, mul_one]
  rw [e1, e2] at hz hz'
  rw [H _ _ _ _ hz, H _ _ _ _ hz', mul_assoc r]
  have q1 : om μ₁ 1 j Φ₁'.1 = (((L₁.lam ⟨j, hj⟩)⁻¹ : ℂˣ) : ℂ) • Φ₁'.1 := by
    rw [← e1, show Φ₁'.1 = om μ₁ a 1 Φ₁.1 from rfl, ← om_smul', ← t₁.2 ⟨j, hj⟩, ← om_mul, one_mul, mul_one]
  have q2 : ρ₁ j Φ₂' = (L₁.lam ⟨j, hj⟩ : ℂ) • Φ₂' := Subtype.ext (by
    rw [hρ₁, ← e2, Submodule.coe_smul, show Φ₂'.1 = om μ₂ 1 y Φ₂.1 from rfl, ← om_smul', ← t₂.1 ⟨j, hj⟩, ← om_mul, one_mul,
      mul_one])
  rw [avg_RFJ (by omega) (by omega) ν _ (fun g u hu h => ?_) hr]
  · simp only [← mul_assoc, tInt_right ψ ν μ₁ (ρ + 1) ρ₁ B Φ₂' Φ₁'.1 j _ q1 q2]
  · rw [tInt_left (by omega) (by omega) hψ ν μ₁ hB Φ₂' Φ₁' g u hu, ← Real.rpow_neg_one]
    congr 3
    have : ((c + 1 : ℕ) : ℝ) = ((2 * ρ : ℕ) : ℝ) := by rw [hcρ]
    rw [this]
    push_cast
    ring
end GlobalTheory.DblInv
