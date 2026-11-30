-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Frame.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:01:13.940313+00:00
-- url     : https://prove2.me/submissions/cb3164f5-6944-47ca-a15b-5afcbc3c0426

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
import Definitions.hex_f0.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSymplecticBasisLagrangianBetween
import Definitions.hex_45.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticUnipotentShape
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Theorems.hex_36.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_T_fix_of_smul
import Theorems.hex_4d.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_T_isometry
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_symplecticBasis_lagrangian_between
import Theorems.hex_cb.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Flat_symplectic_unipotent_shape
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open Filter Topology Matrix Metric GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Frame
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Frame
theorem _root_.solution (L : LogPeriods n a g Λ) :
    ∃ (bas : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (B : Fin a → Matrix (Fin g) (Fin g) ℤ),
      (∀ i j, L.E (bas (.inl i)) (bas (.inl j)) = 0 ∧ L.E (bas (.inr i)) (bas (.inr j)) = 0 ∧
        L.E (bas (.inl i)) (bas (.inr j)) = if i = j then -1 else 0) ∧
      (∀ i, ∃ k : ℤ, k ≠ 0 ∧ k • bas (.inl i) ∈ L.W) ∧
      (∀ i k, L.T i (bas (.inl k)) = bas (.inl k)) ∧ (∀ i, (B i)ᵀ = B i) ∧
      ∀ i j, L.T i (bas (.inr j)) = bas (.inr j) + ∑ k, B i j k • bas (.inl k) := by
  haveI := L.free
  haveI := L.fin
  obtain ⟨b0, hb0, hW, -⟩ := exists_symplecticBasis_lagrangian_between g Λ L.E L.alt L.unimod
    L.rank L.W L.coiso
  let u : Fin g ⊕ Fin g → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hu : ∀ i, IsUnit (u i) := by rintro (i | i) <;> simp [u]
  let bas := b0.isUnitSMul hu
  have hl : ∀ i, bas (.inl i) = b0 (.inl i) := by
    intro i; simp [bas, u, Module.Basis.isUnitSMul_apply]
  have hr : ∀ i, bas (.inr i) = - b0 (.inr i) := by
    intro i; simp [bas, u, Module.Basis.isUnitSMul_apply]
  have hsym : ∀ i j, L.E (bas (.inl i)) (bas (.inl j)) = 0 ∧
      L.E (bas (.inr i)) (bas (.inr j)) = 0 ∧
      L.E (bas (.inl i)) (bas (.inr j)) = if i = j then -1 else 0 := by
    intro i j
    obtain ⟨h1, h2, h3⟩ := hb0 i j
    refine ⟨by rw [hl, hl, h1], by rw [hr, hr]; simp [h2], ?_⟩
    rw [hl, hr, map_neg, h3]
    split_ifs <;> simp
  have hfix : ∀ i k, L.T i (bas (.inl k)) = bas (.inl k) := by
    intro i k
    obtain ⟨m, hm, hx⟩ := hW k
    rw [hl]
    exact T_fix_of_smul L i hm hx
  have hshape := fun i => symplectic_unipotent_shape g Λ (-L.E) bas
    (fun x => by simp [L.alt x])
    (fun p q => by
      obtain ⟨h1, h2, h3⟩ := hsym p q
      refine ⟨by simp [h1], by simp [h2], ?_⟩
      simp only [LinearMap.neg_apply, h3]
      split_ifs <;> simp)
    (L.T i) (fun x y => by simp [T_isometry L i x y]) (hfix i)
  choose B hBs hBt using hshape
  exact ⟨bas, B, hsym, fun i => by rw [hl]; exact hW i, hfix, hBs, hBt⟩
end GlobalTheory.CompanionTheory.Ar.Flat.Frame
