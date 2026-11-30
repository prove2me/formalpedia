-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_indicator_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:07:17.596924+00:00
-- url     : https://prove2.me/submissions/92f45e70-e30d-4e8f-b7d8-a8974108d433

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_df.hex_4a.Thm_GroundTheory_Automorphic_GodementJacquet_zeroBlock_blockDiag
import Theorems.hex_17.hex_6f.Thm_GroundTheory_Automorphic_GodementJacquet_eq_zeroBlock_of_invariant
import Theorems.hex_cc.hex_2b.Thm_GroundTheory_Automorphic_GodementJacquet_neg_le_blockOrd
import Theorems.hex_b7.hex_9c.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_of_le_indicator
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_comp_of_invariant
import Theorems.hex_05.hex_0e.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_zeroBlock_apply
import Theorems.hex_0e.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_exists_two_of_blockSize
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_21.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_mul
import Theorems.hex_db.hex_bf.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_of_mem_unipotentRadical
import Theorems.hex_a4.hex_72.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_coeffIntegrand
import Theorems.hex_60.hex_62.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_eq_qs_zpow
import Theorems.hex_e7.hex_bd.Thm_GroundTheory_Automorphic_GodementJacquet_detPow_mul
import Theorems.hex_9d.hex_06.Thm_GroundTheory_Automorphic_GodementJacquet_integral_eq_zero_of_cuspidal
import Theorems.hex_35.hex_a6.Thm_GroundTheory_Automorphic_GodementJacquet_isLocallyConstant_blockOrds
import Theorems.hex_81.hex_e0.Thm_GroundTheory_Automorphic_GodementJacquet_map_eq_one_of_mem_unipotentRadical
import Theorems.hex_5b.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_ordDet_of_mem_unipotentRadical
import Theorems.hex_b4.hex_e2.Thm_GroundTheory_Automorphic_GodementJacquet_zeroBlock_mul_unipotent
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (hc : IsCuspidal σ)
    (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ) (μ : Measure (levi F n β)) [μ.IsHaarMeasure]
    {Ψ : Matrix (Fin n) (Fin n) F → ℂ} {r A : ℕ}
    (hinv : ∀ X Y : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) →
      (∀ i j, β i ≠ β j → Y i j = 0) →
      (∀ i j, ∃ a ∈ 𝒪[F], Y i j = (uniformizer F : F) ^ r * a) → Ψ (X + Y) = Ψ X)
    (hsupp : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) → Ψ X ≠ 0 →
      ∀ i j, (uniformizer F : F) ^ A * X i j ∈ 𝒪[F])
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ X : Matrix (Fin n) (Fin n) F, (∀ i j, β i ≠ β j → X i j = 0) → ‖Ψ X‖ ≤ C)
    (w : W) (ℓ : Module.Dual ℂ W) {N : ℕ}
    (hN : ∀ m : levi F n β, ℓ (σ m w) ≠ 0 → ∀ (b : Set.range β) (t : ℤ),
      (blockSize β b : ℤ) * (t + N) ≤ blockOrd F b m → ∀ i j, blockOf β i = b →
        (uniformizer F : F) ^ (-t) * ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F])
    (s : ℂ) (hconv : ∀ (w' : W) (k : Set.range β → ℤ),
      ∫⁻ m, {m : levi F n β | ∀ b, k b ≤ blockOrd F b m}.indicator
        (fun m => ‖coeffIntegrand σ θ w' ℓ s m‖ₑ) m ∂μ < ⊤)
    {b : Set.range β} (hb : 2 ≤ blockSize β b) (Pr : (Set.range β → ℤ) → Prop)
    (hPr : ∀ v, Pr v → (blockSize β b : ℤ) * ((r : ℤ) + N) ≤ v b) :
    ∫ m, {m : levi F n β | Pr fun b' => blockOrd F b' m}.indicator
      (leviIntegrand σ θ Ψ w ℓ s) m ∂μ = 0 := by
  classical
  obtain ⟨i₀, j₀, hi₀, hij, hne⟩ := exists_two_of_blockSize hb
  set R : Set (levi F n β) := {m | Pr fun b' => blockOrd F b' m} with hR
  set G : levi F n β → ℂ := fun m => R.indicator (fun m =>
    Ψ (zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) * (θ m : ℂ) *
      detPow (m : GL (Fin n) F) s) m with hG
  have hpt : ∀ m, R.indicator (leviIntegrand σ θ Ψ w ℓ s) m = G m * ℓ (σ m w) := by
    intro m
    by_cases hm : m ∈ R
    · rw [Set.indicator_of_mem hm, hG]
      simp only
      rw [Set.indicator_of_mem hm, leviIntegrand]
      by_cases hℓ0 : ℓ (σ m w) = 0
      · rw [hℓ0, mul_zero, mul_zero]
      · rw [eq_zeroBlock_of_invariant hinv (mem_levi.1 m.2)
          (fun i j hi => hN m hℓ0 b r (hPr _ hm) i j hi)]
    · rw [Set.indicator_of_notMem hm, hG]
      simp only
      rw [Set.indicator_of_notMem hm, zero_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]

  have hRu : ∀ m u : levi F n β, (u : GL (Fin n) F) ∈ unipotentRadical F n (splitFun {i₀}) →
      (m * u ∈ R ↔ m ∈ R) := by
    intro m u hu
    have : (fun b' => blockOrd F b' (m * u)) = fun b' => blockOrd F b' m := by
      funext b'
      rw [blockOrd_mul, blockOrd_of_mem_unipotentRadical b' hu, add_zero]
    simp only [hR, Set.mem_ofPred_eq, this]
  refine integral_eq_zero_of_cuspidal hc μ hij hne ℓ (fun m u hu => ?_) (fun w' => ?_) w
  · simp only [hG]
    by_cases hm : m ∈ R
    · rw [Set.indicator_of_mem ((hRu m u hu).2 hm), Set.indicator_of_mem hm,
        zeroBlock_mul_unipotent hi₀ m hu, map_mul, map_eq_one_of_mem_unipotentRadical θ hθ hu,
        mul_one, Subgroup.coe_mul, detPow_mul, detPow_eq_qs_zpow (u : GL (Fin n) F),
        ordDet_of_mem_unipotentRadical hu, zpow_zero, mul_one]
    · rw [Set.indicator_of_notMem (fun h => hm ((hRu m u hu).1 h)), Set.indicator_of_notMem hm]
  ·
    let k : Set.range β → ℤ := fun b' =>
      if b' = b then (blockSize β b : ℤ) * ((r : ℤ) + N) else -((blockSize β b' : ℤ) * A)
    have hcont : Continuous fun m => G m * ℓ (σ m w') := by
      have hloc : IsLocallyConstant fun m : levi F n β => if m ∈ R then (1 : ℂ) else 0 :=
        (isLocallyConstant_blockOrds (F := F) (β := β)).comp
          (fun v => if Pr v then (1 : ℂ) else 0)
      have heq : (fun m => G m * ℓ (σ m w')) = fun m =>
          (if m ∈ R then (1 : ℂ) else 0) *
            (Ψ (zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) *
              coeffIntegrand σ θ w' ℓ s m) := by
        funext m
        simp only [hG, coeffIntegrand, Set.indicator]
        split_ifs <;> ring
      rw [heq]
      exact hloc.continuous.mul ((isLocallyConstant_comp_of_invariant hinv
        (fun m i j h => zeroBlock_blockDiag (mem_levi.1 m.2) i j h)
        (continuous_zeroBlock_apply b)).continuous.mul
          (continuous_coeffIntegrand hσ θ hθ w' ℓ s))
    refine integrable_of_le_indicator hcont hC0 (hconv w' k) fun m => ?_
    simp only [hG]
    by_cases hm : m ∈ R
    · rw [Set.indicator_of_mem hm]
      by_cases h0 : Ψ (zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) = 0
      · rw [h0, zero_mul, zero_mul, zero_mul, norm_zero]
        exact mul_nonneg hC0 (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
      · have hmE : m ∈ {m : levi F n β | ∀ b', k b' ≤ blockOrd F b' m} := by
          intro b'
          by_cases hb' : b' = b
          · subst hb'
            simp only [k, if_pos rfl]
            exact hPr _ hm
          · simp only [k, if_neg hb']
            refine neg_le_blockOrd fun i j hi => ?_
            have := hsupp _ (zeroBlock_blockDiag (mem_levi.1 m.2)) h0 i j
            simpa [zeroBlock, hi, hb'] using this
        rw [Set.indicator_of_mem hmE]
        have : Ψ (zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) * (θ m : ℂ) *
            detPow (m : GL (Fin n) F) s * ℓ (σ m w') =
            Ψ (zeroBlock b ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) *
              coeffIntegrand σ θ w' ℓ s m := by
          simp only [coeffIntegrand]; ring
        rw [this, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _ (zeroBlock_blockDiag (mem_levi.1 m.2)))
          (norm_nonneg _)
    · rw [Set.indicator_of_notMem hm, zero_mul, norm_zero]
      exact mul_nonneg hC0 (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
end GroundTheory.Automorphic.GodementJacquet
