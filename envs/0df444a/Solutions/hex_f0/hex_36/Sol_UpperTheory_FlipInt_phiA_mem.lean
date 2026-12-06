-- Prove2me | solution 1 for UpperTheory.FlipInt.phiA_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:00:42.812023+00:00
-- url     : https://prove2.me/submissions/273bd888-fcfb-4461-a187-9aefee89e60c

import Mathlib
import Definitions.hex_cf.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OmAUnipFourierInv
import Definitions.hex_5d.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralMemAddSubgroupOfRamifiedTwistedInvariant
import Definitions.hex_97.hex_99.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrame
import Definitions.hex_f5.hex_67.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralUnitCharOfConductorLe
import Definitions.hex_05.hex_ee.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolSelfEqOneOfOpenSubgroupLeKO
import Definitions.hex_a7.hex_21.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSumBlockTransposeInvEq
import Definitions.hex_04.hex_e2.Def_Development_AutomorphicArithmetic_DivisorFrames_NuDetMulSliceBBlockAction
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensorStatement
import Definitions.hex_6a.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FlipInt
import Theorems.hex_48.hex_d9.Thm_GlobalTheory_SplitFlip_Model_isPrimFrame_mul
import Theorems.hex_c2.hex_30.Thm_GlobalTheory_SplitFlip_det_diagGL
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_SplitFlip_gdet_mul
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SplitFlip_invT_val
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_SplitFlip_latA_blockLat
import Theorems.hex_36.hex_05.Thm_GlobalTheory_SplitFlip_mem_shellSet
import Theorems.hex_37.hex_7e.Thm_GlobalTheory_SplitFlip_smul_diagLat
import Theorems.hex_94.hex_5e.Thm_GlobalTheory_SplitFlip_splitTheta_fFun_frameFirstBlock_mul
import Theorems.hex_a7.hex_e2.Thm_GlobalTheory_SplitFlip_vecMul_blockScale_mem
import Theorems.hex_78.hex_d4.Thm_UpperTheory_FlipInt_Lo_mono
import Theorems.hex_f5.hex_fe.Thm_UpperTheory_FlipInt_Lo_mul
import Theorems.hex_ab.hex_e0.Thm_UpperTheory_FlipInt_Lo_pow
import Theorems.hex_3d.hex_02.Thm_UpperTheory_FlipInt_Lo_prod
import Theorems.hex_29.hex_c5.Thm_UpperTheory_FlipInt_Lo_zero
import Theorems.hex_c9.hex_5b.Thm_UpperTheory_FlipInt_chiZ_KO
import Theorems.hex_ab.hex_c6.Thm_UpperTheory_FlipInt_chiZ_apply
import Theorems.hex_3e.hex_f2.Thm_UpperTheory_FlipInt_val_mul_le
import Theorems.hex_12.hex_a1.Thm_UpperTheory_exists_mem_KO_eq_stdFrame_mul_of_isPrimFrame
import Theorems.hex_f4.hex_ec.Thm_UpperTheory_integral_mem_addSubgroup_of_ramified_twisted_invariant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.SplitFlip
end
end
section
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.SplitFlip
end
end
section
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
noncomputable section
namespace UpperTheory.FlipInt
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
theorem smallF_mem {A D : Type} [Fintype A] [DecidableEq A] {n : ℕ} [Fintype D] [DecidableEq D]
    (μ : Measure (GL (Fin n) k)) [μ.IsHaarMeasure] {J : Subgroup (GL (Fin n) k)} (hJo : IsOpen (J : Set (GL (Fin n) k)))
    (hJK : J ≤ KO k (Fin n)) (hμ : μ (J : Set (GL (Fin n) k)) = 1)
    (σ : A ⊕ Fin n ≃ D) {ν : kˣ →* ℂˣ} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hν : CondLE ϖ e ν) (hram : ¬ IsUnram ν)
    {q C a : ℕ} (hC : chiZ ν ((Fintype.card D : ℂ) / 2) ϖ⁻¹ ∈ Lo q C) (c c' : D → kˣ) (hcc : ∀ j, c j * c' j = (ϖ ^ e)⁻¹)
    {Ψ : Matrix (Fin n) D k → ℂ} (hΨ : HasDepth ϖ e (diagLat c) Ψ) (hΨa : ∀ X, Ψ X ∈ Lo q a)
    (hinv : ∀ j ∈ J, ∀ Y, Ψ (j.val * Y) * (ν (gdet j) : ℂ) = Ψ Y) {u : GL D k} (hu : u ∈ KO k D) :
    smallF μ ν Ψ (Y0 k σ * (u * diagGL fun j => (c' j)⁻¹).val) ∈ Lo q (a + n * (e * C)) := by
  have hu' := (mem_KO_iff u).1 hu
  have hY0 : ∀ i j, Y0 k σ i j ∈ 𝒪[k] := fun i j => by
    simp only [Y0, of_apply]; split_ifs <;> simp
  have hent : ∀ (g : Matrix (Fin n) (Fin n) k) i j, (g * (Y0 k σ * (u * diagGL fun j => (c' j)⁻¹).val)) i j =
      (g * Y0 k σ * u.val) i j * (((c' j)⁻¹ : kˣ) : k) := fun g i j => by
    rw [Units.val_mul, diagGL_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_diagonal]
  have hv0 : ∀ x : kˣ, 0 < valuation k (x : k) := fun x => zero_lt_iff.2 (by simp)
  refine UpperTheory.integral_mem_addSubgroup_of_ramified_twisted_invariant μ J hJo hJK hμ ϖ ν e hϖ hram hν _
    (fun g => Ψ (g * (Y0 k σ * (u * diagGL fun j => (c' j)⁻¹).val))) e ?_ ?_ ?_ _ ?_
  · intro g hg
    have h1 : g * (Y0 k σ * (u * diagGL fun j => (c' j)⁻¹).val) ∈ matLat (Fin n) (diagLat c) := by
      by_contra h; exact hg (hΨ.1 _ h)
    have h2 : ∀ i j, valuation k ((g * Y0 k σ * u.val) i j) ≤ valuation k ((ϖ ^ (-(e : ℤ)) : kˣ) : k) := fun i j => by
      have h3 : valuation k ((g * (Y0 k σ * (u * diagGL fun j => (c' j)⁻¹).val)) i j) ≤ valuation k (c j : k) := h1 i j
      rw [hent, map_mul, Units.val_inv_eq_inv_val, map_inv₀, mul_inv_le_iff₀ (hv0 _), ← map_mul, ← Units.val_mul, hcc] at h3
      rwa [_root_.zpow_neg, _root_.zpow_natCast]
    intro i j
    have h4 := val_mul_le h2 hu'.2 i (σ (.inr j))
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h4
    simpa [Matrix.mul_apply, Y0] using h4
  · intro X Z hZ
    simp only [Matrix.add_mul]
    refine hΨ.2 _ _ fun i => ?_
    rw [smul_diagLat]
    intro j
    have h1 : valuation k ((Z * Y0 k σ * u.val) i j) ≤ 1 :=
      val_mul_le (val_mul_le (r := 1) (fun i j => by simpa using hZ i j) hY0) hu'.1 i j
    show valuation k ((Z * (Y0 k σ * (u * diagGL fun j => (c' j)⁻¹).val)) i j) ≤ valuation k ((ϖ ^ e * c j : kˣ) : k)
    rw [hent, map_mul, show ϖ ^ e * c j = (c' j)⁻¹ by rw [eq_inv_iff_mul_eq_one, mul_assoc, hcc, mul_inv_cancel]]
    exact mul_le_of_le_one_left' h1
  · intro j hj g
    simp only [Matrix.mul_assoc]
    exact hinv j hj _
  · intro m hm g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_shellSet.1 hg
    rw [mul_assoc, ← chiZ_apply]
    refine Lo_mul (hΨa _) ?_
    rw [gdet_mul, gdet_mul, map_mul, map_mul]
    have h1 : chiZ ν ((Fintype.card D : ℂ) / 2) (gdet (diagGL fun i => ϖ ^ m i)) ∈ Lo q (n * (e * C)) := by
      rw [gdet, det_diagGL, map_prod]
      have := Lo_prod (q := q) (a := e * C) Finset.univ (fun i => chiZ ν ((Fintype.card D : ℂ) / 2) (ϖ ^ m i)) fun i _ => by
        obtain ⟨l, hl⟩ : ∃ l : ℕ, m i = -(l : ℤ) := ⟨(-m i).toNat, by have := hm i; omega⟩
        rw [hl, _root_.zpow_neg, _root_.zpow_natCast, ← inv_pow, map_pow]
        exact Lo_mono (Lo_pow hC l) (Nat.mul_le_mul_right _ (by have := hm i; omega))
      simpa using this
    simpa using Lo_mul (Lo_mul (chiZ_KO hϖ hν q _ hx) h1) (chiZ_KO hϖ hν q _ hy)
end UpperTheory.FlipInt
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
noncomputable section
open UpperTheory UpperTheory.FlipInt
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
theorem solution {A D : Type} [Fintype A] [DecidableEq A] {n : ℕ} [Fintype D] [DecidableEq D]
    (μ : Measure (GL (Fin n) k)) [μ.IsHaarMeasure] {J : Subgroup (GL (Fin n) k)} (hJo : IsOpen (J : Set (GL (Fin n) k)))
    (hJK : J ≤ KO k (Fin n)) (hμ : μ (J : Set (GL (Fin n) k)) = 1)
    (σ : A ⊕ Fin n ≃ D) {ν : kˣ →* ℂˣ} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hν : CondLE ϖ e ν) (hram : ¬ IsUnram ν)
    {q C a : ℕ} (hC : chiZ ν ((Fintype.card D : ℂ) / 2) ϖ⁻¹ ∈ Lo q C) (hC' : chiZ ν ((Fintype.card D : ℂ) / 2) ϖ ∈ Lo q C)
    (P : Finset D) {Ψ : Matrix (Fin n) D k → ℂ} (hΨ : HasDepth ϖ e (blockLat ϖ e P) Ψ) (hΨa : ∀ X, Ψ X ∈ Lo q a)
    (hinv : ∀ j ∈ J, ∀ Y, Ψ (j.val * Y) * (ν (gdet j) : ℂ) = Ψ Y) (X : Matrix A D k) :
    phiA μ σ ν ϖ e (blockLat ϖ e P) Ψ X ∈ Lo q (Fintype.card D * (e * C) + (a + n * (e * C))) := by
  classical
  unfold phiA
  split_ifs with hX
  swap
  · exact zero_mem _
  rw [latA_blockLat] at hX
  set g : GL D k := blockScale ϖ e Pᶜ with hg
  have h1 : ∀ x, x ᵥ* (g⁻¹).val ∈ stdLat k D ↔ x ∈ blockLat ϖ e Pᶜ := fun x => by
    rw [← vecMul_blockScale_mem ϖ e Pᶜ, vecMul_vecMul, Units.inv_mul, vecMul_one]
  obtain ⟨u, hu, hXu⟩ := UpperTheory.exists_mem_KO_eq_stdFrame_mul_of_isPrimFrame σ _ (GlobalTheory.SplitFlip.Model.isPrimFrame_mul hX g⁻¹ h1)
  have h2 : invT (diagGL fun j => (blockUnits ϖ e Pᶜ j)⁻¹) = g := by
    have : (diagGL fun j => (blockUnits ϖ e Pᶜ j)⁻¹) = g⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      refine Units.ext ?_
      rw [Units.val_mul, hg, blockScale, diagGL_val, diagGL_val, diagonal_mul_diagonal]
      simp
    refine Units.ext ?_
    rw [this, invT_val, inv_inv, hg, blockScale, diagGL_val, diagonal_transpose]
  have h3 : X = X0 k σ * (invT (u * diagGL fun j => (blockUnits ϖ e Pᶜ j)⁻¹)).val := by
    rw [map_mul, h2, Units.val_mul, ← Matrix.mul_assoc, ← hXu, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [h3, splitTheta_fFun_frameFirstBlock_mul, ← chiZ_apply]
  refine Lo_mul ?_ (smallF_mem μ hJo hJK hμ σ hϖ hν hram hC (blockUnits ϖ e P) (blockUnits ϖ e Pᶜ) (fun j => ?_) hΨ hΨa hinv hu)
  · rw [gdet_mul, map_mul, gdet, gdet, det_diagGL, map_prod]
    have := Lo_prod (q := q) (a := e * C) Finset.univ
      (fun j => chiZ ν ((Fintype.card D : ℂ) / 2) (blockUnits ϖ e Pᶜ j)⁻¹) fun j _ => by
        unfold blockUnits
        split_ifs
        · rw [inv_inv, map_pow]; exact Lo_pow hC' e
        · rw [inv_one, map_one]; exact Lo_mono (Lo_zero isIntegral_one) (Nat.zero_le _)
    simpa using Lo_mul (chiZ_KO hϖ hν q ((Fintype.card D : ℂ) / 2) hu) this
  · by_cases h : j ∈ P <;> simp [blockUnits, h]
