-- Prove2me | solution 1 for UpperTheory.FlipInt.flips_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:09:00.560573+00:00
-- url     : https://prove2.me/submissions/4a700b5b-609c-404f-a7c1-5261b0d764a1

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
import Theorems.hex_d3.hex_eb.Thm_GlobalTheory_FunObj_isNatDatum_sliceB
import Theorems.hex_f5.hex_27.Thm_GlobalTheory_SplitFlip_FourierDepth_fourier_exchange
import Theorems.hex_48.hex_d9.Thm_GlobalTheory_SplitFlip_Model_isPrimFrame_mul
import Theorems.hex_c2.hex_30.Thm_GlobalTheory_SplitFlip_det_diagGL
import Theorems.hex_54.hex_cc.Thm_GlobalTheory_SplitFlip_gdet_mul
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SplitFlip_invT_val
import Theorems.hex_59.hex_b8.Thm_GlobalTheory_SplitFlip_isOpen_map_invT
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_SplitFlip_latA_blockLat
import Theorems.hex_94.hex_5e.Thm_GlobalTheory_SplitFlip_splitTheta_fFun_frameFirstBlock_mul
import Theorems.hex_a7.hex_e2.Thm_GlobalTheory_SplitFlip_vecMul_blockScale_mem
import Theorems.hex_9b.hex_13.Thm_GlobalTheory_SplitWeil_Model_isCompact_int
import Theorems.hex_88.hex_5c.Thm_GlobalTheory_SplitWeil_Model_isOpen_int
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
import Theorems.hex_5f.hex_8a.Thm_GlobalTheory_T_splitThetaGrid_isAdmissible_flipTensor
import Theorems.hex_78.hex_d4.Thm_UpperTheory_FlipInt_Lo_mono
import Theorems.hex_f5.hex_fe.Thm_UpperTheory_FlipInt_Lo_mul
import Theorems.hex_ab.hex_e0.Thm_UpperTheory_FlipInt_Lo_pow
import Theorems.hex_3d.hex_02.Thm_UpperTheory_FlipInt_Lo_prod
import Theorems.hex_29.hex_c5.Thm_UpperTheory_FlipInt_Lo_zero
import Theorems.hex_c9.hex_5b.Thm_UpperTheory_FlipInt_chiZ_KO
import Theorems.hex_ab.hex_c6.Thm_UpperTheory_FlipInt_chiZ_apply
import Theorems.hex_f6.hex_44.Thm_UpperTheory_FlipInt_chiZ_unif
import Theorems.hex_be.hex_34.Thm_UpperTheory_FlipInt_fourierSum_mem
import Theorems.hex_ee.hex_e8.Thm_UpperTheory_FlipInt_invFourierSum_inv_mem
import Theorems.hex_2d.hex_96.Thm_UpperTheory_FlipInt_smallF_mem
import Theorems.hex_12.hex_a1.Thm_UpperTheory_exists_mem_KO_eq_stdFrame_mul_of_isPrimFrame
import Theorems.hex_e9.hex_9c.Thm_UpperTheory_fourierSum_block_transpose_inv_eq
import Theorems.hex_36.hex_bb.Thm_UpperTheory_haarVol_self_eq_one_of_openSubgroup_le_KO
import Theorems.hex_85.hex_8b.Thm_UpperTheory_nu_det_mul_sliceB_block_action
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
omit [DecidableEq n]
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
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n] [Fintype n]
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
open MeasureTheory ValuativeRel Matrix Topology
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil GlobalTheory.SplitWeil.Model
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [MeasurableSpace k] [BorelSpace k]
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
variable [MeasurableSpace k] [BorelSpace k]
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
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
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
theorem phiA_mem {A D : Type} [Fintype A] [DecidableEq A] {n : ℕ} [Fintype D] [DecidableEq D]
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
end UpperTheory.FlipInt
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
theorem flip_mem {G : Grid k} {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hψc : HasConductor ψ 1)
    (hq : resCard k ≠ 0) (hψ : ∀ x : k, valuation k (((ϖ ^ e : kˣ) : k) * x) ≤ 1 → IsIntegral ℤ (ψ x : ℂ)) {i j B N a : ℕ}
    (hν : CondLE ϖ e (G.nu i j)) (hram : ¬ IsUnram (G.nu i j)) (h1 : (G.nu i j ϖ : ℂ) ∈ Lo (resCard k) B)
    (h2 : (G.nu i j ϖ⁻¹ : ℂ) ∈ Lo (resCard k) B) (hr : G.rank (i + 1, j + 1) ≤ N) (St : G.PiLocalization₂)
    (hp : PassesThrough i j St.path) (hJ : IsOpen (St.level (i, j) : Set (GL (Fin (G.rank (i, j))) k)))
    (hK : St.level (i, j) ≤ KO k _) (hT : St.IsAdmissible .one ϖ e) (hTa : ∀ x, St.tensor x ∈ Lo (resCard k) a)
    (x : G.Args) : G.flipTensor .one ψ ϖ e i j St.level St.tensor x ∈ Lo (resCard k) (a + e * N * (3 * B + 8 * N)) := by
  have hJ' := isOpen_map_invT hJ hK
  haveI := isHaarMeasure_haarVol hJ'.1 hJ'.2
  have hsub := hp.subset
  have hN := GlobalTheory.FunObj.isNatDatum_sliceB hT.tensor (hsub (by simp)) (hsub (by simp)) x (i := i) (j := j)
  obtain ⟨c1, c2⟩ := chiZ_unif hϖ hq (Fintype.card (G.Cols i j)) h1 h2
  unfold Grid.flipTensor squareFlip
  refine invFourierSum_inv_mem ψ ϖ e _ hψ (fun X => Lo_mono (phiA_mem _ hJ hK (UpperTheory.haarVol_self_eq_one_of_openSubgroup_le_KO _ hJ hK) _ hϖ hν hram c1 c2 _
    ((GlobalTheory.SplitFlip.FourierDepth.fourier_exchange k _ _ ψ ϖ e _ hϖ hψc).1 _ hN)
    (fun Y => fourierSum_mem ψ ϖ e _ hψ hq (fun Z => hTa _) Y) (fun u hu Y => ?_) X) ?_) _
  · have h3 := UpperTheory.fourierSum_block_transpose_inv_eq ψ ϖ e hϖ hψc _ hN u⁻¹ (inv_mem (hK hu)) Y
    rw [inv_inv] at h3
    have h4 : G.sliceB i j St.tensor x = (G.nu i j (gdet u) : ℂ) • fun Z => G.sliceB i j St.tensor x
        (fromCols ((u⁻¹).valᵀ * Z.toCols₁) (u.val * Z.toCols₂)) := by
      funext Z
      have := UpperTheory.nu_det_mul_sliceB_block_action ϖ e St i j hp hT u⁻¹ (inv_mem hu) x Z
      rw [inv_inv] at this
      exact this.symm
    rw [← h3]
    conv_rhs => rw [h4, map_smul]
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  · have r1 : G.rank (i, j) ≤ N := le_trans (by simp only [Grid.rank]; gcongr <;> omega) hr
    have r2 : G.rank (i, j + 1) ≤ N := le_trans (by simp only [Grid.rank]; gcongr; omega) hr
    have r3 : G.rank (i + 1, j) ≤ N := le_trans (by simp only [Grid.rank]; gcongr; omega) hr
    have r4 : Fintype.card (G.Cols i j) ≤ 2 * N := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have r5 : (Assignment.one.block (Fin (G.rank (i, j + 1))) (Fin (G.rank (i + 1, j)))).card ≤ 2 * N :=
      (Finset.card_le_univ _).trans r4
    rw [Fintype.card_fin]
    calc _ ≤ 2 * N * (e * (B + 2 * N)) + (e * N * (2 * N) + a + N * (e * (B + 2 * N))) := by gcongr
      _ = _ := by ring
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
theorem solution {G : Grid k} {ψ : AddChar k Circle} {ϖ : kˣ} {e : ℕ} (hϖ : IsUnif ϖ) (hψc : HasConductor ψ 1) (he : 1 ≤ e)
    (hq : resCard k ≠ 0) (hψ : ∀ x : k, valuation k (((ϖ ^ e : kˣ) : k) * x) ≤ 1 → IsIntegral ℤ (ψ x : ℂ)) {B N : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (S : G.PiLocalization₂) (a : ℕ),
      (∀ x ∈ l, CondLE ϖ e (G.nu x.1 x.2) ∧ ¬ IsUnram (G.nu x.1 x.2) ∧ (G.nu x.1 x.2 ϖ : ℂ) ∈ Lo (resCard k) B ∧
        (G.nu x.1 x.2 ϖ⁻¹ : ℂ) ∈ Lo (resCard k) B ∧ G.rank (x.1 + 1, x.2 + 1) ≤ N) →
      CanFlip S.path l → (∀ X, IsOpen (S.level X : Set (GL (Fin (G.rank X)) k)) ∧ S.level X ≤ KO k _) →
      S.IsAdmissible .one ϖ e → (∀ z, S.tensor z ∈ Lo (resCard k) a) →
      ∀ z, (S.flips .one ψ ϖ e l).tensor z ∈ Lo (resCard k) (a + l.length * (e * N * (3 * B + 8 * N))) := by
  intro l
  induction l with
  | nil => intro S a _ _ _ _ hF; simpa [Grid.PiLocalization₂.flips] using hF
  | cons x l ih =>
    intro S a hν hc hJ hT hF z
    obtain _ | ⟨hp, hc'⟩ := hc
    obtain ⟨x1, x2, x3, x4, x5⟩ := hν x List.mem_cons_self
    have := ih (S.flip .one ψ ϖ e x) _ (fun y hy => hν y (List.mem_cons_of_mem _ hy)) hc' (fun X => ?_)
      (GlobalTheory.T.splitThetaGrid_isAdmissible_flipTensor ψ ϖ e hϖ hψc he S x x1 hp hJ hT)
      (flip_mem hϖ hψc hq hψ x1 x2 x3 x4 x5 S hp (hJ _).1 (hJ _).2 hT hF) z
    · rw [List.length_cons, Nat.succ_mul, add_comm (l.length * _), ← add_assoc]
      exact this
    change IsOpen (G.flipLevel x.1 x.2 S.level X : Set (GL (Fin (G.rank X)) k)) ∧ G.flipLevel x.1 x.2 S.level X ≤ _
    by_cases hX : X = (x.1 + 1, x.2 + 1)
    · subst hX; simp only [Grid.flipLevel, Function.update_self]; exact ⟨isOpen_KO, le_rfl⟩
    · simp only [Grid.flipLevel, Function.update_of_ne hX]; exact hJ X
