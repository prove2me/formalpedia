-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.GDatum.isSemisimpleRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:03.927919+00:00
-- url     : https://prove2.me/submissions/a60dd27f-6556-471f-88db-0885837956bf

import Mathlib
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGDatumOneOneOne
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedTensorIntNumberField
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfCentralIdem
import Theorems.hex_03.hex_17.Thm_GlobalTheory_UPel_HT_Gen_GDatum_tmul_one_injective
import Theorems.hex_0d.hex_b6.Thm_GlobalTheory_UPel_HT_Gen_GDatum_exists_smul_eq_tmul
import Theorems.hex_6a.hex_75.Thm_GlobalTheory_UPel_HT_Gen_GDatum_smul_eq_zero_int
import Theorems.hex_6a.hex_6b.Thm_GlobalTheory_Nrd_reducedNormHom_apply
import Theorems.hex_4c.hex_80.Thm_GlobalTheory_isReduced_tensor_int_numberField
import Theorems.hex_99.hex_70.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_mk
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_da.hex_84.Thm_GroundTheory_Brauer_baseChangeTensor_tmul
import Theorems.hex_80.hex_f2.Thm_GroundTheory_Brauer_degree_baseChangeCSA
import Theorems.hex_4f.hex_ed.Thm_GroundTheory_Brauer_degree_matrixCSA
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Brauer_degree_tensorCSA
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Nrd.reducedNormHom_apply
attribute [local simp] GroundTheory.Brauer.BrauerGroup.baseChange_mk
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.baseChangeTensor_tmul
attribute [local simp] GroundTheory.Brauer.degree_baseChangeCSA
attribute [local simp] GroundTheory.Brauer.degree_matrixCSA
attribute [local simp] GroundTheory.Brauer.degree_tensorCSA
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open NumberField
open scoped TensorProduct
namespace GlobalTheory.UPel.HT.Gen
namespace GDatum
theorem _root_.solution (G : GDatum) : IsSemisimpleRing (ℚ ⊗[ℤ] G.O) := by
  haveI := G.finO
  haveI := G.freeO
  haveI : IsArtinianRing (ℚ ⊗[ℤ] G.O) := IsArtinianRing.of_finite ℚ _
  obtain ⟨q, hq, ⟨Φ⟩⟩ := G.splitSome
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := ℚ ⊗[ℤ] G.O)
  have hnil : ∀ z ∈ Ring.jacobson (ℚ ⊗[ℤ] G.O), z ^ k = 0 := fun z hz => by
    have := Ideal.pow_mem_pow hz k
    rw [hk, Submodule.zero_eq_bot, Submodule.mem_bot] at this
    exact this
  intro z hz
  rw [Submodule.mem_bot]
  obtain ⟨N, hN, x, hx⟩ := GDatum.exists_smul_eq_tmul G z
  have hxJ : (1:ℚ) ⊗ₜ[ℤ] x ∈ Ring.jacobson (ℚ ⊗[ℤ] G.O) := hx ▸ zsmul_mem hz N
  have hox : ∀ o : G.O, (o * x) ^ k = 0 := fun o => by
    apply GDatum.tmul_one_injective G
    have hm : ((1:ℚ) ⊗ₜ[ℤ] o) * ((1:ℚ) ⊗ₜ[ℤ] x) ∈ Ring.jacobson (ℚ ⊗[ℤ] G.O) :=
      Ideal.mul_mem_left _ _ hxJ
    have := hnil _ hm
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.tmul_pow, one_pow] at this
    show (1:ℚ) ⊗ₜ[ℤ] ((o * x) ^ k) = (1:ℚ) ⊗ₜ[ℤ] 0
    rw [this, TensorProduct.tmul_zero]
  haveI : IsReduced (𝓞 G.F ⊗[ℤ] ℤ_[q]) := by
    have h1 : Function.Injective
        ((algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom.toLinearMap.lTensor (𝓞 G.F)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (IsFractionRing.injective ℤ_[q] ℚ_[q])
    have h2 : Function.Injective
        ((algebraMap (𝓞 G.F) G.F).toIntAlgHom.toLinearMap.rTensor ℚ_[q]) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (IsFractionRing.injective (𝓞 G.F) G.F)
    let f : 𝓞 G.F ⊗[ℤ] ℤ_[q] →ₐ[ℤ] ℚ_[q] ⊗[ℤ] G.F :=
      (Algebra.TensorProduct.comm ℤ G.F ℚ_[q]).toAlgHom.comp
        (Algebra.TensorProduct.map (algebraMap (𝓞 G.F) G.F).toIntAlgHom (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom)
    have hmap : Function.Injective (Algebra.TensorProduct.map (algebraMap (𝓞 G.F) G.F).toIntAlgHom
        (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom) := by
      have : ⇑(Algebra.TensorProduct.map (algebraMap (𝓞 G.F) G.F).toIntAlgHom
          (algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom) =
          ((algebraMap (𝓞 G.F) G.F).toIntAlgHom.toLinearMap.rTensor ℚ_[q]) ∘
          ((algebraMap ℤ_[q] ℚ_[q]).toIntAlgHom.toLinearMap.lTensor (𝓞 G.F)) := by
        funext w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => rfl
        | add a b ha hb => simp only [map_add, Function.comp_apply] at ha hb ⊢; rw [ha, hb]
      rw [this]; exact h2.comp h1
    have hf : Function.Injective f := fun a b hab => hmap ((Algebra.TensorProduct.comm ℤ G.F ℚ_[q]).injective hab)
    haveI := GlobalTheory.isReduced_tensor_int_numberField G.F ℚ_[q]
    exact isReduced_of_injective f.toRingHom hf
  set y := Φ (x ⊗ₜ[ℤ] (1 : ℤ_[q])) with hy
  have htr : ∀ w : G.O ⊗[ℤ] ℤ_[q], (Φ w * y).trace = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul o c =>
      apply IsReduced.eq_zero
      apply Matrix.isNilpotent_trace_of_isNilpotent
      refine ⟨k, ?_⟩
      rw [hy, ← map_mul, ← map_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        Algebra.TensorProduct.tmul_pow, hox, TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => rw [map_add, add_mul, Matrix.trace_add, ha, hb, add_zero]
  have hy0 : y = 0 := by
    ext i j
    have := htr (Φ.symm (Matrix.single j i 1))
    rw [AlgEquiv.apply_symm_apply, Matrix.trace_single_mul, one_smul] at this
    exact this
  have hx0 : x = 0 := by
    have h0 : x ⊗ₜ[ℤ] (1 : ℤ_[q]) = 0 := Φ.injective (hy0.trans (map_zero Φ).symm)
    have hinj := Algebra.TensorProduct.includeLeft_injective (R := ℤ) (S := ℤ) (A := G.O) (B := ℤ_[q])
      (algebraMap ℤ ℤ_[q]).injective_int
    exact hinj (h0.trans (TensorProduct.zero_tmul _ _).symm)
  apply GDatum.smul_eq_zero_int G hN
  rw [hx, hx0, TensorProduct.tmul_zero]
end GDatum
end GlobalTheory.UPel.HT.Gen
