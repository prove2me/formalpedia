-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.sum_act_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:33:54.406234+00:00
-- url     : https://prove2.me/submissions/eeda79a9-5200-4c9a-81e3-ca24137d166b

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_KZ_StabHecke_act_act
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.StabHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.StabHecke
theorem _root_.solution (X : Tower Ω ε) (l N : ℕ) [Fact l.Prime] {ι : Type} [Fintype ι]
    (r : ι → Matrix (Fin 2) (Fin 2) ℤ) (hr : ∀ i, 0 < (r i).det) (γ : SL(2, ℤ))
    (hmap : ∀ i, ∃ i', ∃ g : SL(2, ℤ), g ∈ Gam N l ∧
      r i * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ) * r i')
    (hdis : ∀ i i' (h : SL(2, ℤ)), (h : Matrix (Fin 2) (Fin 2) ℤ) * r i = r i' → i = i')
    (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : Matrix (Fin 2) (Fin 2) ℤ) b = b) :
    X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) (∑ i, X.act l (r i) b) = ∑ i, X.act l (r i) b := by
  choose f g hg he using hmap
  have hdet1 : ∀ h : SL(2, ℤ), 0 < (h : Matrix (Fin 2) (Fin 2) ℤ).det := fun h => by
    rw [Matrix.SpecialLinearGroup.det_coe]; exact one_pos
  have hinj : Function.Injective f := by
    intro i1 i2 h12
    have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hg2 : (((g i2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (g i2 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    symm
    apply hdis i2 i1 (g i1 * (g i2)⁻¹)
    have e1 := he i1
    have e2 := he i2
    rw [h12] at e1
    calc ((g i1 * (g i2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * r i2
        = (g i1 : Matrix (Fin 2) (Fin 2) ℤ) * ((g i2)⁻¹ : SL(2, ℤ)) * (r i2 * γ * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) := by
          rw [Matrix.mul_assoc (r i2), hγ, Matrix.mul_one, Matrix.SpecialLinearGroup.coe_mul]
      _ = (g i1 : Matrix (Fin 2) (Fin 2) ℤ) * ((((g i2)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (g i2 : Matrix (Fin 2) (Fin 2) ℤ)) * r (f i2) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [e2]; simp only [Matrix.mul_assoc]
      _ = (g i1 : Matrix (Fin 2) (Fin 2) ℤ) * r (f i2) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [hg2, Matrix.mul_one]
      _ = r i1 * γ * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by rw [e1]
      _ = r i1 := by rw [Matrix.mul_assoc, hγ, Matrix.mul_one]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  rw [map_sum]
  have step : ∀ i, X.act l (γ : Matrix (Fin 2) (Fin 2) ℤ) (X.act l (r i) b) = X.act l (r (f i)) b := by
    intro i
    rw [act_act X l _ _ (hdet1 γ) (hr i), he i, ← act_act X l _ _ (hr (f i)) (hdet1 (g i)), hb _ (hg i)]
  simp only [step]
  exact Equiv.sum_comp (Equiv.ofBijective f hbij) (fun i => X.act l (r i) b)
end GlobalTheory.KZ.StabHecke
