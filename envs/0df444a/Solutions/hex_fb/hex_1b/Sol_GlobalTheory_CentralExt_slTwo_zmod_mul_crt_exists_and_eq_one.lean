-- Prove2me | solution 1 for GlobalTheory.CentralExt.slTwo_zmod_mul_crt_exists_and_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:08.86721+00:00
-- url     : https://prove2.me/submissions/4e78bcd7-7368-409e-bd82-79dd62333518

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CentralExtensionCommutatorSqStatement
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZMod
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open scoped MatrixGroups TensorProduct commutatorElement
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.CentralExt
namespace GlobalTheory.CentralExt
theorem _root_.solution : ∀ a b : ℕ, Nat.Coprime a b → (∀ (g₁ : Matrix.SpecialLinearGroup (Fin 2) (ZMod a)) (g₂ : Matrix.SpecialLinearGroup (Fin 2) (ZMod b)), ∃ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (a * b)), Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right a b) (ZMod a)) g = g₁ ∧ Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_left b a) (ZMod b)) g = g₂) ∧ (∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod (a * b)), Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_right a b) (ZMod a)) g = 1 → Matrix.SpecialLinearGroup.map (ZMod.castHom (dvd_mul_left b a) (ZMod b)) g = 1 → g = 1) := by
  intro a b h
  have h1 : ∀ x, ((ZMod.chineseRemainder h) x).1 = ZMod.castHom (dvd_mul_right a b) (ZMod a) x := by
    intro x
    exact RingHom.congr_fun (Subsingleton.elim ((RingHom.fst _ _).comp (ZMod.chineseRemainder h).toRingHom) (ZMod.castHom (dvd_mul_right a b) (ZMod a))) x
  have h2 : ∀ x, ((ZMod.chineseRemainder h) x).2 = ZMod.castHom (dvd_mul_left b a) (ZMod b) x := by
    intro x
    exact RingHom.congr_fun (Subsingleton.elim ((RingHom.snd _ _).comp (ZMod.chineseRemainder h).toRingHom) (ZMod.castHom (dvd_mul_left b a) (ZMod b))) x
  constructor
  · intro g₁ g₂
    let M : Matrix.SpecialLinearGroup (Fin 2) (ZMod a × ZMod b) :=
      ⟨Matrix.of fun i j => (g₁ i j, g₂ i j), by
        have e1 := g₁.det_coe
        have e2 := g₂.det_coe
        rw [Matrix.det_fin_two] at e1 e2 ⊢
        exact Prod.ext e1 e2⟩
    refine ⟨Matrix.SpecialLinearGroup.map (ZMod.chineseRemainder h).symm.toRingHom M, ?_, ?_⟩
    · ext i j
      change ZMod.castHom (dvd_mul_right a b) (ZMod a) ((ZMod.chineseRemainder h).symm (g₁ i j, g₂ i j)) = _
      rw [← h1, RingEquiv.apply_symm_apply]
    · ext i j
      change ZMod.castHom (dvd_mul_left b a) (ZMod b) ((ZMod.chineseRemainder h).symm (g₁ i j, g₂ i j)) = _
      rw [← h2, RingEquiv.apply_symm_apply]
  · intro g e1 e2
    ext i j
    apply (ZMod.chineseRemainder h).injective
    have f1 : ZMod.castHom (dvd_mul_right a b) (ZMod a) (g i j) = (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod a)) i j := by
      rw [← e1]; rfl
    have f2 : ZMod.castHom (dvd_mul_left b a) (ZMod b) (g i j) = (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod b)) i j := by
      rw [← e2]; rfl
    refine Prod.ext ?_ ?_
    · rw [h1, h1, f1]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [h2, h2, f2]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
end GlobalTheory.CentralExt
