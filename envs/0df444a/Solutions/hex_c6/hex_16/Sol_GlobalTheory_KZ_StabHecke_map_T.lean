-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.map_T
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:38:39.653557+00:00
-- url     : https://prove2.me/submissions/b8954ed2-5bda-4c09-9e0f-14e43f5b75c9

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_89.hex_15.Thm_GlobalTheory_KZ_StabHecke_coset
import Theorems.hex_3f.hex_17.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_mul
import Theorems.hex_d8.hex_08.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_of_mem
import Theorems.hex_a2.hex_ff.Thm_GlobalTheory_KZ_StabHecke_mem_Gam_of_PP
import Theorems.hex_41.hex_80.Thm_GlobalTheory_KZ_StabHecke_det_eq_one_of_mul
import Theorems.hex_6c.hex_95.Thm_GlobalTheory_KZ_StabHecke_det_repT
import Theorems.hex_f6.hex_c2.Thm_GlobalTheory_KZ_StabHecke_congruenceCondition_heckeRepresentative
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
theorem _root_.solution {N l q : ℕ} (hq : q.Prime) {σ : SL(2, ℤ)} (hσ : IsDiam N l q σ) (hql : IsCoprime (q : ℤ) (l : ℤ))
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gam N l) (o : Option (Fin q)) :
    ∃ o', ∃ g : SL(2, ℤ), g ∈ Gam N l ∧
      repT q σ o * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ) * repT q σ o' := by
  have hm : (repT q σ o * (γ : Matrix (Fin 2) (Fin 2) ℤ)).det = q := by
    rw [Matrix.det_mul, det_repT, Matrix.SpecialLinearGroup.det_coe, mul_one]
  have hPm : PP N l (repT q σ o * (γ : Matrix (Fin 2) (Fin 2) ℤ)) := congruenceCondition_mul (congruenceCondition_heckeRepresentative hσ hql o) (congruenceCondition_of_mem hγ)
  rcases coset q hq _ hm with ⟨g, hg⟩ | ⟨k, hk, g, hg⟩
  · set g' := g * ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) with hg'
    have hs : ((σ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (σ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have he : g' * repT q σ none = repT q σ o * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [hg', ← hg]
      show g * _ * ((σ : Matrix (Fin 2) (Fin 2) ℤ) * !![(q : ℤ), 0; 0, 1]) = _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (σ : Matrix (Fin 2) (Fin 2) ℤ), hs, Matrix.one_mul]
    have hd : g'.det = 1 := det_eq_one_of_mul hq.pos g' _ _ he (det_repT q σ none) hm
    refine ⟨none, ⟨g', hd⟩, ?_, he.symm⟩
    exact mem_Gam_of_PP N l ⟨g', hd⟩ _ _ he (congruenceCondition_heckeRepresentative hσ hql none) hPm
  · have he : g * repT q σ (some ⟨k, hk⟩) = repT q σ o * (γ : Matrix (Fin 2) (Fin 2) ℤ) := by
      simpa [repT] using hg
    have hd : g.det = 1 := det_eq_one_of_mul hq.pos g _ _ he (det_repT q σ _) hm
    refine ⟨some ⟨k, hk⟩, ⟨g, hd⟩, ?_, he.symm⟩
    exact mem_Gam_of_PP N l ⟨g, hd⟩ _ _ he (congruenceCondition_heckeRepresentative hσ hql _) hPm
end GlobalTheory.KZ.StabHecke
