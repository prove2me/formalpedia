-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.congruenceCondition_heckeRepresentative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:20:35.949276+00:00
-- url     : https://prove2.me/submissions/42aaf625-8d29-4848-b831-207d162c0645

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_83.hex_67.Thm_GlobalTheory_KZ_StabHecke_isCoprime_of_det
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_KZ_StabHecke_diam_facts
import Theorems.hex_9c.hex_f6.Thm_GlobalTheory_KZ_StabHecke_PP_A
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
theorem _root_.solution {N l q : ℕ} {σ : SL(2, ℤ)} (hσ : IsDiam N l q σ) (hql : IsCoprime (q : ℤ) (l : ℤ))
    (o : Option (Fin q)) : PP N l (repT q σ o) := by
  cases o with
  | some j => exact PP_A N l q j
  | none =>
    obtain ⟨h1, h2, h3, h4⟩ := diam_facts hσ
    have e00 : repT q σ none 0 0 = σ 0 0 * q := by simp [repT, Matrix.mul_apply, Fin.sum_univ_two]
    have e10 : repT q σ none 1 0 = σ 1 0 * q := by simp [repT, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e00]
      have e : σ 0 0 * (q : ℤ) - 1 = -(σ 0 0) * (σ 1 1 - q) + σ 0 1 * σ 1 0 := by linear_combination h4
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right h1 _)
    · rw [e10]; exact dvd_mul_of_dvd_left h1 _
    · rw [e10]; exact dvd_mul_of_dvd_left h2 _
    · rw [e00]; exact (isCoprime_of_det h4 h2).mul_left hql
end GlobalTheory.KZ.StabHecke
