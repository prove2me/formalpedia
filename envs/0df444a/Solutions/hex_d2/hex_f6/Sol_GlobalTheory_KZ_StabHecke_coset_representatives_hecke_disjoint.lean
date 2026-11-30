-- Prove2me | solution 1 for GlobalTheory.KZ.StabHecke.coset_representatives_hecke_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:05.911892+00:00
-- url     : https://prove2.me/submissions/93918cc1-c011-4f95-9b5b-a053d0d131bc

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegralityStatement
import Definitions.hex_76.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctionsStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixPrimeDetCosetRepresentativesStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Theorems.hex_47.hex_41.Thm_GlobalTheory_KZ_StabHecke_dis_A
import Theorems.hex_2f.hex_95.Thm_GlobalTheory_KZ_StabHecke_not_dvd_one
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
theorem _root_.solution {q : ℕ} (hq : q.Prime) (σ : SL(2, ℤ)) (o o' : Option (Fin q)) (h : SL(2, ℤ))
    (H : (h : Matrix (Fin 2) (Fin 2) ℤ) * repT q σ o = repT q σ o') : o = o' := by
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.2; rw [Matrix.det_fin_two] at this; exact this
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some k =>
      exfalso
      have e00 := congrFun (congrFun H 0) 0
      simp [repT, Matrix.mul_apply, Fin.sum_univ_two] at e00
      exact not_dvd_one hq ⟨h 0 0 * σ 0 0 + h 0 1 * σ 1 0, by linear_combination -e00⟩
  | some j =>
    cases o' with
    | none =>
      exfalso
      have e00 := congrFun (congrFun H 0) 0
      have e10 := congrFun (congrFun H 1) 0
      simp [repT, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
      exact not_dvd_one hq ⟨σ 0 0 * h 1 1 - h 0 1 * σ 1 0, by rw [e00, e10] at hdet; linear_combination -hdet⟩
    | some k =>
      congr 1
      exact Fin.ext (dis_A j k j.2 k.2 _ H)
end GlobalTheory.KZ.StabHecke
