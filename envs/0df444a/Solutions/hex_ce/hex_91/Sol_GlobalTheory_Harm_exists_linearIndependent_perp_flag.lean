-- Prove2me | solution 1 for GlobalTheory.Harm.exists_linearIndependent_perp_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:52:15.226904+00:00
-- url     : https://prove2.me/submissions/fdb8e2bd-8731-4fa9-a2dc-e13d7557e3fb

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_15.hex_b7.Thm_GlobalTheory_Harm_exists_linearIndependent_flag_mem
import Theorems.hex_3b.hex_f7.Thm_GlobalTheory_Harm_card_le_card_add_finrank_ker
import Theorems.hex_b5.hex_a6.Thm_GlobalTheory_Harm_mem_ker_mulVecLin_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
variable [DecidableEq κ]
omit [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution {p q : ℕ} (hpq : p + q ≤ Fintype.card κ)
    (ε : Fin p → κ → K) (φ : Fin q → κ → K) (h : ∀ a b, ε a ⬝ᵥ φ b = 0) :
    ∃ (ε' : Fin p → κ → K) (φ' : Fin q → κ → K), LinearIndependent K ε' ∧
      LinearIndependent K φ' ∧ (∀ a b, ε' a ⬝ᵥ φ' b = 0) ∧
      (∀ a, ε a ∈ Submodule.span K (ε' '' Set.Iic a)) ∧
      ∀ b, φ b ∈ Submodule.span K (φ' '' Set.Iic b) := by
  have h1 := card_le_card_add_finrank_ker φ
  rw [Fintype.card_fin] at h1
  obtain ⟨ε', hε', hm, hf⟩ := exists_linearIndependent_flag_mem
    (LinearMap.ker (Matrix.of φ).mulVecLin) (by omega) ε
    fun a => (mem_ker_mulVecLin_of _ _).mpr fun b => by rw [dotProduct_comm, h]
  have h2 := card_le_card_add_finrank_ker ε'
  rw [Fintype.card_fin] at h2
  obtain ⟨φ', hφ', hm', hf'⟩ := exists_linearIndependent_flag_mem
    (LinearMap.ker (Matrix.of ε').mulVecLin) (by omega) φ
    fun b => (mem_ker_mulVecLin_of _ _).mpr fun a => by
      rw [dotProduct_comm]; exact (mem_ker_mulVecLin_of _ _).mp (hm a) b
  exact ⟨ε', φ', hε', hφ', fun a b => (mem_ker_mulVecLin_of _ _).mp (hm' b) a, hf, hf'⟩
end GlobalTheory.Harm
