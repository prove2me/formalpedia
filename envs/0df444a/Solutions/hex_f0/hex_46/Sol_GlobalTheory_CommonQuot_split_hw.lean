-- Prove2me | solution 1 for GlobalTheory.CommonQuot.split_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:22:56.263653+00:00
-- url     : https://prove2.me/submissions/2bbcea86-6b6d-499e-94f0-85f6457ac9be

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_e8.hex_53.Thm_P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
import Theorems.hex_f7.hex_79.Thm_P2M_GlobalTheory_CommonQuot_isKC_diag__596fc52e3206
import Theorems.hex_4d.hex_72.Thm_P2M_GlobalTheory_CommonQuot_isKC_pos__16ffb3a07d0e
import Theorems.hex_54.hex_3a.Thm_GlobalTheory_CommonQuot_eq_zero_of_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CommonQuot
theorem _root_.solution {a : Mat p q →ₗ[ℂ] Module.End ℂ V} {A B : Submodule ℂ V}
    (hA : KStable a A) (hB : KStable a B) (hAB : A ⊓ B = ⊥) {μ : Ix p q → ℚ} {y z : V}
    (hy : y ∈ A) (hz : z ∈ B) (h : y + z ∈ hwSub a μ) : y ∈ hwSub a μ ∧ z ∈ hwSub a μ := by
  rw [mem_hwSub'] at h
  rw [mem_hwSub', mem_hwSub']
  obtain ⟨h1, h2⟩ := h
  have e1 : ∀ c, (a (Eab c c) y - ((μ c : ℚ) : ℂ) • y) = 0 ∧
      (a (Eab c c) z - ((μ c : ℚ) : ℂ) • z) = 0 := by
    intro c
    refine eq_zero_of_add hAB (A.sub_mem (hA _ (isKC_diag' c) y hy) (A.smul_mem _ hy))
      (B.sub_mem (hB _ (isKC_diag' c) z hz) (B.smul_mem _ hz)) ?_
    have := h1 c
    rw [map_add, smul_add] at this
    rw [← this]; abel
  have e2 : ∀ c d, posC c d → a (Eab c d) y = 0 ∧ a (Eab c d) z = 0 := by
    intro c d hcd
    refine eq_zero_of_add hAB (hA _ (isKC_pos' hcd) y hy) (hB _ (isKC_pos' hcd) z hz) ?_
    rw [← map_add]; exact h2 c d hcd
  exact ⟨⟨fun c => (e1 c).1, fun c d hcd => (e2 c d hcd).1⟩,
    ⟨fun c => (e1 c).2, fun c d hcd => (e2 c d hcd).2⟩⟩
end GlobalTheory.CommonQuot
