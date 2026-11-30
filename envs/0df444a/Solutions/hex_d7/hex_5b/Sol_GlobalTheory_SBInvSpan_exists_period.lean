-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.exists_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:35.438001+00:00
-- url     : https://prove2.me/submissions/ce2418d3-bbde-4f9b-a774-f37e3e7e24e6

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_7e.hex_63.Thm_GlobalTheory_SBInvSpan_int_neg
import Theorems.hex_82.hex_1e.Thm_GlobalTheory_SBInvSpan_exists_smul_int_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {m p : Type} [Fintype m] [Fintype p] (φ : Matrix m p k → ℂ)
    (hφ : φ ∈ SB (Matrix m p k)) :
    ∃ s : k, s ≠ 0 ∧ ∀ Y B : Matrix m p k, (∀ i j, B i j ∈ 𝒪[k]) → φ (Y + s • B) = φ Y := by
  obtain ⟨hl, hc⟩ : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ
  have hK : IsCompact (tsupport φ) := hc
  have hev : ∀ᶠ y in 𝓝 (0 : Matrix m p k), ∀ x ∈ tsupport φ, φ (x + y) = φ x := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have h1 : IsLocallyConstant fun z : Matrix m p k × Matrix m p k => φ (z.2 + z.1) :=
      hl.comp_continuous (by fun_prop)
    have h2 : IsLocallyConstant fun z : Matrix m p k × Matrix m p k => φ z.2 :=
      hl.comp_continuous (by fun_prop)
    filter_upwards [h1.eventually_eq (0, x), h2.eventually_eq (0, x)] with z e1 e2
    rw [e1, e2, add_zero]
  obtain ⟨s, hs, -, hM⟩ := exists_smul_int_subset hev
  refine ⟨s, hs, fun x B hB => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact hM B hB x hx
  by_cases hxy : x + s • B ∈ tsupport φ
  · have := hM (-B) (int_neg hB) _ hxy
    rw [smul_neg, add_neg_cancel_right] at this
    exact this.symm
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxy]
end GlobalTheory.SBInvSpan
