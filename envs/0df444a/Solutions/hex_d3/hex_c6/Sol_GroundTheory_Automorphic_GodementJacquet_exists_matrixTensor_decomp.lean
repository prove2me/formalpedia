-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_matrixTensor_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:54:34.661621+00:00
-- url     : https://prove2.me/submissions/36a77b95-57e3-4aeb-a76d-5e28d87b27a4

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Theorems.hex_72.hex_aa.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_sum
import Theorems.hex_b5.hex_75.Thm_GroundTheory_Automorphic_GodementJacquet_mem_span_matrixTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [MeasurableSpace F] [BorelSpace F]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) F → ℂ} (hΦ : IsSchwartzBruhat Φ) :
    ∃ (S : Finset (ℤ × (Fin n × Fin n → F))) (c : ℤ × (Fin n × Fin n → F) → ℂ),
      ∀ X, Φ X = ∑ p ∈ S, c p * matrixTensor (cosetFamily p) X := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (mem_span_matrixTensor hΦ)
  refine ⟨c.support, c, fun X => ?_⟩
  rw [← hc, Finsupp.sum, Finset.sum_apply]
  rfl
end GroundTheory.Automorphic.GodementJacquet
