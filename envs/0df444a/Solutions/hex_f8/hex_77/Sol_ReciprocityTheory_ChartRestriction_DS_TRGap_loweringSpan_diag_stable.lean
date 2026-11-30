-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.loweringSpan_diag_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:21.906076+00:00
-- url     : https://prove2.me/submissions/0c02afc7-603a-4552-95b1-92d80354d5a6

import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
import Theorems.hex_88.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_loweringWord_weight
import Theorems.hex_a7.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_lowWord_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {ε : Fin n → Bool} {A : Fin n → Fin n → Module.End ℂ X}
variable (hK : ∀ a b c d, ε a = ε b → ε c = ε d →
  A a b * A c d - A c d * A a b = (if b = c then A a d else 0) - (if d = a then A c b else 0))
include hK
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {μ : Fin n → ℝ} {y : X} (hy : ∀ a, A a a y = (μ a : ℂ) • y)
    (a : Fin n) : ∀ x ∈ kLowSpan ε A y, A a a x ∈ kLowSpan ε A y := by
  have : kLowSpan ε A y ≤ (kLowSpan ε A y).comap (A a a) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨l, hl, rfl⟩
    show A a a (lowWord A y l) ∈ kLowSpan ε A y
    rw [loweringWord_weight hK hy l hl a]
    exact Submodule.smul_mem _ _ (lowWord_mem hl)
  exact fun x hx => this hx
end ReciprocityTheory.ChartRestriction.DS.TRGap
