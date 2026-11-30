-- Prove2me | Theorems.hex_3e.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_highestWeight_extraction
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.highestWeight_extraction
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:23:38.958431+00:00
-- url     : https://prove2.me/theorems/3ee38afe-baee-5041-a0b7-608df0975525
-- title:
--   TRGap: highest Weight extraction
-- statement:
--   The TRGap construction uses the highest Weight extraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LoweringSpanDiagStable.lean#L144-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LoweringSpanDiagStable.lean#L144-L218

import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.highestWeight_extraction {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam)
    {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) {V : Submodule ℂ M}
    (hcone : ∀ (μ : Fin n → ℝ) (w : M), w ∈ genSub E V → w ≠ 0 → IsKHWVec ε E μ w →
      Lap.LemK.InRootCone (μ - lowK ε lam))
    (hcas : ∀ v ∈ genSub E V, casimir E v = ((casVal lam : ℝ) : ℂ) • v)
    {y : TensorProduct ℂ M (Fock n)} (hyT : y ∈ tensFock (genSub E V)) (hyP : y ∈ physicalSubspace ε)
    (hyD : (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y = 0) (hy0 : y ≠ 0) {μ : Fin n → ℝ}
    (hy : IsKHWVec ε (diagE ε (eT E) cpT cmT) μ y) :
    μ = gaW ε lam ∧ tco (sIdx ε) y ≠ 0 ∧ IsKHWVec ε E (lowK ε lam) (tco (sIdx ε) y) := by sorry
