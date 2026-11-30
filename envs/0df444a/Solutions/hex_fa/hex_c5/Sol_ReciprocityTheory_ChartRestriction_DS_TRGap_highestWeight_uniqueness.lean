-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.highestWeight_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:29:48.745494+00:00
-- url     : https://prove2.me/submissions/b47da949-30bd-43d4-9be5-ffea71493c6c

import Definitions.hex_be.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemTensorFockOfCoeffs
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
import Definitions.hex_fa.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARKinv
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_ba.hex_0d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LoweringSpanDiagStable
import Theorems.hex_3c.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dot_add_right_alt
import Theorems.hex_da.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_highestWeight_sub
import Theorems.hex_3e.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_highestWeight_extraction
import Theorems.hex_b9.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_khw_line_of_irr
import Theorems.hex_c7.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_tcoef_mem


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
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : StrictAnti lam)
    {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (hU : IsInfUnitary ε E) {V : Submodule ℂ M}
    (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hcone : ∀ (μ : Fin n → ℝ) (w : M), w ∈ genSub E V → w ≠ 0 → IsKHWVec ε E μ w →
      Lap.LemK.InRootCone (μ - lowK ε lam))
    (hcas : ∀ v ∈ genSub E V, casimir E v = ((casVal lam : ℝ) : ℂ) • v)
    (hlowK : ∀ w ∈ genSub E V, IsKHWVec ε E (lowK ε lam) w → w ∈ V)
    {y z : TensorProduct ℂ M (Fock n)} (hyT : y ∈ tensFock (genSub E V)) (hyP : y ∈ physicalSubspace ε)
    (hyD : (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y = 0) {μ : Fin n → ℝ}
    (hy : IsKHWVec ε (diagE ε (eT E) cpT cmT) μ y)
    (hzT : z ∈ tensFock (genSub E V)) (hzP : z ∈ physicalSubspace ε)
    (hzD : (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) z = 0) (hz0 : z ≠ 0) {ν : Fin n → ℝ}
    (hz : IsKHWVec ε (diagE ε (eT E) cpT cmT) ν z) :
    ∃ c : ℂ, y = c • z := by
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, zero_smul]⟩
  obtain ⟨hμ, hy1, hyK⟩ := highestWeight_extraction hlam hE hcone hcas hyT hyP hyD hy0 hy
  obtain ⟨hν, hz1, hzK⟩ := highestWeight_extraction hlam hE hcone hcas hzT hzP hzD hz0 hz
  obtain ⟨c, hc⟩ := khw_line_of_irr hE hU hV (hlowK _ (tcoef_mem hyT _) hyK) (hlowK _ (tcoef_mem hzT _) hzK)
    hyK hzK hz1
  refine ⟨c, ?_⟩
  by_contra hne
  have hd0 : y - c • z ≠ 0 := sub_ne_zero.2 hne
  rw [hμ] at hy
  rw [hν] at hz
  have hK := highestWeight_sub hy (dot_add_right_alt c hz)
  have hDd : (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) (y - c • z) = 0 := by
    rw [map_sub, map_smul, hyD, hzD, smul_zero, sub_zero]
  have := highestWeight_extraction hlam hE hcone hcas (sub_mem hyT (Submodule.smul_mem _ _ hzT))
    (sub_mem hyP (Submodule.smul_mem _ _ hzP)) hDd hd0 hK
  apply this.2.1
  show tcoef ((fockBasis n).coord (sIdx ε)) (y - c • z) = 0
  rw [map_sub, map_smul]
  exact sub_eq_zero.2 hc
end ReciprocityTheory.ChartRestriction.DS.TRGap
