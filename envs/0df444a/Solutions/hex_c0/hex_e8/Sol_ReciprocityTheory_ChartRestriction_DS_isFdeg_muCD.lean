-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isFdeg_muCD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:27:35.106139+00:00
-- url     : https://prove2.me/submissions/7b6dd493-2b68-44fc-aa9e-878a5ba3bae8

import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Theorems.hex_9e.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_isFdeg_smul
import Theorems.hex_a9.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_muCD_isHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {μ : Measure (Formalism.REAL.UJ ε)} [μ.IsHaarMeasure] {d : ℝ}
    (hd : Formalism.MainNotions.S.IsFdeg μ σ d) : ∃ d' : ℝ, Formalism.MainNotions.S.IsFdeg (muCD ε) σ d' := by
  haveI := muCD_isHaar ε
  obtain ⟨c, hcpos, hsm⟩ : ∃ c : NNReal, 0 < c ∧ muCD ε = c • μ :=
    ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure (muCD ε) μ,
      Measure.isMulLeftInvariant_eq_smul (muCD ε) μ⟩
  have hsm' : muCD ε = ((c : NNReal) : ENNReal) • μ := by
    rw [hsm]
    ext s _
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def]
  have h := isFdeg_smul (NNReal.coe_pos.mpr hcpos) hd
  rw [ENNReal.ofReal_coe_nnreal, ← hsm'] at h
  exact ⟨_, h⟩
end ReciprocityTheory.ChartRestriction.DS
