-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.kset_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:48:18.428625+00:00
-- url     : https://prove2.me/submissions/d6bbb018-46e3-41bb-b925-5034496237b0

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) : kᴴ ∈ Kset ε := by
  refine ⟨?_, ?_⟩
  · have := hk.1
    rw [Matrix.mem_unitaryGroup_iff] at this ⊢
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
    rw [star_eq_conjTranspose] at this
    exact mul_eq_one_comm.mp this
  · have hJ : (Jm ε)ᴴ = Jm ε := by
      simp only [Jm, Matrix.diagonal_conjTranspose]
      congr 1
      funext a
      by_cases h : ε a = true <;> simp [h]
    have := congrArg Matrix.conjTranspose hk.2
    rw [conjTranspose_mul, conjTranspose_mul, hJ] at this
    exact this.symm
end ReciprocityTheory.ChartRestriction.DS.TRGap
