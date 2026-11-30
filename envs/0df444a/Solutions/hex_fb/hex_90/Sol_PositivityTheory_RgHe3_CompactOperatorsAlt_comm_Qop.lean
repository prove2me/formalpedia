-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.comm_Qop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:39:12.203878+00:00
-- url     : https://prove2.me/submissions/a554382f-49e5-45e7-a70b-631cacd7dbfd

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
import Theorems.hex_20.hex_4c.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_Qop_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CompactOperatorsAlt
theorem _root_.solution {E : Fin n → Fin n → Module.End ℂ M} (ε : Fin n → Bool) (μ : Fin n → ℝ)
    (A : Module.End ℂ M) (hA1 : Commute A (casimirK ε E)) (hA2 : Commute A (casimir E)) (hA3 : ∀ a, Commute A (E a a)) :
    Commute A (Qop ε E μ) := by
  rw [Qop_eq]
  refine ((hA1.smul_right _).sub_right hA2).add_right (Commute.sum_right _ _ _ fun a _ => ?_)
  have h1 : Commute A (E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) := (hA3 a).sub_right ((Commute.one_right A).smul_right _)
  exact (h1.mul_right h1).sub_right ((hA3 a).mul_right (hA3 a))
end PositivityTheory.RgHe3.CompactOperatorsAlt
