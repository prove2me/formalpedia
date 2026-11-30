-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.Rw_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:15:40.731736+00:00
-- url     : https://prove2.me/submissions/c9e663bc-ebb4-4a22-9153-f2ce8067fdac

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
import Theorems.hex_1b.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_RdV_th

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution (v : List (Mat k r)) (f : Mat k r → ℂ) :
    v.foldr RdV (f ∘ th k r γ) = (v.map (gbar k r γ)).foldr LdV f ∘ th k r γ := by
  induction v with
  | nil => rfl
  | cons X v ih => rw [List.foldr_cons, ih, RdV_th hE, List.map_cons, List.foldr_cons]
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
