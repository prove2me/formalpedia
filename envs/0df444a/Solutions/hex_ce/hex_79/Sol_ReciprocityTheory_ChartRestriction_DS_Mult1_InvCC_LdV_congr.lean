-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.LdV_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:51:06.665194+00:00
-- url     : https://prove2.me/submissions/ca3dbf45-1fd0-4684-ba53-0b8b47ae90d8

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Theorems.hex_2d.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_expL_mem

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
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open Formalism.REAL
open Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution {f₁ f₂ : Mat k r → ℂ} (h : ∀ g ∈ GV k r, f₁ g = f₂ g) {X : Mat k r} (hX : inLie k r X)
    {g : Mat k r} (hg : g ∈ GV k r) : LdV X f₁ g = LdV X f₂ g := by
  show deriv (fun t : ℝ => f₁ (NormedSpace.exp (-((t : ℂ) • X)) * g)) 0 =
    deriv (fun t : ℝ => f₂ (NormedSpace.exp (-((t : ℂ) • X)) * g)) 0
  congr 1
  funext t
  exact h _ (expL_mem hX t hg)
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
