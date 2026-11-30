-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_LdV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:04:10.099799+00:00
-- url     : https://prove2.me/submissions/eaba67d8-64b0-45b9-97c1-75eb996947d4

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Theorems.hex_56.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_LdV_eq
import Theorems.hex_92.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_cast_succ_le
import Theorems.hex_0f.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_one_le_cast_succ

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
theorem _root_.solution {m : ℕ} {f : Mat k r → ℂ} (hf : CkOn ((m + 1 : ℕ) : ℕ∞) (GV k r) f) {X : Mat k r}
    (hX : inLie k r X) : CkOn (m : ℕ∞) (GV k r) (LdV X f) := by
  intro g₀ hg₀
  obtain ⟨U, f', hU, h0, hc, he⟩ := hf g₀ hg₀
  refine ⟨U, fun h => fderiv ℝ f' h (-(mulL X h)), hU, h0, ?_, ?_⟩
  · have h1 := hc.fderiv_of_isOpen hU (cast_succ_le m)
    have h2 : ContDiffOn ℝ ((m : ℕ∞) : WithTop ℕ∞) (fun h : Mat k r => -(mulL X h)) U :=
      (mulL X).contDiff.neg.contDiffOn
    exact h1.clm_apply h2
  · intro h hh hG
    exact LdV_eq hU hh hG ((hc.differentiableOn (one_le_cast_succ m)).differentiableAt (hU.mem_nhds hh)) he hX
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
