-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.spread_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:56:58.746085+00:00
-- url     : https://prove2.me/submissions/984eaade-a5ca-4cbb-92b3-011783872e08

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Model
theorem _root_.solution (u : Wt Unit 2) (h : Dominant u) : spread u = u () 0 - u () 1 := by
  have h01 : u () 1 ≤ u () 0 := h () 0 1 (by decide)
  have hs : (⨆ i, u () i) = u () 0 := by
    apply le_antisymm (ciSup_le fun i => h () 0 i (Fin.zero_le i))
    exact le_ciSup (Set.finite_range _).bddAbove 0
  have hi : (⨅ i, u () i) = u () 1 := by
    apply le_antisymm (ciInf_le (Set.finite_range _).bddBelow 1)
    exact le_ciInf fun i => h () i 1 (Fin.le_last i)
  simp [spread, hs, hi]
end GlobalTheory.CompanionTheory.Ar.Top.Model
