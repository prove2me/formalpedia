-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.mIdeal_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:38:31.989025+00:00
-- url     : https://prove2.me/submissions/d2be32ef-0ddc-407f-bf92-b237d7d9ad5f

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) : (mIdeal v R hv).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨by rw [mem_mIdeal]; simp, fun J x _ hx hxJ => ?_⟩
  rw [mem_mIdeal, not_lt] at hx
  have hu : IsUnit x := hv.isUnit_of_one' (le_antisymm (hv.map_le_one _) hx)
  rw [← Ideal.eq_top_iff_one]
  exact J.eq_top_of_isUnit_mem hxJ hu
end PositivityTheory.HtPt.Rb
