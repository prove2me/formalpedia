-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.exists_root_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:29:35.967662+00:00
-- url     : https://prove2.me/submissions/f578c301-2f77-41f8-9e71-bef9f7a76c5b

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
theorem _root_.solution {C : Type} [Field C] [IsAlgClosed C] (v : Valuation C NNReal)
    (P : C[X]) (hP : P.Monic) (r : C) (hr : v (P.eval r) < 1) :
    ∃ z, P.eval z = 0 ∧ v (r - z) < 1 := by
  by_contra h
  push Not at h
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP, map_multiset_prod,
    Multiset.map_map] at hr
  refine absurd hr (not_lt.2 (Multiset.one_le_prod_of_one_le ?_))
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
  exact h z (isRoot_of_mem_roots hz)
end PositivityTheory.HtPt.Rb
