-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.frob_pow_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:48:13.227394+00:00
-- url     : https://prove2.me/submissions/f5eba7d2-5dc4-4522-b943-babeae043101

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Theorems.hex_c0.hex_38.Thm_PositivityTheory_HtPt_Rb_finrank_eq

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
theorem _root_.solution (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [CharP F p]
    (f : ℕ) (hc : Fintype.card F = p ^ f) (n m : Fin f)
    (h : ∀ a : F, a ^ p ^ (n : ℕ) = a ^ p ^ (m : ℕ)) : n = m := by
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hf := finrank_eq p F f hc
  subst hf
  apply (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) F).1
  ext a
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card]
  exact h a
end PositivityTheory.HtPt.Rb
