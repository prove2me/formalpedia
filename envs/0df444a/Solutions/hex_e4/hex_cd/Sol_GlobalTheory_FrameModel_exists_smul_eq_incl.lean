-- Prove2me | solution 1 for GlobalTheory.FrameModel.exists_smul_eq_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:06:11.943007+00:00
-- url     : https://prove2.me/submissions/4a5eb1a6-2e5c-460d-b799-60c95fcc355c

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {h : ℕ} (y : Fin h → C) :
    ∃ (o : O) (t : Fin h → O), algebraMap O C o ≠ 0 ∧ incl C h t = algebraMap O C o • y := by
  haveI : IsDomain O := hv.hom_inj.isDomain
  haveI : IsFractionRing O C := hv.isFractionRing
  obtain ⟨o, ho⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) y
  choose t ht using ho
  refine ⟨o, t, fun e => nonZeroDivisors.coe_ne_zero o (hv.hom_inj (by rw [e, map_zero])), ?_⟩
  funext i
  show algebraMap O C (t i) = _
  rw [ht i, Pi.smul_apply, algebraMap_smul]
end GlobalTheory.FrameModel
