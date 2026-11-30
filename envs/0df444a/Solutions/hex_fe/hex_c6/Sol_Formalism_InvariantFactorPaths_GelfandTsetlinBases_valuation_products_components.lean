-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.GelfandTsetlinBases.valuation_products_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T01:13:52.961194+00:00
-- url     : https://prove2.me/submissions/67f1bb0b-fba5-4e6d-af64-f47f30d6a74c

import Mathlib
import Definitions.hex_aa.hex_cc.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_ValuationProductsComponents
import Definitions.hex_6e.hex_65.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ActFormContract
import Definitions.hex_44.hex_fb.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_LeIffLtColHeight
import Definitions.hex_d5.hex_28.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_PathProductHighestWeight
import Definitions.hex_d0.hex_98.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ExistsSuppOfEvalNe
import Definitions.hex_16.hex_85.Def_Formalism_ThetaLogCoordinates_JacobiPathWeights_JacobiMinorProofs_ValuationProductsComponents
import Theorems.hex_d3.hex_37.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_psi_bound
import Theorems.hex_90.hex_2f.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_gen_mem_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.InvariantFactorPaths.GelfandTsetlinBases
theorem _root_.solution : ValuationProductsComponents := by
  intro k _ n N i isVec B μ I hp hI hi
  constructor
  · intro m hm
    unfold valS
    refine Finset.le_min fun j hj => ?_
    obtain ⟨e, he, rfl⟩ := (gen_mem_supp isVec _ true _ j).1 hj
    have := A0.psi_bound (k := k) hp hI hi (S := {j : ℕ | j < i}) (fun j => Iff.rfl) true m
      (by simpa using hm) e he
    simp only [A0.sgn, if_true, one_mul] at this
    exact WithTop.coe_le_coe.2 this
  · intro m hm
    unfold lam1S
    refine Finset.max_le fun j hj => ?_
    obtain ⟨e, he, rfl⟩ := (gen_mem_supp isVec _ false _ j).1 hj
    have := A0.psi_bound (k := k) hp hI hi (S := {j : ℕ | j < i}) (fun j => Iff.rfl) false m
      (by simpa using hm) e he
    simp only [A0.sgn, Bool.false_eq_true, if_false] at this
    exact WithBot.coe_le_coe.2 (by linarith)
end Formalism.InvariantFactorPaths.GelfandTsetlinBases
