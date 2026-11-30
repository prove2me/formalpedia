-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.wtComp_mem
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T22:44:26.309169+00:00
-- url     : https://prove2.me/submissions/dc80157f-60a6-4124-bd15-56958bb3afcb

import Definitions.hex_98.hex_4d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementC
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
import Definitions.hex_61.hex_38.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersHolds
import Definitions.hex_39.hex_6e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_RestrictionMinMaxIntHolds
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply



set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (LL : Letters N) (j : ℕ) (w : Fin r → ℤ) (x : MvPolynomial (Fin N × Fin r) ℚ_[p]) :
    wtComp p LL j w x ∈ WtSpC p LL j univ w := by
  unfold wtComp compP
  refine Submodule.sum_mem _ fun m _ => ?_
  split_ifs with h
  · rw [WtSpC, MvPolynomial.mem_restrictSupport_iff]
    intro m' hm'
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')]
    simp only [Set.mem_setOf_eq]
    intro c _
    exact h c
  · exact Submodule.zero_mem _
end Formalism.InvariantFactorPaths.L4
