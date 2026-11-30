-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.sum_pairs_split_first_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:43:36.944537+00:00
-- url     : https://prove2.me/submissions/84ae1887-749b-494b-b686-157737f2fdd6

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {G : Type*} [AddCommGroup G] (n : ℕ) (A : Fin (n + 1) → G)
    (B : Fin (n + 1) → Fin (n + 1) → G) :
    ∑ j, A j - ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), B j l =
      (A 0 - ∑ t : Fin n, B 0 t.succ) +
        (∑ j : Fin n, A j.succ - ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), B j.succ l.succ) := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos,
    if_true, if_false, Fin.not_lt_zero, zero_add]
  abel
end Formalism.CohomologicalDescent.Symmetrization
