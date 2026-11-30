-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.prod_one_add_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:39.925617+00:00
-- url     : https://prove2.me/submissions/6513fe8d-a554-4fab-a2d1-cc856fcea05f

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] (x : ι → R) (N : ι → ℕ) :
    ∏ l, (1 + x l) ^ N l =
      ∑ κ ∈ Fintype.piFinset (fun l => Finset.range (N l + 1)), ∏ l, ((N l).choose (κ l) : R) * x l ^ κ l := by
  rw [Finset.prod_congr rfl (fun l _ => (show (1 + x l) ^ N l =
      ∑ k ∈ Finset.range (N l + 1), ((N l).choose k : R) * x l ^ k by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]))]
  exact Finset.prod_univ_sum _ _
end Formalism.MainNotions.TheoremBConstants
