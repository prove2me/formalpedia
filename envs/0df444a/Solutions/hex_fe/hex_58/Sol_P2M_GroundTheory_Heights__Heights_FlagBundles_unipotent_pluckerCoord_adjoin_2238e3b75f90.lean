-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_adjoin_2238e3b75f90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:19:49.877457+00:00
-- url     : https://prove2.me/submissions/1ffda510-c28f-483c-9668-6a5456d95baf

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_36.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
import Theorems.hex_95.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_eq_5a5368258170

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (R : Type) [CommRing R] (N : ℕ) :
    Algebra.adjoin R (Set.range fun x : Fin (N + 1) × Finset (Fin N) =>
        pluckerCoord (firstRows (genericUnipotent R N) x.1.val (Nat.le_of_lt_succ x.1.isLt)) x.2) =
      ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨p, rfl⟩
  apply Algebra.subset_adjoin
  refine ⟨(⟨p.1.2.val + 1, Nat.succ_lt_succ p.1.2.isLt⟩, insert p.1.1 (Finset.Iio p.1.2)), ?_⟩
  exact unipotent_pluckerCoord_eq (fun q => (X q : MvPolynomial (LowerPairs N) R)) p.1.1 p.1.2 p.2
end GroundTheory.Heights₂.Heights.FlagBundles
