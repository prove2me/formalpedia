-- Prove2me | solution 3 for Formalism.MainNotions.SelectionLemmas.Pf.segDeg_eq_Pol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:02.165522+00:00
-- url     : https://prove2.me/submissions/f645a155-19cb-4090-85fe-939bd4a5bb58

import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem solution (O : Type) [CommRing O] (r K : ℕ) (b : ℤ → ℕ) :
    restrictSupport O (Dat.segDegSet (r := r) K b) = Pol O (r + K) b := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Pol; first | rfl | omega | ring | norm_num | simp_all | grind)
