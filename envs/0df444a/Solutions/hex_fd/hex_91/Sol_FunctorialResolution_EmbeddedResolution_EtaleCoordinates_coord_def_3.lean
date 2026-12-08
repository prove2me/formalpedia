-- Prove2me | solution 3 for FunctorialResolution.EmbeddedResolution.EtaleCoordinates.coord_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:27:40.195581+00:00
-- url     : https://prove2.me/submissions/425a8ee6-96af-4cfd-84fa-85c11647dbe6

import Mathlib
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.EtaleCoordinates
variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
variable [Algebra (MvPolynomial ι k) S]
theorem solution (i : ι) :
    coord k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold coord; try unfold algebraMap; try unfold MvPolynomial; first | rfl | simp_all | ring | omega | grind | aesop)
