-- Prove2me | solution 2 for GroundTheory.Brauer.H2mul.map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:53:10.063795+00:00
-- url     : https://prove2.me/submissions/74c0ff2b-c192-4527-9f07-514296784f6a

import Mathlib
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open groupCohomology
universe u v u' v'
variable (G : Type u) (M : Type v) [Group G] [CommGroup M] [MulDistribMulAction G M]
open GroundTheory.Brauer.H2mul
variable {G M}
variable {G' : Type u'} {M' : Type v'} [Group G'] [CommGroup M'] [MulDistribMulAction G' M']
variable {N : Type v'} [CommGroup N] [MulDistribMulAction G N]
theorem solution {P : Type*} [CommGroup P] [MulDistribMulAction G P] (φ : M →*[G] N)
    (ψ : N →*[G] P) : map (ψ.comp φ) = (map ψ).comp (map φ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
