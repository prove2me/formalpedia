-- Prove2me | solution 2 for GroundTheory.Brauer.H2mul.mulEquivH2_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:56.759648+00:00
-- url     : https://prove2.me/submissions/66d4ef03-8d6d-44e3-ac00-0f0c8d2471fd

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
variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
open GroundTheory.Brauer.H2mul
theorem solution (c : mulCocycles₂ G M) :
    mulEquivH2 (mk G M c) = Multiplicative.ofAdd (H2π (Rep.ofMulDistribMulAction G M)
      (cocyclesOfIsMulCocycle₂ (f := (c : G × G → M)) c.2)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
