-- Prove2me | solution 3 for GroundTheory.ProfCoh.smulPlace_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:44.920104+00:00
-- url     : https://prove2.me/submissions/edd3a8fb-b393-4157-986a-ad16708bc5a3

import Mathlib
import Definitions.hex_d6.hex_20.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ValuationTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise
variable {B : Type*} [CommRing B] [IsDedekindDomain B] {G : Type*} [Group G]
  [MulSemiringAction G B]
omit [IsDedekindDomain B]
theorem solution (σ : G) (w : HeightOneSpectrum B) :
    (smulPlace σ w).asIdeal = σ • w.asIdeal := by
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
  | (try unfold smulPlace; try unfold asIdeal; try unfold w.asIdeal; first | rfl | ring | abel | norm_num | simp_all | grind)
