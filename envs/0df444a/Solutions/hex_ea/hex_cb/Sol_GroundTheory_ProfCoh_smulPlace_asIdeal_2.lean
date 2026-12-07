-- Prove2me | solution 2 for GroundTheory.ProfCoh.smulPlace_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:12.286916+00:00
-- url     : https://prove2.me/submissions/b5347842-6fcc-4406-adab-fbccd3355220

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
