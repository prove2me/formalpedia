-- Prove2me | solution 1 for LevelTowerAlt.rank_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:59.750433+00:00
-- url     : https://prove2.me/submissions/02c9fd30-ba47-4edd-a763-9804b2ce9164

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution {R A B C : Type} [CommRing R] [IsDomain R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R B] (f : A →ₗ[R] B) (h : B →ₗ[R] C)
    (hf : Function.Injective f) (hh : Function.Surjective h) (he : LinearMap.range f = LinearMap.ker h) :
    Module.finrank R C + Module.finrank R A = Module.finrank R B := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker h)
  rw [(h.quotKerEquivOfSurjective hh).finrank_eq, ← he, LinearMap.finrank_range_of_inj hf] at h1
  exact h1
end LevelTowerAlt
