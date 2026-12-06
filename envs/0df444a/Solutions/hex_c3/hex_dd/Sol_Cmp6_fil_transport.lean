-- Prove2me | solution 1 for Cmp6.fil_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:58.730472+00:00
-- url     : https://prove2.me/submissions/13e64bae-7f5e-41f5-9975-92cda55b875d

import Mathlib
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_1d.hex_26.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_ThetaKernelDeRham_KerThetaEqSpanSymmTBdR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L] [Algebra A K]
    [Algebra B L] (f : A ≃+* B) (F : K ≃+* L) (h : ∀ y, F (algebraMap A K y) = algebraMap B L (f y))
    (t : B) (a : ℤ) (x : K) :
    x ∈ Submodule.span A {algebraMap A K (f.symm t) ^ a} ↔
      F x ∈ Submodule.span B {algebraMap B L t ^ a} := by
  have ht : F (algebraMap A K (f.symm t) ^ a) = algebraMap B L t ^ a := by
    rw [map_zpow₀, h, RingEquiv.apply_symm_apply]
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨f c, by rw [Algebra.smul_def, Algebra.smul_def, map_mul, h, ht]⟩
  · rintro ⟨c, hc⟩
    refine ⟨f.symm c, F.injective ?_⟩
    rw [← hc, Algebra.smul_def, Algebra.smul_def, map_mul, h, ht, RingEquiv.apply_symm_apply]
end Cmp6
