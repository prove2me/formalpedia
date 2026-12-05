-- Prove2me | solution 1 for GlobalTheory.StarIntegralityLemmas.star_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:08:52.327051+00:00
-- url     : https://prove2.me/submissions/d8225a61-c42a-4002-8d03-4aad44420604

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_a0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.StarIntegralityLemmas
theorem solution {K : Type} [Field K] [NumberField K] [StarRing K] (r : 𝓞 K) :
    ∃ r' : 𝓞 K, (r' : K) = star (r : K) := by
  have hi : IsIntegral ℤ (star (r : K)) := by
    have := (RingOfIntegers.isIntegral_coe r).map (starRingEnd K).toIntAlgHom
    simpa [starRingEnd_apply] using this
  exact ⟨⟨star (r : K), (mem_integralClosure_iff ℤ K).mpr hi⟩, rfl⟩
