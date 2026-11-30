-- Prove2me | solution 1 for GlobalTheory.Semicont.tensorKer_injective_of_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:07.075794+00:00
-- url     : https://prove2.me/submissions/97ced0bc-00bc-47c4-8523-7aa351e3a490

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
namespace GlobalTheory.Semicont
theorem _root_.solution (S N : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (g : M₁ →ₗ[R] M₂)
    (r : M₁ →ₗ[R] LinearMap.ker g) (hr : r ∘ₗ (LinearMap.ker g).subtype = LinearMap.id) :
    Injective (LinearMap.tensorKer S N g) := by
  intro x y hxy
  have h := congrArg (fun z => r.lTensor N z.1) hxy
  simpa only [LinearMap.tensorKer_coe, ← LinearMap.lTensor_comp_apply, hr, LinearMap.lTensor_id,
    LinearMap.id_apply] using h
end GlobalTheory.Semicont
