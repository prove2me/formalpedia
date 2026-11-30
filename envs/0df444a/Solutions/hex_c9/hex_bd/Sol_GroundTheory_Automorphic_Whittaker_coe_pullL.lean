-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.coe_pullL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:21.913551+00:00
-- url     : https://prove2.me/submissions/4d3a731a-0786-471e-8dd6-d63ca7fc7d75

import Mathlib
import Definitions.hex_d5.hex_8b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups
import Definitions.hex_17.hex_16.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter Set
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
noncomputable section
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (φ : locallyConstantCompactSupport Y ℂ ℂ) :
    ((pullL e φ : locallyConstantCompactSupport X ℂ ℂ) : X → ℂ) = (φ : Y → ℂ) ∘ e := rfl
end GroundTheory.Automorphic.Whittaker
