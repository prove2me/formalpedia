-- Prove2me | solution 1 for GroundTheory.LocalField.mem_unramifiedOpenSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:32.325661+00:00
-- url     : https://prove2.me/submissions/0557c69c-2939-452a-b09f-ffc30b6e7b56

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
open ProfiniteInteger
namespace GroundTheory.LocalField
theorem _root_.solution {n : ℕ+} {σ : Ω ≃ₐ[K] Ω} :
    σ ∈ (unramifiedOpenSubgroup K Ω n : Subgroup (Ω ≃ₐ[K] Ω)) ↔
      Multiplicative.toAdd (unramifiedDegree K Ω σ) ∈ multiples n :=
  Iff.rfl
end GroundTheory.LocalField
