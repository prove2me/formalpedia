-- Prove2me | solution 1 for GroundTheory.ProfCoh.coindShift_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:15:42.965751+00:00
-- url     : https://prove2.me/submissions/a5a2ae4a-d1a7-4265-89aa-1b6e3fa27558

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Theorems.hex_09.hex_8d.Thm_GroundTheory_ProfCoh_coindShift_pow_apply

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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] {H : OpenSubgroup G} {M : Rep.{u} k G} [hN : (H : Subgroup G).Normal]
  {s : G}
include hN
namespace GroundTheory.ProfCoh
theorem _root_.solution {N : ℕ} (hsN : s ^ N ∈ (H : Subgroup G)) :
    coindShift (H := H) (M := M) s ^ N = 1 := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  rw [coindShift_pow_apply]
  change _ = f.1 x
  have hc : x * s ^ N * x⁻¹ ∈ (H : Subgroup G) := hN.conj_mem _ hsN x
  have he : x * s ^ N = x * s ^ N * x⁻¹ * x := by group
  rw [he, coindRes_apply_mul f hc, ← Module.End.mul_apply, ← map_mul,
    show x * (s ^ N)⁻¹ * x⁻¹ * (x * s ^ N * x⁻¹) = 1 by group, map_one, Module.End.one_apply]
end GroundTheory.ProfCoh
