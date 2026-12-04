-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_range_lsmul_eq_ker___c85aef1cd407
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:30.164067+00:00
-- url     : https://prove2.me/submissions/5a1f8beb-a4f2-42fb-9f15-6c6b4a20271e

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq
import Theorems.hex_40.hex_fb.Thm_P2M_GroundTheory_ProfCoh_kummerRes__apply_ffbee7f3a77d
import Theorems.hex_33.hex_0b.Thm_P2M_GroundTheory_ProfCoh_cohomology_exact__5de6903b6f2d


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
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
include hS
namespace GroundTheory.ProfCoh
theorem _root_.solution (i : ℕ) :
    LinearMap.range (LinearMap.lsmul ℤ (cohomology (Rep.res N.subtype O) i) (n : ℤ)) =
      LinearMap.ker (kummerResδ N hS i).toIntLinearMap := by
  refine le_antisymm (range_lsmul_le_ker_δ N hS i) fun y hy => ?_
  rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, kummerResδ_apply] at hy
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (cohomology_exact₃ (shortExact_map_res N hS) i (i + 1) rfl) y hy
  let z' : cohomology (Rep.res N.subtype O) i := z
  have hz' : (cohomologyMap ((Rep.resFunctor N.subtype).map (n • 𝟙 O)) i).hom z' = y := hz
  refine ⟨z', ?_⟩
  change (n : ℤ) • z' = y
  rw [natCast_zsmul, ← cohomologyMap_res_nsmul_apply N O n i]
  exact hz'
end GroundTheory.ProfCoh
