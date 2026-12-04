-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.isPerfectPairing_openSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:34.728589+00:00
-- url     : https://prove2.me/submissions/4a35beaf-1b06-42f5-9091-f4b239cc3c75

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_b2.hex_17.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_fromSubgroupOf
import Theorems.hex_0e.hex_d8.Thm_GroundTheory_ProfCoh_DualityHypotheses_t_cohomologyCores_openSubgroupOf
import Theorems.hex_c9.hex_c7.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_zmodFromSubgroupOf
import Theorems.hex_5d.hex_8e.Thm_GroundTheory_ProfCoh_DualityHypotheses_fromSubgroupOf_cupPairing
import Theorems.hex_87.hex_75.Thm_GroundTheory_ProfCoh_bijective_of_bijective_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H
namespace GroundTheory.ProfCoh.DualityHypotheses
theorem _root_.solution (U V : OpenSubgroup G) (hVU : V ≤ U) :
    IsPerfectPairing
      (bilinAddHom (cupPairing (zmodMulPairing n (Rep.res (openSubgroupOf U V :
        Subgroup (U : Subgroup G)).subtype (Rep.res (U : Subgroup G).subtype D))
        (nsmul_eq_zero_of_nonempty_addEquiv H.nonempty_addEquiv)) (show 1 + 1 = 2 from rfl)))
      ((H.t U).toAddMonoidHom.comp (cohomologyCores (openSubgroupOf U V)
        (Rep.res (U : Subgroup G).subtype D) 2).hom.toAddMonoidHom) := by
  obtain ⟨P₁, P₂⟩ := H.isPerfectPairing V
  have hD := nsmul_eq_zero_of_nonempty_addEquiv H.nonempty_addEquiv
  have key : ∀ a b, (H.t U) ((cohomologyCores (openSubgroupOf U V)
      (Rep.res (U : Subgroup G).subtype D) 2).hom
        (cupPairing (zmodMulPairing n (Rep.res ((V : Subgroup G).subgroupOf U).subtype
          (Rep.res (U : Subgroup G).subtype D)) hD) (show 1 + 1 = 2 from rfl) a b)) =
      H.t V (cupPairing (zmodMulPairing n (Rep.res (V : Subgroup G).subtype D) hD)
        (show 1 + 1 = 2 from rfl)
        ((cohomologyMapAlong
          (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
          (continuous_subgroupOfEquivOfLe_symm _) (zmodSubgroupOfHom n hVU) 1).hom a)
        ((fromSubgroupOf hVU D 1).hom b)) := by
    intro a b
    rw [H.t_cohomologyCores_openSubgroupOf U V hVU]
    exact congrArg (H.t V) (fromSubgroupOf_cupPairing hVU hD a b)
  constructor
  · exact bijective_of_bijective_comp P₁ (bijective_zmodFromSubgroupOf hVU 1)
      (γ := (fromSubgroupOf hVU D 1).hom.toAddMonoidHom) (bijective_fromSubgroupOf hVU D 1)
      (fun a b => key a b)
  · exact bijective_of_bijective_comp P₂ (bijective_fromSubgroupOf hVU D 1)
      (γ := (cohomologyMapAlong
          (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
          (continuous_subgroupOfEquivOfLe_symm _) (zmodSubgroupOfHom n hVU) 1).hom.toAddMonoidHom)
      (bijective_zmodFromSubgroupOf hVU 1) (fun b a => key a b)
end GroundTheory.ProfCoh.DualityHypotheses
