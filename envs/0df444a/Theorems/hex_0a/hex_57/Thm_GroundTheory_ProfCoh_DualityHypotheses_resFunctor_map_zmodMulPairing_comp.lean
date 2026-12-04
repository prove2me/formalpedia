-- Prove2me | Theorems.hex_0a.hex_57.Thm_GroundTheory_ProfCoh_DualityHypotheses_resFunctor_map_zmodMulPairing_comp
-- name    : GroundTheory.ProfCoh.DualityHypotheses.resFunctor_map_zmodMulPairing_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:07.964197+00:00
-- url     : https://prove2.me/theorems/0a57fb47-d073-5639-8c21-662283ba3fa8
-- title:
--   Duality Hypotheses: res Functor map zmod Mul Pairing comp
-- statement:
--   The Duality Hypotheses construction uses the res Functor map zmod Mul Pairing comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L163-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L163-L178

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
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
omit [IsTopologicalGroup G] [CompactSpace G] [IsDiscreteRep D]

theorem GroundTheory.ProfCoh.DualityHypotheses.resFunctor_map_zmodMulPairing_comp {U V : OpenSubgroup G} (hVU : V ≤ U)
    (hD : ∀ d : D, n • d = 0) :
    (Rep.resFunctor (Subgroup.subgroupOfEquivOfLe
        (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom).map
        (zmodMulPairing n (Rep.res ((V : Subgroup G).subgroupOf U).subtype
          (Rep.res (U : Subgroup G).subtype D)) hD) ≫
        resSubgroupOfHom (show (V : Subgroup G) ≤ U from hVU) D =
      resTensorHom (Subgroup.subgroupOfEquivOfLe
          (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
          (zmodSubgroupOfHom n hVU) (resSubgroupOfHom (show (V : Subgroup G) ≤ U from hVU) D) ≫
        zmodMulPairing n (Rep.res (V : Subgroup G).subtype D) hD := by sorry
