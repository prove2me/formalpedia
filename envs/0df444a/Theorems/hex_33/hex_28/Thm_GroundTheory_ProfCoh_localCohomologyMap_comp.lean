-- Prove2me | Theorems.hex_33.hex_28.Thm_GroundTheory_ProfCoh_localCohomologyMap_comp
-- name    : GroundTheory.ProfCoh.localCohomologyMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:56.66818+00:00
-- url     : https://prove2.me/theorems/3328181d-637d-5fa7-83bc-2f1b3d43e4d0
-- title:
--   Prof Coh: local Cohomology Map comp
-- statement:
--   The Prof Coh construction uses the local Cohomology Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L169-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/LocalMaps.lean#L169-L177

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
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
variable {k K E Kv Ωv : Type u} [CommRing k] [Field K] [Field E] [Field Kv] [Field Ωv]
  [Algebra K E] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
  [IsGalois K E]

theorem GroundTheory.ProfCoh.localCohomologyMap_comp (ι : E →ₐ[K] Ωv) (g : Gal(E/K)) (A : Rep.{u} k Gal(E/K))
    [IsDiscreteRep A] (n : ℕ) :
    localCohomologyMap Kv (ι.comp (g : E →ₐ[K] E)) A n =
      localCohomologyMap Kv ι A n ≫
        cohomologyMapAlong (MonoidHom.id _) continuous_id
          (conjResMor (φ := decompHom Kv ι) (φ' := decompHom Kv (ι.comp (g : E →ₐ[K] E))) A g
            (decompHom_comp ι g)) n := by sorry
