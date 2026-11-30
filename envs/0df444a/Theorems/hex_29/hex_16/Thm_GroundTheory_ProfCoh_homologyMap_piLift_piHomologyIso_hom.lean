-- Prove2me | Theorems.hex_29.hex_16.Thm_GroundTheory_ProfCoh_homologyMap_piLift_piHomologyIso_hom
-- name    : GroundTheory.ProfCoh.homologyMap_piLift_piHomologyIso_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:18.582296+00:00
-- url     : https://prove2.me/theorems/29165bbc-9984-5233-9f66-b4f7f7bb2f70
-- title:
--   Prof Coh: homology Map pi Lift pi Homology Iso hom
-- statement:
--   The Prof Coh construction uses the homology Map pi Lift pi Homology Iso hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L88-L97

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable {ι : Type u} (K : ι → CochainComplex (ModuleCat.{u} k) ℕ)

theorem GroundTheory.ProfCoh.homologyMap_piLift_piHomologyIso_hom {M : CochainComplex (ModuleCat.{u} k) ℕ}
    (g : ∀ v, M ⟶ K v) (n : ℕ) :
    HomologicalComplex.homologyMap (piLift g) n ≫ (piHomologyIso K n).hom =
      ModuleCat.ofHom (LinearMap.pi fun v => (HomologicalComplex.homologyMap (g v) n).hom) := by sorry
