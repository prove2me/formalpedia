-- Prove2me | Theorems.hex_16.hex_57.Thm_GroundTheory_ProfCoh_piRepHom_apply
-- name    : GroundTheory.ProfCoh.piRepHom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:57.156169+00:00
-- url     : https://prove2.me/theorems/1657f9d8-19c1-56ed-a08b-f60e64f8002c
-- title:
--   Prof Coh: pi Rep Hom apply
-- statement:
--   The Prof Coh construction uses the pi Rep Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/ConeMap.lean#L113-L115

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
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
variable {k : Type u} [CommRing k] {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)]

theorem GroundTheory.ProfCoh.piRepHom_apply {Aᵣ Bᵣ : ∀ w, Rep.{u} k (F w)} (g : ∀ w, Aᵣ w ⟶ Bᵣ w)
    (e : ∀ w, Aᵣ w) (w : κ) : (piRepHom g).hom e w = (g w).hom (e w) := by sorry
