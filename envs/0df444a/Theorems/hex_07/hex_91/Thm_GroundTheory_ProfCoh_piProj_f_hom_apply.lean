-- Prove2me | Theorems.hex_07.hex_91.Thm_GroundTheory_ProfCoh_piProj_f_hom_apply
-- name    : GroundTheory.ProfCoh.piProj_f_hom_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:16.939486+00:00
-- url     : https://prove2.me/theorems/07912672-8e1a-5c62-a832-66f0548d779f
-- title:
--   Prof Coh: pi Proj f hom apply
-- statement:
--   The Prof Coh construction uses the pi Proj f hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CompactSupportCohomology/HomologyMapPiLiftPiHomologyIsoHom.lean#L30-L32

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

theorem GroundTheory.ProfCoh.piProj_f_hom_apply (v : ι) (n : ℕ) (x : (piComplex K).X n) :
    ((piProj K v).f n).hom x = x v := by sorry
