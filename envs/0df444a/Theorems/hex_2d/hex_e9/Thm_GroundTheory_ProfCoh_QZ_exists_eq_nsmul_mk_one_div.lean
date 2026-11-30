-- Prove2me | Theorems.hex_2d.hex_e9.Thm_GroundTheory_ProfCoh_QZ_exists_eq_nsmul_mk_one_div
-- name    : GroundTheory.ProfCoh.QZ.exists_eq_nsmul_mk_one_div
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:18:23.347101+00:00
-- url     : https://prove2.me/theorems/2de9ae25-ddb0-4b92-9b7c-0a948c79d31d
-- title:
--   QZ: exists eq nsmul mk one div
-- statement:
--   The QZ construction uses the exists eq nsmul mk one div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L181-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L181-L187

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.QZ

theorem GroundTheory.ProfCoh.QZ.exists_eq_nsmul_mk_one_div {n : ℕ} (hn : 0 < n) {x : QZ} (hx : n • x = 0) :
    ∃ m : ℕ, x = m • mk (1 / n) := by sorry
