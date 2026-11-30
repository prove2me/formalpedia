-- Prove2me | solution 1 for BookProof.ChapterGravityProjDirectSum.isCompl_spatial_time_range
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:29:13.30005+00:00
-- url     : https://prove2.me/submissions/2e4714ac-e132-4576-bb0d-f5dfe6e50e97

-- Generated from ChapterGravityProjDirectSum.lean — solution of BookProof.ChapterGravityProjDirectSum.isCompl_spatial_time_range
import Mathlib
import Definitions.hex_18.hex_1f.Def_ChapterGravityProjDirectSum
import Theorems.hex_31.hex_4e.Thm_BookProof_ChapterGravityProjDirectSum_isCompl_range_of_add_eq_id
import Theorems.hex_1c.hex_ae.Thm_BookProof_ChapterGravityProjDirectSum_mulVecLin_spatial_add_time
import Theorems.hex_76.hex_db.Thm_BookProof_ChapterGravityProjDirectSum_mulVecLin_spatial_comp_time
import Theorems.hex_1a.hex_02.Thm_BookProof_ChapterGravityProjDirectSum_mulVecLin_time_comp_spatial
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
import Definitions.hex_8c.hex_c4.Def_ChapterGravityTimeProj
open BookProof.ChapterGravityProjDirectSum



open Matrix


open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityTimeProj

set_option maxHeartbeats 1000000 in
theorem solution (v : Fin 4 → ℝ) (hv : minkSq v = -1) :
    IsCompl (LinearMap.range (spatialProj v).mulVecLin)
      (LinearMap.range (timeProj v).mulVecLin) :=
  isCompl_range_of_add_eq_id _ _ (mulVecLin_spatial_add_time v)
      (mulVecLin_spatial_comp_time v hv) (mulVecLin_time_comp_spatial v hv)
