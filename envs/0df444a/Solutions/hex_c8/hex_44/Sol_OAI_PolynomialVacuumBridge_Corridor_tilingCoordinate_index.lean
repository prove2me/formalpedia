-- Prove2me | solution 1 for OAI.PolynomialVacuumBridge.Corridor.tilingCoordinate_index
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T12:56:26.738091+00:00
-- url     : https://prove2.me/submissions/2adb8a5e-be16-45af-a0c2-a4a7f1c5c40b

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/HoneycombCorridor/Convexity.lean:L17-L47
-- (upload_full_project.md Phase 4): solution for node OAI.PolynomialVacuumBridge.Corridor.tilingCoordinate_index. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells
import Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
import Definitions.hex_f7.hex_61.Def_OAI_Combinatorics_HoneycombCorridor_Currents
import Definitions.hex_82.hex_c0.Def_OAI_Combinatorics_HoneycombCorridor_PotentialSupport
import Definitions.hex_6e.hex_d4.Def_OAI_Combinatorics_HoneycombCorridor_Incidence
import Definitions.hex_db.hex_9d.Def_OAI_Combinatorics_HoneycombCorridor_Curvature
import Definitions.hex_31.hex_05.Def_OAI_Combinatorics_HoneycombCorridor_Polygons
import Definitions.hex_c0.hex_29.Def_OAI_Combinatorics_HoneycombCorridor_CollisionPhase
import Definitions.hex_b6.hex_91.Def_OAI_Combinatorics_HoneycombCorridor_CycleSplice
import Definitions.hex_e6.hex_b8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionHistories
import Definitions.hex_c0.hex_cf.Def_OAI_Combinatorics_HoneycombCorridor_PolygonGeometry
import Definitions.hex_e5.hex_9c.Def_OAI_Combinatorics_HoneycombCorridor_CollisionCancellation
import Definitions.hex_fd.hex_e1.Def_OAI_Combinatorics_HoneycombCorridor_Traversals
import Definitions.hex_7e.hex_6f.Def_OAI_Combinatorics_HoneycombCorridor_ReturnCycles
import Definitions.hex_03.hex_c8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionStems
import Definitions.hex_ba.hex_88.Def_OAI_Combinatorics_HoneycombCorridor_CollisionGrouping
import Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity

-- ---- from OAI.Combinatorics.HoneycombCorridor.Convexity ----
namespace OAI

noncomputable section

namespace PolynomialVacuumBridge.Corridor

theorem tilingCoordinate_index (v : Vertex) (k : Fin 3) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      tilingCoordinate k (position v) = (boxIndex v k : ℝ) + a := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  cases v with
  | up i j =>
    fin_cases k
    · refine ⟨1/3,by norm_num,by norm_num,?_⟩
      simp [tilingCoordinate,position,boxIndex]
      field_simp
    · refine ⟨1/3,by norm_num,by norm_num,?_⟩
      simp [tilingCoordinate,position,boxIndex]
      field_simp
      ring
    · refine ⟨2/3,by norm_num,by norm_num,?_⟩
      simp [tilingCoordinate,position,boxIndex]
      field_simp
      ring
  | down i j =>
    fin_cases k
    · refine ⟨2/3,by norm_num,by norm_num,?_⟩
      simp [tilingCoordinate,position,boxIndex]
      field_simp
    · refine ⟨2/3,by norm_num,by norm_num,?_⟩
      simp [tilingCoordinate,position,boxIndex]
      field_simp
      ring
    · refine ⟨1/3,by norm_num,by norm_num,?_⟩
      simp [tilingCoordinate,position,boxIndex]
      field_simp
      ring

end PolynomialVacuumBridge.Corridor

end

end OAI

-- ---- platform node ----
open OAI OAI.PolynomialVacuumBridge OAI.PolynomialVacuumBridge.Corridor


theorem solution : type_of% @_root_.OAI.PolynomialVacuumBridge.Corridor.tilingCoordinate_index := @_root_.OAI.PolynomialVacuumBridge.Corridor.tilingCoordinate_index
