-- Prove2me | Theorems.hex_30.hex_52.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_hasDerivAt_T
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08.hasDerivAt_T
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-11T13:28:23.669195+00:00
-- url     : https://prove2.me/theorems/30520216-a07b-40fa-9619-58d8a114f7e7
-- title:
--   Supporting lemma: VIII08.hasDerivAt_T
-- statement:
--   If hg is continuous on [3,infinity), then for every R>3, T(hg) has derivative R/(R-1)*segV(hg)(R).
--
--   Scope: This node asserts exactly its displayed Lean statement with every hypothesis retained. Its role in Atlas VIII does not narrow more general supporting results to the fixed RN anchor. The project does not establish a finite-rotation spacetime, extension of such a spacetime through a horizon, or a normalized physical magnetic moment. Radial endpoint extensions proved in the displayed theorems are retained. No literature priority is claimed.
-- source:
--   Project formalization, frozen source commit 323deba9a80475cfd477eb35bd415aa9d2dc18ff; Atlas/EinsteinMaxwell/ES5/KerrSchild/VIII08/Deriv.lean, lines 28-42; SHA-256 bba15c05547d4e5349ce48a76d2ab844eb2e12dca5f13685b794527afcf4afe1. No public repository URL is claimed. Background radial equations: Froeb et al., EPJC 82 (2022) 215, https://arxiv.org/abs/2112.13266 (background citation, not a claimed source of this exact formal theorem).

import Mathlib
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_65.hex_63.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VII18RationalClass
import Definitions.hex_25.hex_1d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_BVP
import Definitions.hex_a1.hex_8b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Background
import Definitions.hex_57.hex_6d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Linearize
import Definitions.hex_da.hex_7f.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Fixed
import Definitions.hex_ab.hex_b9.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Ops
import Definitions.hex_a8.hex_44.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Picard
import Definitions.hex_37.hex_74.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Sum
open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff Interval Topology
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08
set_option maxHeartbeats 2000000
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Radial
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII04

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08.hasDerivAt_T {hg : ℝ → ℝ} (hh : ContinuousOn hg (Ici 3)) {R : ℝ} (hR : 3 < R) :
    HasDerivAt (T hg) (R / (R - 1) * segV hg R) R := by sorry
