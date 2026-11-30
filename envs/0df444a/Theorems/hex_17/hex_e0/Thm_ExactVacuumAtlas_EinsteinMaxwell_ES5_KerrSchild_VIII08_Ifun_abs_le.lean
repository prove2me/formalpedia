-- Prove2me | Theorems.hex_17.hex_e0.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Ifun_abs_le
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08.Ifun_abs_le
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-11T13:34:17.315073+00:00
-- url     : https://prove2.me/theorems/17e0b5a2-b8a8-4a94-ab6b-2b454b3d1432
-- title:
--   Supporting lemma: VIII08.Ifun_abs_le
-- statement:
--   Assume q is continuous on U, |q(x)|<=Aq for every x in K, where U=(-1/12,5/12) and K=[0,1/3]. For every R>3, |Ifun(j,q)(R)|<=(3|j|+Aq)*Y(R)*(R-3)/(3*R^2). Aq>=0 is not separately assumed in this theorem.
--
--   Scope: This node asserts exactly its displayed Lean statement with every hypothesis retained. Its role in Atlas VIII does not narrow more general supporting results to the fixed RN anchor. The project does not establish a finite-rotation spacetime, extension of such a spacetime through a horizon, or a normalized physical magnetic moment. Radial endpoint extensions proved in the displayed theorems are retained. No literature priority is claimed.
-- source:
--   Project formalization, frozen source commit 323deba9a80475cfd477eb35bd415aa9d2dc18ff; Atlas/EinsteinMaxwell/ES5/KerrSchild/VIII08/DerivSharp.lean, lines 71-133; SHA-256 b6cbead87b4a9e3bcf8f312fdf714101a1425175a6c9ad383e607dab1994d654. No public repository URL is claimed. Background radial equations: Froeb et al., EPJC 82 (2022) 215, https://arxiv.org/abs/2112.13266 (background citation, not a claimed source of this exact formal theorem).

import Mathlib
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_65.hex_63.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VII18RationalClass
import Definitions.hex_25.hex_1d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_BVP
import Definitions.hex_a1.hex_8b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Background
import Definitions.hex_57.hex_6d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Linearize
import Definitions.hex_0f.hex_9c.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII04_Main
import Definitions.hex_6f.hex_91.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII05_Anchor
import Definitions.hex_cb.hex_8b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Class
import Definitions.hex_cd.hex_99.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Compact
import Definitions.hex_da.hex_7f.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Fixed
import Definitions.hex_de.hex_c1.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Green
import Definitions.hex_78.hex_56.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Growth
import Definitions.hex_06.hex_cd.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_MagClass
import Definitions.hex_ab.hex_b9.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Ops
import Definitions.hex_a8.hex_44.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Picard
import Definitions.hex_37.hex_74.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_VIII08_Sum
open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff Interval
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08
set_option maxHeartbeats 4000000
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Radial
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII04
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII05

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.VIII08.Ifun_abs_le {j Aq : ℝ} {q : ℝ → ℝ} (hq : ContinuousOn q UG)
    (hqb : ∀ x ∈ KG, |q x| ≤ Aq) {R : ℝ} (hR : 3 < R) :
    |Ifun j q R| ≤ (3 * |j| + Aq) * Y R * (R - 3) / (3 * R ^ 2) := by sorry
