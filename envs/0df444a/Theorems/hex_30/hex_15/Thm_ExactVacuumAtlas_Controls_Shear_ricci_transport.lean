-- Prove2me | Theorems.hex_30.hex_15.Thm_ExactVacuumAtlas_Controls_Shear_ricci_transport
-- name    : ExactVacuumAtlas.Controls.Shear.ricci_transport
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-15T21:11:55.419075+00:00
-- url     : https://prove2.me/theorems/30150d22-4796-4fce-9de4-9e10b87a1bdc
-- title:
--   The same sixteen components from the transformation law
-- statement:
--   For every real λ, x ∈ domEF and b, d: Ric(gCtl λ, giCtl λ)_{bd}(x) = ctlR λ b d x (the statement wrapped by control_transport; identical to ricci_direct).
-- source:
--   He Wang, Exact Vacuum Atlas II, local source snapshot (public Git repository not yet available), commit 11fb317259353b71a41d6daed466c495cffd7db4; Atlas/Controls/Shear.lean#L178-L190; SHA-256 219b8cea95eaf75ce7002541a89f6bcd6bdaeacb3ba69ac402eaacd84c242ddc. Mathematical background: See mission/PHYSICS_BOUNDARY.md §A-F for registered definitions and literature references (Wald, Müller-Grave arXiv:0904.4184, Visser arXiv:0706.0622, Martel-Poisson gr-qc/0001069).

import Mathlib
import Definitions.hex_15.hex_f4.Def_Atlas_Controls_CylinderTables
import Definitions.hex_46.hex_94.Def_Atlas_Controls_Shear
import Definitions.hex_c9.hex_d5.Def_Atlas_Controls_ShearTables
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_a8.hex_1f.Def_Atlas_Core_Relation
import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Definitions.hex_bf.hex_a9.Def_Atlas_Schwarzschild_Domain
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_15.hex_4c.Def_Atlas_Transport_Curvature
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
open Real
open scoped ContDiff
open Matrix
open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild
open ExactVacuumAtlas
open ExactVacuumAtlas.Controls
open ExactVacuumAtlas.Controls.Shear
set_option maxHeartbeats 4000000
variable (lam : ℝ)

theorem ExactVacuumAtlas.Controls.Shear.ricci_transport {x : Pt 4} (hx : x ∈ domEF) (b d : Fin 4) :
    ricciOf (gCtl lam) (giCtl lam) b d x = ctlR lam b d x := by sorry
