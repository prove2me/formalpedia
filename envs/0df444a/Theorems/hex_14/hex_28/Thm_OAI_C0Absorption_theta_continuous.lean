-- Prove2me | Theorems.hex_14.hex_28.Thm_OAI_C0Absorption_theta_continuous
-- name    : OAI.C0Absorption.theta_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T22:25:20.296081+00:00
-- url     : https://prove2.me/theorems/1428e849-d8f9-4a98-b7f6-e32f2e6a5d3d
-- title:
--   Continuity of the radial angle weights
-- statement:
--   For a terminal index $J$ and $j\in\mathbb N$, the angle weight $\theta_J(r)_j$ is defined by $\theta_J(r)_j=\sin\alpha_j(\log r)\cos\alpha_{j+1}(\log r)$ for $r>0$, built from piecewise transition angles $\alpha_j$. For $r\le0$ it is the indicator of $j=J$. The weights satisfy $\sum_{j\le J}\theta_J(r)_j^2=1$. For every $J$ and $j$, the function
--   $$
--   r\longmapsto\theta_J(r)_j
--   $$
--   is continuous on $\mathbb R$.
--
--   The two definitions glue because for small radii the angles already sit at their terminal values.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/C0Absorption/Angles.lean#L254-L265

import Mathlib
import Definitions.hex_74.hex_54.Def_C0Absorption
import Definitions.hex_49.hex_bc.Def_OAI_Analysis_C0Absorption_Molecules
import Definitions.hex_ab.hex_b1.Def_OAI_Analysis_C0Absorption_Norm
import Definitions.hex_0d.hex_fd.Def_OAI_Analysis_C0Absorption_Completion
import Definitions.hex_33.hex_13.Def_OAI_Analysis_C0Absorption_Signs
import Definitions.hex_61.hex_56.Def_OAI_Analysis_C0Absorption_Lists
import Definitions.hex_47.hex_a2.Def_OAI_Analysis_C0Absorption_Pairings
import Definitions.hex_86.hex_6d.Def_OAI_Analysis_C0Absorption_Localization
import Definitions.hex_d3.hex_aa.Def_OAI_Analysis_C0Absorption_Coordinates
import Definitions.hex_df.hex_79.Def_OAI_Analysis_C0Absorption_Triangular
import Definitions.hex_64.hex_1f.Def_OAI_Analysis_C0Absorption_Tests
import Definitions.hex_64.hex_71.Def_OAI_Analysis_C0Absorption_Duality
import Definitions.hex_22.hex_51.Def_OAI_Analysis_C0Absorption_Selection
import Definitions.hex_78.hex_64.Def_OAI_Analysis_C0Absorption_Supports
import Definitions.hex_f0.hex_f4.Def_OAI_Analysis_C0Absorption_Operations
import Definitions.hex_72.hex_62.Def_OAI_Analysis_C0Absorption_Detection
import Definitions.hex_15.hex_db.Def_OAI_Analysis_C0Absorption_Grid
import Definitions.hex_62.hex_4a.Def_OAI_Analysis_C0Absorption_Weights
import Definitions.hex_b8.hex_4d.Def_OAI_Analysis_C0Absorption_Angles

open OAI OAI.C0Absorption
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
open NormedSpace
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty

theorem OAI.C0Absorption.theta_continuous (J j : ℕ) : Continuous (fun r => theta J r j) := by sorry
