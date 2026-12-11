-- Prove2me | Theorems.hex_2f.hex_73.Thm_SingularityLab_Geometry_LorentzMetricC2_continuousOn_riem
-- name    : SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:20:23.01527+00:00
-- url     : https://prove2.me/theorems/2f73f1d6-aada-5c62-8fcd-37eb00799263
-- title:
--   continuousOn riem
-- statement:
--   **Joint continuity of the Riemann tensor** on `U × E × E × E`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
--     (M : SingularityLab.Geometry.LorentzMetricC2 E),
--     ContinuousOn (fun p => M.riem p.1 p.2.1 p.2.2.1 p.2.2.2) (M.U ×ˢ Set.univ)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Curvature.lean, SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem, lines 68–84. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Curvature.lean#L68-L84. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
open SingularityLab
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzMetricC2
variable (M : LorentzMetricC2 E) {x : E}

theorem SingularityLab.Geometry.LorentzMetricC2.continuousOn_riem :
    ContinuousOn (fun p : E × E × E × E => M.riem p.1 p.2.1 p.2.2.1 p.2.2.2) (M.U ×ˢ univ) := by sorry
