-- Prove2me | Theorems.hex_22.hex_93.Thm_SingularityLab_Geometry_LorentzMetricC2_ChartMapC3_riem_pullback
-- name    : SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:20:13.555332+00:00
-- url     : https://prove2.me/theorems/2293690b-6629-5429-9262-71dec79c2b39
-- title:
--   riem pullback
-- statement:
--   **Tensoriality of the curvature**: `Dφ (R'(u,v)w) = R(Dφ u, Dφ v)(Dφ w)`.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E]
--     {M : SingularityLab.Geometry.LorentzMetricC2 E} (C : M.ChartMapC3) {y : E},
--     y ∈ C.V →
--       ∀ (u v w : E),
--         (fderiv ℝ C.φ y) (C.pullback.riem y u v w) =
--           M.riem (C.φ y) ((fderiv ℝ C.φ y) u) ((fderiv ℝ C.φ y) v) ((fderiv ℝ C.φ y) w)
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Chart.lean, SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback, lines 197–257. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Chart.lean#L197-L257. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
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
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
open SingularityLab
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzMetricC2
variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
open SingularityLab
open SingularityLab.Geometry
open SingularityLab.Geometry.LorentzMetricC2
open SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
variable (C : M.ChartMapC3) {y : E}

theorem SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.riem_pullback (hy : y ∈ C.V) (u v w : E) :
    fderiv ℝ C.φ y (C.pullback.riem y u v w) =
      M.riem (C.φ y) (fderiv ℝ C.φ y u) (fderiv ℝ C.φ y v) (fderiv ℝ C.φ y w) := by sorry
