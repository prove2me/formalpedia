-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.covD_pullback
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:20:17.911818+00:00
-- url     : https://prove2.me/submissions/38d85211-ea34-4d84-a85d-4f17ec14feed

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

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}



namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}









/-- **Covariant derivatives along curves correspond**: `D_t(Dφ W) = Dφ(D'_t W)` along `φ ∘ c`. -/
private theorem __p2m_sourceProof_abad1011361cf98c {c Vf : ℝ → E} {t : ℝ} (hc : c t ∈ C.V) (hcd : DifferentiableAt ℝ c t)
    (hVd : DifferentiableAt ℝ Vf t) :
    M.covD (fun s => C.φ (c s)) (fun s => fderiv ℝ C.φ (c s) (Vf s)) t =
      fderiv ℝ C.φ (c t) (C.pullback.covD c Vf t) := by
  have hφd : DifferentiableAt ℝ C.φ (c t) := (C.contDiffAt_φ hc).differentiableAt (by norm_num)
  have hLd : DifferentiableAt ℝ (fderiv ℝ C.φ) (c t) :=
    (C.contDiffAt_fderiv hc).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun s => C.φ (c s)) (fderiv ℝ C.φ (c t) (deriv c t)) t :=
    hφd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have hL : HasDerivAt (fun s => fderiv ℝ C.φ (c s))
      (fderiv ℝ (fderiv ℝ C.φ) (c t) (deriv c t)) t :=
    hLd.hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
  have h2 := hL.clm_apply hVd.hasDerivAt
  simp only [covD, h1.deriv, h2.deriv, map_add, C.Γ_pullback_apply hc]
  abel











end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.__p2m_sourceProof_abad1011361cf98c) := @SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.__p2m_sourceProof_abad1011361cf98c
