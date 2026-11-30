-- Prove2me | solution 1 for PoleLengthBounds.phi_toWK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:54:30.29462+00:00
-- url     : https://prove2.me/submissions/69121d1b-0579-4cfd-9d43-4af93dbd413c

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_d9.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_LenPiU
import Definitions.hex_c0.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_FkFilt
import Definitions.hex_e8.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGenerators
import Definitions.hex_bc.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanLeBound
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_97.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseMemHK
import Theorems.hex_b1.hex_0d.Thm_PoleLengthBounds_phi_tau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
  (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
namespace PoleLengthBounds
theorem _root_.solution (hHS : HasseSmul) (hHV : HasseVan) (T k : ℕ) (hk : k < a0 D j T) (x : ↥(HK X la G.w wF))
    (hx : x ∈ JK G la k) (hy : toWK X la G.w wF (a0 D j T) x ∈ Fk G la T k) :
    phi G la hHS hHV T k ⟨_, hy⟩ = vals G la k x :=
  phi_tau G la hHS hHV T k hk ⟨x, hx⟩
end PoleLengthBounds
