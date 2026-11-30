-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_proof_3f0b2c8a1c20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:22.016344+00:00
-- url     : https://prove2.me/submissions/d0ca64ab-d75a-4f7c-837e-d94883f30bff

import Mathlib
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_81.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegreeIntegral
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_f6.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridge
import Definitions.hex_89.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionDegreeIntegral
import Theorems.hex_f4.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_eq_980c3bbaf3e5
import Theorems.hex_f6.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionDegreeIntegral_mass_potOf_826432eaa4f5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockResolutionDegreeIntegral
theorem _root_.solution (hGG : GenDegGeomDeg.Statement) :
    BlockResolutionDegreeIntegral.Statement := by
  intro D K _ _ ι _ Ω _ _ d A₀ A₁ h0 h1 hs0 hs1 t _
  rw [BlockResolutionDegreeIntegral.mass_eq d (h1.trans h0.symm) hs0 hs1 t]
  exact BlockResolutionDegreeIntegral.mass_potOf hGG d h0 hs0
end BlockResolutionDegreeIntegral
end GroundTheory.Heights₂.Heights.HilbertSamuel
