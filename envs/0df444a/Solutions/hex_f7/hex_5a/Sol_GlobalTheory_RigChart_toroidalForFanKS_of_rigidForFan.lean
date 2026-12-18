-- Prove2me | solution 1 for GlobalTheory.RigChart.toroidalForFanKS_of_rigidForFan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:45:02.03167+00:00
-- url     : https://prove2.me/submissions/99c8273a-78dd-4923-899f-09cec46cd67f

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_87.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerIsoSmoothSncToroidalModelStatement
import Definitions.hex_62.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFanKodairaSpencerOfRigidBoundaryCharts
import Theorems.hex_da.hex_a3.Thm_GlobalTheory_T_logKodairaSpencer_iso_smooth_snc_toroidalModel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RigChart
theorem _root_.solution : GlobalTheory.RigChart.RigidForFan → GlobalTheory.Published.ToroidalForFanKS := by
  intro h E _ _ _ H Dw hr φ h₁ h₂ l Xo c
  obtain ⟨Y, BD, d, k, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := h E H Dw hr φ h₁ h₂ l Xo c
  exact ⟨Y, BD, d, k, a₁, a₂, a₃, a₄, a₅, a₆, a₇, GlobalTheory.T.logKodairaSpencer_iso_smooth_snc_toroidalModel E H Dw l Xo c Y hr a₃ a₄ a₈⟩
end GlobalTheory.RigChart
