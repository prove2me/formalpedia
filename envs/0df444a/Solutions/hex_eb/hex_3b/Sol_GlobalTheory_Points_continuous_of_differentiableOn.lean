-- Prove2me | solution 1 for GlobalTheory.Points.continuous_of_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:55.459128+00:00
-- url     : https://prove2.me/submissions/5b74d834-2592-45dd-93fe-063952dcc87e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_30.hex_5d.Thm_P2M_GlobalTheory_Points_continuous_iff_valAt__7307cf964ae5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.AnForm.R
variable {X : Scheme.{0}}
namespace GlobalTheory.Points
theorem _root_.solution {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → (Sp ℂ ⟶ X)} (H : ∀ (U : X.Opens) (f : Γ(X, U)), IsOpen {b | ⊤ ≤ e b ⁻¹ᵁ U} ∧
      DifferentiableOn ℂ (fun b => valAt' (e b) U f) {b | ⊤ ≤ e b ⁻¹ᵁ U}) : Continuous e :=
  continuous_iff_valAt'.2 fun U => ⟨(H U 0).1, fun f => (H U f).2.continuousOn⟩
end GlobalTheory.Points
