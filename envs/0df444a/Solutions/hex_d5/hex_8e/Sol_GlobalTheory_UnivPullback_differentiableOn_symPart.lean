-- Prove2me | solution 1 for GlobalTheory.UnivPullback.differentiableOn_symPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:32:30.446747+00:00
-- url     : https://prove2.me/submissions/c8aeddc0-1a01-4dc7-b016-7f4275cf11e2

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidityStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatStatement
import Definitions.hex_ca.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlatStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_b7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChern
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff Real
open GlobalTheory GlobalTheory.UnivPullback
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.UnivPullback
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) : DifferentiableOn ℂ (fun x => symPart (τ x)) B := by
  have h1 : DifferentiableOn ℂ (fun x => fun i j => τ x i j) B :=
    differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => hτ.2.1 i j
  exact ((symPartCLM g).differentiable.comp_differentiableOn h1).congr fun _ _ => rfl
end GlobalTheory.UnivPullback
