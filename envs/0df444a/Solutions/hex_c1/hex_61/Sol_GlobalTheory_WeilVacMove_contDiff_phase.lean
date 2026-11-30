-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.contDiff_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:00:44.773358+00:00
-- url     : https://prove2.me/submissions/e0cfdb53-4608-44db-9710-77a2c1924511

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_WeilVacMove_contDiff_additive
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_FockCompare_Chart_continuous_iota


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (h : Chart θ σ) {lam : AF D.host.F →+ ℂ} (hl : Continuous lam) (v : WO S T) :
    ContDiff ℝ ∞ fun x => phase lam S T v (iotaW σ T S x) :=
  contDiff_additive ((phase lam S T v).comp (iotaW σ T S))
    (hl.comp (continuous_symplOH S T (h.continuous_iota T S) continuous_const))
end GlobalTheory.WeilVacMove
