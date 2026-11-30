-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.constantCoeff_linAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:34:04.622177+00:00
-- url     : https://prove2.me/submissions/5f996121-b876-431c-ac77-d3e99f113c89

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_79.hex_96.Thm_GlobalTheory_Proof_DirectionalDerivative_linAt_const
import Theorems.hex_4e.hex_d8.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_const_subst0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable {p : ℕ} [Fact p.Prime] {σ κ : Type}
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution [Fintype σ] [Fintype κ] (c : σ → κ → ℂ_[p]) (G : MvPowerSeries σ ℂ_[p]) :
    constantCoeff (linAt c G) = constantCoeff G :=
  ModuliIntegralCharts.H1.ExpTieAlg.const_subst0 (linAt_const c) G
end GlobalTheory.Proof.DirectionalDerivative
