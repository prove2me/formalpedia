-- Prove2me | solution 1 for GlobalTheory.T.fourierJacobi_invariant_function_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:31:34.286147+00:00
-- url     : https://prove2.me/submissions/e2e9299e-6a3f-48fa-ae3f-1bcdf8106948

import Mathlib
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiInvariantFunctionIntegrable
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_16.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiInvariantFunctionIntegrableStatement
import Theorems.hex_b3.hex_a5.Thm_GlobalTheory_Unf_jac_absConv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ρ : ℕ) (J : JacLev D ρ) (K : GA D J.W → ℂ), Continuous K → (∀ γ ∈ GQ J.W ⊓ jacGrp J.d, ∀ h, K (γ * h) = K h) → ∀ h, AbsConv J.v0.μ J.v0.𝓕 J.vN.ν J.vN.𝓝 fun h' n => K (n.1 * J.d.emb0 h' * h) := by
  first | exact @GlobalTheory.Unf.jac_absConv | exact GlobalTheory.Unf.jac_absConv | (intros; apply GlobalTheory.Unf.jac_absConv <;> assumption)
end _root_.GlobalTheory.T
