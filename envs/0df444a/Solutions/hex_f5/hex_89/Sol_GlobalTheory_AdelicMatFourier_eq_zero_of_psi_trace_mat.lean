-- Prove2me | solution 1 for GlobalTheory.AdelicMatFourier.eq_zero_of_psi_trace_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:13.860376+00:00
-- url     : https://prove2.me/submissions/23e4df76-fb65-49da-8c3a-eb5246da7de7

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_ef.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFourierEqZero
import Theorems.hex_c4.hex_00.Thm_GlobalTheory_AdelicMatFourier_eq_zero_of_psi_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory BoundedContinuousFunction
open scoped NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdelicMatFourier
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.AdelicMatFourier
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {m n : ℕ} (u : Mx D m n)
    (h : ∀ y : Mx D n m, ψ (Algebra.trace (AF D.host.F) (AE D) (Matrix.trace (y * u))) = 1) : u = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  refine eq_zero_of_psi_trace hψ (u i j) fun w => ?_
  have := h (Matrix.single j i w)
  rwa [Matrix.trace_single_mul, smul_eq_mul] at this
end GlobalTheory.AdelicMatFourier
