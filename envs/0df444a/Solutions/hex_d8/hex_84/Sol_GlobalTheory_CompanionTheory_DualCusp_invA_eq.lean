-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualCusp.invA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:45.416939+00:00
-- url     : https://prove2.me/submissions/04252f27-6e65-4cfa-bce2-9390ccfd9b7e

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_9c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspFormConjugateInverse
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open PositivityTheory.PRW.GKD GlobalTheory.SmGL GlobalTheory.ThetaPull
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualCusp
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualCusp
theorem _root_.solution (g : GA E a) :
    invA E a g = (PhiU a (Ad E))⁻¹ * thetaGL a (RingHom.id (Ad E)) g * PhiU a (Ad E) := by
  have e : GeneralLinearGroup.map (RingHom.id (Ad E)) g = g := by
    ext i j
    rfl
  change _ = (PhiU a (Ad E))⁻¹ * (PhiU a (Ad E) * invT a (Ad E) (GeneralLinearGroup.map (RingHom.id (Ad E)) g) *
    (PhiU a (Ad E))⁻¹) * PhiU a (Ad E)
  rw [e]
  group
end GlobalTheory.CompanionTheory.DualCusp
