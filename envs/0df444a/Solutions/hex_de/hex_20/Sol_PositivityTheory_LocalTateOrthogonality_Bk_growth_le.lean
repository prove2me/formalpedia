-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.growth_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:13:33.315206+00:00
-- url     : https://prove2.me/submissions/6609f6c3-58a4-4ce2-b1c2-6dc2e67784a5

import Mathlib
import Definitions.hex_f6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2OfFiniteDuality
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_d6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ActQIsLocallyConstant
import Definitions.hex_66.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsTorRange
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_H2LineOfTateH2AndCoboundaries
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_T2SpaceOfLatticeNhdsBasis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Definitions.hex_1f.hex_95.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsDivClass
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB
import Definitions.hex_07.hex_a5.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkMain
import Theorems.hex_56.hex_a0.Thm_PositivityTheory_LocalTateOrthogonality_Bk_le_of_growth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution {q a h h' n m C C' : ℕ} (hq : 2 ≤ q)
    (H : ∀ r : ℕ, ∃ x x' y : ℕ, x ≤ C * q ^ (r * h) ∧ x' ≤ C' * q ^ (r * h') ∧ q ^ (r * a) ≤ y ∧
      y = x * x' * q ^ (r * n * m)) : a ≤ h + h' + n * m := by
  refine le_of_growth (C := C * C') hq fun r => ?_
  obtain ⟨x, x', y, hx, hx', hy, e⟩ := H r
  rw [Nat.mul_assoc r] at e
  calc q ^ (r * a) ≤ y := hy
    _ = x * x' * q ^ (r * (n * m)) := e
    _ ≤ (C * q ^ (r * h)) * (C' * q ^ (r * h')) * q ^ (r * (n * m)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hx')
    _ = C * C' * q ^ (r * (h + h' + n * m)) := by
        rw [Nat.mul_add, Nat.mul_add, pow_add, pow_add]; ring
end PositivityTheory.LocalTateOrthogonality.Bk
