-- Prove2me | solution 1 for CFC.continuous_rpow_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:58:43.732468+00:00
-- url     : https://prove2.me/submissions/a0c0c9ac-7d82-459f-93f3-5c7b23991fc5

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Theorems.hex_1b.hex_7a.Thm_CFC_hasDerivAt_rpow_exponent

set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]
namespace CFC
theorem _root_.solution {a : B ℋ} (ha : IsStrictlyPositive a) :
    Continuous (fun s : ℝ => CFC.rpow a s) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_rpow_exponent ha s).continuousAt
end CFC
