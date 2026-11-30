-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Dblock.AmiExact.tensor_punit_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:01:15.470076+00:00
-- url     : https://prove2.me/submissions/b216fd5e-a77f-46f9-8ce2-0e9fe116623f

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftCommLTensorNatural
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProductStatement
import Definitions.hex_4a.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorPunitEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.AmiExact
namespace GlobalTheory.CompanionTheory.Dblock.AmiExact
theorem _root_.solution {A C : Type} [CommRing A] [AddCommGroup C] [Module A C]
    (w : C ⊗[A] PUnit) : w = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rfl
  | tmul c u => rw [Subsingleton.elim u 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]
end GlobalTheory.CompanionTheory.Dblock.AmiExact
