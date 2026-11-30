-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRedFactor.unitary_mul_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:54:29.939555+00:00
-- url     : https://prove2.me/submissions/38c78500-23ef-4f9d-a8e5-2cf486ca7e0d

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LinRedFactor
theorem _root_.solution {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hU
end GlobalTheory.CompanionTheory.LinRedFactor
