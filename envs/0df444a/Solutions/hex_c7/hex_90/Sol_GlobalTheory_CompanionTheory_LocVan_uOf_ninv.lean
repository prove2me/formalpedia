-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.uOf_ninv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:03:47.275536+00:00
-- url     : https://prove2.me/submissions/4c9185d9-5f43-4cd6-aca9-02f10e18086c

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan
theorem _root_.solution {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂) (X : nilrad W₁ W₂) :
    uOf (ninv hW X) = (uOf X)⁻¹ := by
  apply Units.ext
  rw [uOf_val, ninv]
  change _ = 1 - X.1 + X.1 * X.1
  noncomm_ring
end GlobalTheory.CompanionTheory.LocVan
