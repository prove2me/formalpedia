-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.radHomeo_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:52:56.771851+00:00
-- url     : https://prove2.me/submissions/d75a5b22-4407-4c67-b40c-6226d7d27f21

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.CompanionTheory.QuotVan
theorem _root_.solution (hW : W₁ ≤ W₂) (X : nilrad W₁ W₂) :
    (((radHomeo hW X : (uniRad hW).subgroupOf (flagStab W₁ W₂)) : flagStab W₁ W₂) : GL (Fin n) ℂ) = uOf hW X := rfl
end GlobalTheory.CompanionTheory.QuotVan
