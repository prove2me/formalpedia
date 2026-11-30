-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.isClosed_radQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:53:54.389248+00:00
-- url     : https://prove2.me/submissions/2d736fbe-17d9-47b5-9cfa-99fd2f378534

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_CompanionTheory_LocVan_isClosed_nilrad
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
theorem _root_.solution (hW : W₁ ≤ W₂) :
    IsClosed (((uniRad hW).subgroupOf (flagStab W₁ W₂) : Subgroup (flagStab W₁ W₂)) : Set (flagStab W₁ W₂)) := by
  have h : Continuous fun q : flagStab W₁ W₂ => (q : GL (Fin n) ℂ).val - 1 :=
    (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
  exact (GlobalTheory.CompanionTheory.LocVan.isClosed_nilrad W₁ W₂).preimage h
end GlobalTheory.CompanionTheory.QuotVan
