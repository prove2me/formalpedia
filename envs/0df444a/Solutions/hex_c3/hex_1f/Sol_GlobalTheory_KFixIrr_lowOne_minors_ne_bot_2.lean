-- Prove2me | solution 2 for GlobalTheory.KFixIrr.lowOne_minors_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:14.131882+00:00
-- url     : https://prove2.me/submissions/20f34464-63a5-455f-a3d2-37e0ecb174a7

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Theorems.hex_71.hex_e7.Thm_GlobalTheory_KFixIrr_LowMinor_wit_ne_zero
import Theorems.hex_4f.hex_df.Thm_GlobalTheory_KFixIrr_LowMinor_wit_isHomogeneous
import Theorems.hex_3e.hex_90.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_wit
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne
import Theorems.hex_5b.hex_09.Thm_GlobalTheory_KFixIrr_mem_lowOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
open GlobalTheory GlobalTheory.KFixIrr
namespace GlobalTheory.KFixIrr
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ R → Q ≤ S → 0 < k → 0 < k' →
    x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' →
    GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') ≠ ⊥ := by
  intro P Q R S x k k' h h' _ _ hk hk'
  rw [Submodule.ne_bot_iff]
  refine ⟨LowMinor.wit P Q R S h h' k k', ?_, LowMinor.wit_ne_zero h h' k k'⟩
  rw [mem_lowOne, mem_chiOne]
  exact ⟨fun Z hZ => LowMinor.fockAct1_wit h h' k k' x hk hk' Z hZ,
    (LowMinor.wit_isHomogeneous h h' k k').totalDegree_le⟩
end GlobalTheory.KFixIrr
