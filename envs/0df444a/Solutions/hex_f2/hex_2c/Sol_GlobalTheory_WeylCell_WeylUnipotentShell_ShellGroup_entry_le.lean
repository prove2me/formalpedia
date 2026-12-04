-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:42.696693+00:00
-- url     : https://prove2.me/submissions/cc0ff719-8cdd-4522-9eb3-309474ad15ce

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
import Theorems.hex_80.hex_d4.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_le_max_one_of_mul_self_le
import Theorems.hex_5d.hex_f7.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_InBlock_entry
import Theorems.hex_72.hex_4e.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_mid_eq
import Theorems.hex_9f.hex_33.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_mid_sq_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {a m a' : Fin n} {σ : L →+* L}
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
theorem _root_.solution (ham : m.val = a.val + 1) (hma : a'.val = m.val + 1) (harev : a.rev = a') (ha'rev : a'.rev = a)
    (hmrev : m.rev = m) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {X : GL (Fin n) L} (hX : X ∈ GU σ n)
    (hB : InBlock a a' X) (hBi : InBlock a a' X⁻¹) {e : WithZero (Multiplicative ℤ)}
    (hc : Valued.v ((X : Matrix (Fin n) (Fin n) L) a a') ≤ e) (i j : Fin n) :
    Valued.v ((X : Matrix (Fin n) (Fin n) L) i j) ≤ max 1 e := by
  have hb := le_max_one_of_mul_self_le (mid_sq_le ham hma harev ha'rev hmrev hσv hX hB hBi hc)
  rcases InBlock.entry ham hma hB i j with h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h, map_one]; exact le_max_left _ _
  · rw [h, map_zero]; exact zero_le'
  · exact hb
  · exact hc.trans (le_max_right _ _)
  · rw [mid_eq hma ha'rev hmrev hX hB, Valuation.map_neg, hσv]; exact hb
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
