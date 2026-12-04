-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.corner_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:40.887475+00:00
-- url     : https://prove2.me/submissions/02354c4c-cdc6-4435-bbbd-72338284f535

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
import Theorems.hex_96.hex_c6.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_mul_le_of_mul_self_le
import Theorems.hex_6a.hex_6b.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_InBlock_mul_corner
import Theorems.hex_72.hex_4e.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_mid_eq
import Theorems.hex_9f.hex_33.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_mid_sq_le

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
    (hmrev : m.rev = m) (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {X Y : GL (Fin n) L} (hX : X ∈ GU σ n)
    (hY : Y ∈ GU σ n) (hB : InBlock a a' X) (hBi : InBlock a a' X⁻¹) (hC : InBlock a a' Y) (hCi : InBlock a a' Y⁻¹)
    {e : WithZero (Multiplicative ℤ)} (hx : Valued.v ((X : Matrix (Fin n) (Fin n) L) a a') ≤ e)
    (hy : Valued.v ((Y : Matrix (Fin n) (Fin n) L) a a') ≤ e) :
    Valued.v (((X * Y : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a') ≤ e := by
  rw [InBlock.mul_corner ham hma hB hC, mid_eq hma ha'rev hmrev hY hC]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ hx ?_) hy
  rw [map_mul, Valuation.map_neg, hσv]
  exact mul_le_of_mul_self_le (mid_sq_le ham hma harev ha'rev hmrev hσv hX hB hBi hx)
    (mid_sq_le ham hma harev ha'rev hmrev hσv hY hC hCi hy)
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
