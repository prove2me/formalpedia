-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.inv_corner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:34:07.554312+00:00
-- url     : https://prove2.me/submissions/9a8ae233-3e77-4ce1-8ee5-a623d70395d4

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup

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
theorem _root_.solution (harev : a.rev = a') (ha'rev : a'.rev = a) {X : GL (Fin n) L} (hX : X ∈ GU σ n) :
    ((X⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a' = σ ((X : Matrix (Fin n) (Fin n) L) a a') := by
  rw [(GlobalTheory.LGrp.mem_GU_iff σ n X).1 hX a a', ha'rev, harev]
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
