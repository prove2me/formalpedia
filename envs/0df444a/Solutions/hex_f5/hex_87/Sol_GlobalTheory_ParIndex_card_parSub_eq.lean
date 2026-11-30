-- Prove2me | solution 1 for GlobalTheory.ParIndex.card_parSub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:19:06.332411+00:00
-- url     : https://prove2.me/submissions/488a2501-175a-4e4c-a48b-399bc957241f

import Mathlib
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
import Definitions.hex_2d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardBlockUpperTriangularSubgroupOfTopBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [Field κ] {r t : ℕ}
namespace GlobalTheory.ParIndex
theorem _root_.solution (hr : r ≤ r + t) (H : Subgroup (GL (Fin r) κ)) [Finite κ] :
    Nat.card (parSub hr H) = Nat.card H * Nat.card (GL (Fin t) κ) * Nat.card κ ^ (r * t) := by
  rw [Nat.card_congr (parSubEquiv hr H), Nat.card_prod, Nat.card_prod, mul_assoc]
  congr 2
  show Nat.card (Fin r → Fin t → κ) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin r), Nat.card_eq_fintype_card (α := Fin t),
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
end GlobalTheory.ParIndex
