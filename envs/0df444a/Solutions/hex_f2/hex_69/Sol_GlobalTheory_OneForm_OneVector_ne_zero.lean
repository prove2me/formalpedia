-- Prove2me | solution 1 for GlobalTheory.OneForm.OneVector.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:32:41.841303+00:00
-- url     : https://prove2.me/submissions/e6300ed5-755c-46d8-9e51-007bd4abbfb6

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m}
namespace GlobalTheory.OneForm
namespace OneVector
theorem _root_.solution {X : Finset (G → K)} {P : Subgroup G} {ψ : P →* Kˣ} (h : OneVector X P ψ) :
    ∀ χ ∈ X, typeSum P ψ χ ≠ 0 := fun χ hχ => by
  rw [h χ hχ]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
end OneVector
end GlobalTheory.OneForm
