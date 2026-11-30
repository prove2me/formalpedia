-- Prove2me | solution 1 for GlobalTheory.KZ.ES.RootGal.mem_rootSet_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:49:43.104796+00:00
-- url     : https://prove2.me/submissions/130e3349-af82-4c1a-b116-ceafcd02d0bc

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_73.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPow
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.RootGal
namespace GlobalTheory.KZ.ES.RootGal
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] {p : Polynomial F} (hp : p ≠ 0) (y : E) :
    y ∈ p.rootSet E ↔ Polynomial.aeval y p = 0 := Polynomial.mem_rootSet_of_ne hp
end GlobalTheory.KZ.ES.RootGal
