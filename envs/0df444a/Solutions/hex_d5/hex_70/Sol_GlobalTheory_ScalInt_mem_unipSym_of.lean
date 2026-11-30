-- Prove2me | solution 1 for GlobalTheory.ScalInt.mem_unipSym_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:17.300967+00:00
-- url     : https://prove2.me/submissions/d1b8adbd-e712-43ed-8b35-053a1bab1a35

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt
namespace GlobalTheory.ScalInt
theorem _root_.solution {k : Type} [CommRing k] {n ρ κ : ℕ} (g : GL (Fin n) k)
    (h1 : ∀ p q : Fin n, q.val < p.val → (g : Matrix (Fin n) (Fin n) k) p q = 0)
    (h2 : ∀ p, (g : Matrix (Fin n) (Fin n) k) p p = 1)
    (h3 : ∀ p q : Fin n, ρ ≤ p.val → p.val < ρ + κ → q.val = ρ + κ → (g : Matrix (Fin n) (Fin n) k) p q = 0) :
    g ∈ unipSym k n ρ κ := ⟨⟨fun p q h => h1 p q h, h2⟩, h3⟩
end GlobalTheory.ScalInt
