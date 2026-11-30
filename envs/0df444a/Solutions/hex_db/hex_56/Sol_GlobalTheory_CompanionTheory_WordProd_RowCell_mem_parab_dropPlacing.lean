-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WordProd.RowCell.mem_parab_dropPlacing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:41.721895+00:00
-- url     : https://prove2.me/submissions/1134d9b7-b42e-4c44-8504-833c38e1d80a

import Mathlib
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClOfSelf
import Definitions.hex_32.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedProductDropZeroFactors
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_3a.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOrderEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M GlobalTheory.CompanionTheory.WordProd
open GlobalTheory.CompanionTheory.FineProd (dropHom)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordProd GlobalTheory.CompanionTheory.WordProd.RowCell
variable {r r' N : ℕ} (d : Fin r → ℕ) (o : Fin r' → Fin r) (ho : StrictMono o)
  (hz : ∀ j, d j ≠ 0 → j ∈ Set.range o)
variable (k : Type) [Field k] (f : (Σ j, Fin (d j)) ≃ Fin N)
namespace GlobalTheory.CompanionTheory.WordProd.RowCell
theorem _root_.solution (g : GL (Fin N) k) :
    g ∈ parab k f ↔ g ∈ parab k (dropPlacing d o ho hz f) := by
  rw [mem_parab_iff, mem_parab_iff]
  constructor
  · intro h a b i j hab
    exact h _ _ i j (ho hab)
  · intro h a b i j hab
    obtain ⟨a, rfl⟩ := hz a (Nat.pos_iff_ne_zero.1 (Fin.pos i))
    obtain ⟨b, rfl⟩ := hz b (Nat.pos_iff_ne_zero.1 (Fin.pos j))
    exact h a b i j (ho.lt_iff_lt.1 hab)
end GlobalTheory.CompanionTheory.WordProd.RowCell
