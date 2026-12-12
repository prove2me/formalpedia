-- Prove2me | Theorems.hex_0f.hex_cc.Thm_QAlgorithms_OptimalQLSPPaper_block_inversion
-- name    : QAlgorithms.OptimalQLSPPaper.block_inversion
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:07.942126+00:00
-- url     : https://prove2.me/theorems/0fcc9eca-4519-5789-bf5b-c08923138b11
-- title:
--   Block-encoding inversion [GSLW19, Thm. 41 / Cor. 69] (cited)
-- statement:
--   From an exact block encoding of an invertible $M$ with $\|M^{-1}\|\le B$, a fixed circuit with $O(B\log(2/\delta))$ queries gives a $(1,\delta)$ block encoding of $\tfrac{3}{4B}M^{-1}$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, §4, proof of Lemma 14.
--
--   **Differences from the source.** Cited result. The sharp $O(B\log(1/\delta))$ count matters: Lemma 14 uses $B=\Theta(\sqrt s)$, so an extra $\log B$ factor would break Theorem 2 and Corollary 3.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem block_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ (a n : ℕ) (B delta : ℝ), 1 ≤ B → 0 < delta → delta < 1 / 2 →
      ∃ (a' : ℕ) (c : FiniteOracleCircuit (BlockSlot a n) (fun _ => true) (Qubits a' × Fin n)),
        (c.queryCount 0 : ℝ) ≤ C * B * Real.log (2 / delta) ∧
        ∀ (M : Matrix (Fin n) (Fin n) ℂ)
          (O : (k : Fin 1) → Matrix (BlockSlot a n k) (BlockSlot a n k) ℂ),
          IsUnit M → specNorm M⁻¹ ≤ B → IsBlockEncoding (zeroAnc a) (O 0) 1 0 M →
          IsBlockEncoding (zeroAnc a') (c.unitary O) 1 delta (((3 / (4 * B) : ℝ) : ℂ) • M⁻¹) := by
  sorry

end QAlgorithms.OptimalQLSPPaper
