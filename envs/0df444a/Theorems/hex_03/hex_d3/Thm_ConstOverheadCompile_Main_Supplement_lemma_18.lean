-- Prove2me | Theorems.hex_03.hex_d3.Thm_ConstOverheadCompile_Main_Supplement_lemma_18
-- name    : ConstOverheadCompile.Main.Supplement.lemma_18
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-06T20:40:57.680698+00:00
-- url     : https://prove2.me/theorems/03d3ade5-a7d1-5807-a5f8-3b9937bcf492
-- title:
--   Lemma 18 — reversible linear-size construction of the gap tree
-- statement:
--   Fix the two comparison constants in $M=\Theta(n)$ by bounding both ratios by $\kappa\ge1$. One reversible $\{H,T,\mathrm{CNOT}\}$ circuit per $n,M$ writes $T(k,s,n)$, preserving $k,s$ and returning all temporary scratch wires to zero. Both gate count and the number of fresh wires, including the tree output, are $O_\kappa(n)$. The equality on computational basis inputs extends coherently by linearity. The register allows every $0\le k\le M$, including the range needed by SELECT.
-- source:
--   Zhang, Tan, Kothari, Gosset and Gidney, Quantum circuit compilation with constant overhead, STOC 2027 submission 397. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/397.pdf Appendix C.1, pp. 19–21, Eqs. (76)–(83), especially Eq. (78).

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets

namespace ConstOverheadCompile.Main.Supplement

open QAlgorithms ConstOverheadCompile.Main

open AppendixModels in
theorem lemma_18 :
    ∀ κ : ℕ, 1 ≤ κ → ∃ C : ℕ, ∀ n M : ℕ, 1 ≤ n → 1 ≤ M → n ≤ κ * M → M ≤ κ * n →
      let d := Nat.clog 2 (M + 1)
      ∃ (b : ℕ) (U : Circuit CliffordT (((d + M) + treeWidth M) + b)),
        U.size ≤ C * n ∧ treeWidth M + b ≤ C * n ∧
        ∀ (k : ℕ), k ≤ M → ∀ s : Qubits M,
          let ks := Fin.append (natToBits d k) s
          act U.unitary (inputState (Fin.append ks (fun _ : Fin (treeWidth M) => false)) b) =
            inputState (Fin.append ks (gapTree s k n)) b := by sorry

end ConstOverheadCompile.Main.Supplement
