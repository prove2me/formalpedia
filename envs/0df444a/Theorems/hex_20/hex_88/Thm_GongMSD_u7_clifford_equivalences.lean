-- Prove2me | Theorems.hex_20.hex_88.Thm_GongMSD_u7_clifford_equivalences
-- name    : GongMSD.u7_clifford_equivalences
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:46.177397+00:00
-- url     : https://prove2.me/theorems/20887858-104a-51d1-8d04-dee203bdc520
-- title:
--   Sec. 3.2.5 — Clifford classes of $U_7^\beta$: one class if $3\nmid s$, $\ell_7=s$ and at most three classes if $3\mid s>3$, three classes in $\mathbb F_{64}$ with $T$ counts 13, 15, 17
-- statement:
--   (1) If $s\ge1$ and $3\nmid s$, every $U_7^\beta$, $\beta\ne0$, is Clifford equivalent to $U_7$. (2) If $3\mid s$ and $s>3$, then $\ell_7=s$ and every $U_7^\beta$, $\beta\ne0$, is in exactly the third level. (3) If $3\mid s$ and $s>3$, there are $\beta_1,\beta_2,\beta_3$ such that every $U_7^\beta$, $\beta\ne0$, is Clifford equivalent to one of $U_7^{\beta_j}$. (4) In $\mathbb F_{64}$ with $\alpha^6=\alpha+1$, the gates $U_7^1,U_7^\alpha,U_7^{\alpha^3}$ (Fig. 5 (d1)-(d3)) are pairwise Clifford inequivalent and their minimal ancilla-free $T$ counts are $13,15,17$. All gates are expanded in an arbitrary basis $B$.
--
--   Differences from the source:
--   - reading: classes (d1) $\beta=\alpha^{7i}$, (d2) $\alpha^{1,2,4+7i}$, (d3) $\alpha^{3,5,6+7i}$ → representatives $\beta=1,\alpha,\alpha^3$ for every root $\alpha$ of $X^6+X+1$; reason: the classes are closed under $\alpha^7$-multiples and Frobenius, so any root gives the same classes
--   - reading: "Clifford inequivalent" (Fig. 5 caption) → not Clifford equivalent in the sense of Definition 2.1; reason: stated as printed; the caption's argument (unequal ancilla-free $T$ counts) separates CNOT+S classes, see MODERATION_NOTES
--   - encoding: minimal ancilla-free $T$ count [CH17] → least number of $T$ gates in a $\{\mathrm{CNOT},S,T\}$ circuit on the same qubits equal to the gate; reason: $T^\dagger=S^3T$; the count does not depend on $B$ (basis change is CNOT)
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, U_7^beta Clifford equivalences (Sec. 3.2.5, PDF 22-23), p. 23

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **`U_7^β` Clifford equivalences** (arXiv:2608.09727v1, Sec. 3.2.5, pp. 22-23, Fig. 5). (1) If
`3 ∤ s`, every `U_7^β` (`β ≠ 0`) is Clifford equivalent to `U_7`. (2) If `3 ∣ s` and `s > 3`, then
`ℓ_7 = s` and every `U_7^β`, `β ≠ 0`, is in exactly the third level. (3) If `3 ∣ s`, `s > 3`, there are
at most three Clifford classes among the `U_7^β`, `β ≠ 0`. (4) In `F_64` (`α⁶ = α + 1`) the classes of
`β = 1, α, α³` (Fig. 5 (d1)-(d3)) are pairwise Clifford inequivalent, with minimal ancilla-free
`T` counts `13, 15, 17`. -/
theorem u7_clifford_equivalences :
    (∀ s : ℕ, 1 ≤ s → ¬ 3 ∣ s → ∀ (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) (β : BinField s),
        β ≠ 0 → CliffordEquivalent (u7Gate B β) (u7Gate B 1)) ∧
      (∀ s : ℕ, 3 ∣ s → 3 < s → cosetSize s 7 = s ∧
        ∀ (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) (β : BinField s), β ≠ 0 →
          InExactLevel (u7Gate B β) 3) ∧
      (∀ s : ℕ, 3 ∣ s → 3 < s → ∃ β₁ β₂ β₃ : BinField s,
        ∀ (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) (β : BinField s), β ≠ 0 →
          ∃ j : Fin 3, CliffordEquivalent (u7Gate B β) (u7Gate B (![β₁, β₂, β₃] j))) ∧
      (∀ α : BinField 6, α ^ 6 = α + 1 → ∀ B : Module.Basis (Fin 6) (ZMod 2) (BinField 6),
        ¬ CliffordEquivalent (u7Gate B 1) (u7Gate B α) ∧
        ¬ CliffordEquivalent (u7Gate B 1) (u7Gate B (α ^ 3)) ∧
        ¬ CliffordEquivalent (u7Gate B α) (u7Gate B (α ^ 3)) ∧
        ancillaFreeTCount (u7Gate B 1) = 13 ∧ ancillaFreeTCount (u7Gate B α) = 15 ∧
        ancillaFreeTCount (u7Gate B (α ^ 3)) = 17) := by sorry

end GongMSD
