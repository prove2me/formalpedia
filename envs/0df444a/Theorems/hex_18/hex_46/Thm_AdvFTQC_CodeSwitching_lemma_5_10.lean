-- Prove2me | Theorems.hex_18.hex_46.Thm_AdvFTQC_CodeSwitching_lemma_5_10
-- name    : AdvFTQC.CodeSwitching.lemma_5_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T06:40:02.260877+00:00
-- url     : https://prove2.me/theorems/1846667c-5305-560e-99dd-892372a37c00
-- title:
--   Lemma 5.10 — every CSS encoding map has a unique dual encoding map, and the dual of a product encoding map is a product encoding map
-- statement:
--   1. Let $C$ be a CSS subsystem code with CSS encoding map $\mathrm{Enc}$. Then there is a unique encoding map $\mathrm{Enc}^\perp$ for the dualization $C^\perp=(C_Z,C_X)$ that is dual to $\mathrm{Enc}$ (Definition 5.9).
--   2. Let $C=\bigotimes_{i\in[u]}C^i$ be the subsystem product of CSS non-subsystem codes $C^i$ with CSS encoding maps $\mathrm{Enc}_i$, and let $\mathrm{Enc}$ be a product encoding map (Definitions 3.8, 3.11). Then $C^\perp=\bigotimes_iC^{i\perp}$ is the subsystem product of the dualized codes $C^{i\perp}$ with their dual encoding maps $\mathrm{Enc}_i^\perp$, and $\mathrm{Enc}^\perp$ is a product encoding map.
--
--   **Formalization Note** Part 1 is existence of an encoded code $D'$ with `IsDualEncoding D D'` (on the same logical and gauge registers), plus uniqueness: two such $D'$ are the same encoded code. That is, their lifts agree modulo $C_X\cap C_Z^\perp$. Part 2 is stated for every family of dual encoding maps $\mathrm{Enc}_i^\perp$ and every dual $\mathrm{Enc}^\perp$ of $\mathrm{Enc}$, which by Part 1 are the unique ones. `IsProductEncoding` includes that each $C^{i\perp}$ is a CSS non-subsystem code with CSS encoding map $\mathrm{Enc}_i^\perp$, and that $C^\perp=\bigotimes_iC^{i\perp}$. The index set $[u]$ is any finite type $\iota$.
--
--   Differences from the source:
--   - reading: "an encoding map Enc^⊥ for C^⊥" (Definition 5.9, Lemma 5.10) → a CSS encoding map of C^⊥ (IsCSSEncoding), on the same registers K, K′ as Enc; reason: Definition 3.10 is the paper's only notion of an encoding map, and Lemma 5.11 uses Enc^⊥ in a decorated code, which needs a CSS encoding map; the paper's proof determines Enc^⊥ as a linear map, and the dual is CSS
--   - encoding: uniqueness of Enc^⊥ and "the" dual maps Enc_i^⊥ → any two duals are EncodedCode.Same; Part 2 holds for every choice of duals Enc_i^⊥, Enc^⊥; reason: an encoding map is a coset-valued map, stored through a lift; Same is equality of the coset-valued maps. By Part 1 "every dual" is "the dual"
--   - encoding: index set [u] of the product → any finite type ι; reason: [u] = Fin u is an instance; every finite index set is in bijection with some [u]
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 5.10, p. 55

import Mathlib
import Definitions.hex_27.hex_3d.Def_AdvFTQC_CodeSwitching_DualEncoding

open scoped BigOperators Matrix

namespace AdvFTQC.CodeSwitching

/-- **Lemma 5.10** (arXiv:2608.16857v2, p. 55).
1. Let `C` be a CSS subsystem code with CSS encoding map `Enc`. Then there is an encoding map
   `Enc^⊥` for the dualization `C^⊥ = (C_Z, C_X)` that is dual to `Enc` (Equation (33)), and it is
   unique: any two encoding maps of `C^⊥` dual to `Enc` are equal.
2. If `C = ⊗_{i ∈ [u]} C^i` is the subsystem product of CSS non-subsystem codes `C^i` with CSS
   encoding maps `Enc_i`, and `Enc` is a product encoding map (Definitions 3.8, 3.11), then
   `C^⊥ = ⊗_i C^{i⊥}` is the subsystem product of the dualized codes `C^{i⊥}` with their dual
   encoding maps `Enc_i^⊥`, and `Enc^⊥` is a product encoding map; that is, for all dual encoding
   maps `Enc_i^⊥` of the `Enc_i` and `Enc^⊥` of `Enc`, `Enc^⊥` is a product encoding map of
   `⊗_i C^{i⊥}` with respect to the `Enc_i^⊥` (which includes that each `C^{i⊥}` is a CSS
   non-subsystem code with CSS encoding map `Enc_i^⊥`, and `C^⊥ = ⊗_i C^{i⊥}`). -/
theorem lemma_5_10 {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (∀ {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
        [DecidableEq K'] (D : EncodedCode F V K K'), D.IsCSSEncoding →
        (∃ D' : EncodedCode F V K K', IsDualEncoding D D') ∧
        ∀ D' D'' : EncodedCode F V K K', IsDualEncoding D D' → IsDualEncoding D D'' →
          D'.Same D'') ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ : ι → Type} [∀ i, Fintype (W i)]
        [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)] [∀ i, DecidableEq (Kᵢ i)]
        {K' : Type} [Fintype K'] [DecidableEq K']
        (Ci : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (D : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K'),
        IsProductEncoding Ci D →
        ∀ (Cip : ∀ i, EncodedCode F (W i) (Kᵢ i) Empty) (Dp : EncodedCode F (∀ i, W i) (∀ i, Kᵢ i) K'),
          (∀ i, IsDualEncoding (Ci i) (Cip i)) → IsDualEncoding D Dp → IsProductEncoding Cip Dp) := by sorry

end AdvFTQC.CodeSwitching
