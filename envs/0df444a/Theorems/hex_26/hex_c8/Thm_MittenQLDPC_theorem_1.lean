-- Prove2me | Theorems.hex_26.hex_c8.Thm_MittenQLDPC_theorem_1
-- name    : MittenQLDPC.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:25.538789+00:00
-- url     : https://prove2.me/theorems/26c88b65-5e4b-5e6d-999f-610cd1b590dc
-- title:
--   Theorem 1 — canonical logical basis of mitten codes, $\bar X_g=g\cdot\bar X_e$, $\bar Z_g=\bar Z_e\cdot g$
-- statement:
--   Let $G$ be a finite group and $a_0,a_1,b_0,b_1\in\mathbb F_2[G]$ with $L(a_1)$ and $R(b_1)$ invertible (every mitten code of Definition 4 is such); $A=[a_0\ a_1]$, $B=[b_0\ b_1]$. (a) For every $g\in G$ the equations $L(a_0)1_g+L(a_1)v_g=0$ and $R(b_0)1_g+R(b_1)u_g=0$ (4) have unique solutions $u_g,v_g\in\mathbb F_2^{|G|}$. (b) With them, $\bar X_g=(1_g,u_g,0,0,0)^T$ and $\bar Z_g=(1_g,0,v_g,0,0)^T$ (blocks $D_1,\dots,D_5$ of (2)) (3) form a canonical logical basis of the $k=|G|$ logical qubits of $\mathrm{LP}(A,B)$: $\bar X_g\in\ker H_Z$, $\bar Z_g\in\ker H_X$, $\bar X_g\cdot\bar Z_h=\delta_{g,h}$ (i.e. $[\bar X_g,\bar Z_h]=2\bar X_g\bar Z_h\delta_{g,h}$), with the conclusions of Lemma 1. (c) Each set is a single orbit of the identity representative: $\bar X_g=g\cdot\bar X_e$ (left multiplication by $g$ on every block) and $\bar Z_g=\bar Z_e\cdot g$ (right multiplication by $g$ on every block).
--
--   Differences from the source:
--   - generalization: a mitten code (Definition 4: G non-abelian, canonical form (1), check weight 9, L(a₁), R(b₁) full rank) → any finite group G and any a₀, a₁, b₀, b₁ ∈ F2[G] with L(a₁) and R(b₁) invertible; reason: Theorem 1 is the f_A = f_B = 1 case of Theorem 4 and uses only the full-rank condition; every mitten code is an instance (allowed by the brief)
--   - reading: "has a canonical logical basis" → IsCanonicalLogicalBasis (k = |G| = n − rank H_X − rank H_Z, kernels, pairing) together with IsSingleQubitLogicalBasis (the conclusions of Lemma 1); reason: the paper defines a canonical logical basis by the conditions of Lemma 1 (p. 33) with k the number of logical qubits
--   - encoding: [X̄_g, Z̄_h] = 2 X̄_g Z̄_h δ_{g,h} → binary inner product X̄_g · Z̄_h = δ_{g,h}; reason: the paper's equivalent binary form (p. 32)
--   - encoding: blocks D₁…D₅ of (2); "group action of G on the identity-element representative" → mittenVec d₁ … d₅ (D₁=(0,0), D₂=(0,1), D₃=(1,0), D₄=(1,1), D₅ the second block); qLmul g (b(x) ↦ b(gx) on every block), qRmul g (b(x) ↦ b(xg) on every block); reason: the actions described after Theorem 1 and in Remark 3 (B6)
-- source:
--   arXiv:2607.28795v2, Theorem 1, p. 7

import Mathlib
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 1** (Canonical logical basis for mitten codes, arXiv:2607.28795v2, p. 7), stated for
every finite group `G` and all `a₀, a₁, b₀, b₁ ∈ F₂[G]` with `L(a₁)` and `R(b₁)` invertible (every
mitten code of Definition 4 is such). For `A = [a₀ a₁]`, `B = [b₀ b₁]`:
(a) for every `g ∈ G` the equations `L(a₀) 1_g + L(a₁) v_g = 0` and `R(b₀) 1_g + R(b₁) u_g = 0` (4)
have unique solutions `u_g, v_g ∈ F₂^{|G|}`;
(b) with these solutions, `X̄_g = (1_g, u_g, 0, 0, 0)` and `Z̄_g = (1_g, 0, v_g, 0, 0)` (blocks
`D₁ … D₅` of (2)) (3) form a canonical logical basis of the `k = |G|` logical qubits of `LP(A, B)`:
`X̄_g ∈ ker H_Z`, `Z̄_g ∈ ker H_X`, `X̄_g · Z̄_h = δ_{g,h}` (the binary form of
`[X̄_g, Z̄_h] = 2 X̄_g Z̄_h δ_{g,h}`), with the conclusions of Lemma 1;
(c) each set is a single orbit of the identity-element representative: `X̄_g = g · X̄_e` (left
multiplication by `g` on every block) and `Z̄_g = Z̄_e · g` (right multiplication on every block). -/
theorem theorem_1 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (ha : IsUnit (Lrep a₁)) (hb : IsUnit (Rrep b₁)) :
    (∀ g : G, ∃! v : G → ZMod 2, Lrep a₀ *ᵥ oneAt g + Lrep a₁ *ᵥ v = 0) ∧
    (∀ g : G, ∃! u : G → ZMod 2, Rrep b₀ *ᵥ oneAt g + Rrep b₁ *ᵥ u = 0) ∧
    ∀ u v : G → G → ZMod 2,
      (∀ g, Rrep b₀ *ᵥ oneAt g + Rrep b₁ *ᵥ u g = 0) →
      (∀ g, Lrep a₀ *ᵥ oneAt g + Lrep a₁ *ᵥ v g = 0) →
      IsCanonicalLogicalBasis (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
          (fun g => mittenVec (oneAt g) (u g) 0 0 0) (fun g => mittenVec (oneAt g) 0 (v g) 0 0) ∧
        IsSingleQubitLogicalBasis (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
          (fun g => mittenVec (oneAt g) (u g) 0 0 0) (fun g => mittenVec (oneAt g) 0 (v g) 0 0) ∧
        (∀ g : G, mittenVec (oneAt g) (u g) 0 0 0 = qLmul g (mittenVec (oneAt 1) (u 1) 0 0 0)) ∧
        (∀ g : G, mittenVec (oneAt g) 0 (v g) 0 0 = qRmul g (mittenVec (oneAt 1) 0 (v 1) 0 0)) := by sorry

end MittenQLDPC
