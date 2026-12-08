-- Prove2me | Theorems.hex_43.hex_8b.Thm_NLTMGauged_corollary_18
-- name    : NLTMGauged.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:14.677804+00:00
-- url     : https://prove2.me/theorems/438bc9ff-d441-59c1-bf67-ced41fc975bb
-- title:
--   Corollary 18 — binary NLTM: the ternary quantum Tanner codes of [GK24] meet Theorem 15's hypotheses, giving commuting-projector H_N for all large N with Ω(ln N) binary magic depth
-- statement:
--   (a) The ternary quantum Tanner codes [GK24] specified in Appendix C.2 satisfy the hypotheses of Theorem 15. Precisely: there are $\rho_{\mathrm{in}}>0$ and $h_0$ such that for every $h\ge h_0$, with $Q=2^h$, $r=Q+1$, $a=\lfloor r/4\rfloor$, (i) there exist local codes $C_A,C_B\subseteq\mathbb F_3^r$ of dimensions $a$ and $r-a$ such that $(C_A,C_B)$ and $(C_A^\perp,C_B^\perp)$ are $\rho_{\mathrm{in}}$-product-expanding; (ii) there exist, for every $j\ge1$, a group $G_j$ of order $Q^{2j}(Q^{4j}-1)$ and an inverse-closed generating set $S_j$ of $r$ elements whose Cayley graph is Ramanujan; and (iii) for every such choice of $C_A,C_B$ and $(G_j,S_j)_{j\ge1}$, with $A_j=B_j=S_j$, every choice of a basis of $C_A\otimes C_B$ at each vertex of $V_{00}\sqcup V_{11}$ and of $C_A^\perp\otimes C_B^\perp$ at each vertex of $V_{01}\sqcup V_{10}$, and every enumeration of qutrits and checks, the quantum Tanner check matrices $H_X^{(j)},H_Z^{(j)}$ on $n_j=|G_j|r^2$ qutrits form, for every $j\ge1$, a ternary CSS code whose check list (rows of $H_X$ as $X$-checks, rows of $H_Z$ as $Z$-checks) generates the stabilizer group of an $[[n_j,k_j]]$ code with $k_j\ge1$, every check has weight $\le r^2$ and every qutrit lies in $\le 4a(r-a)$ checks, and $B_{n_j}\ge\beta_0n_j$ for some $\beta_0>0$ and all large $j$. (b) Consequently, there exist a fixed constant $\varepsilon>0$ and a family of Hamiltonians $\{H_N\}$ of bounded degree and locality, defined for all sufficiently large $N$, such that each $H_N$ acts on $N$ qubits, consists of $\Theta(N)$ commuting projectors of norm one, and has zero ground energy. Every $N$-qubit state $\rho_N$ satisfying $\mathrm{Tr}(H_N\rho_N)\le\varepsilon N$ has binary magic circuit complexity $\Omega(\ln N)$.
--
--   Differences from the source:
--   - generalization: (a) one fixed sufficiently large Q = 2^h with one choice of C_A, C_B, of (G_j, S_j) and of local bases → (a) ∃ ρ_in > 0, h₀ such that for every h ≥ h₀ the specified local codes and Ramanujan Cayley groups exist and every admissible choice of them, of the local bases and of the enumerations gives a family satisfying Theorem 15's hypotheses; reason: the paper's argument (via [GK24] Theorem 13, Corollary 11 and Theorem 18, and Proposition 17) uses only the listed properties of the objects and needs r large, and the paper notes that the basis choice changes syndrome weight by a constant factor; the paper's fixed choice is one instance
--   - generalization: qLDPC with check weight and site degree independent of j → explicit bounds: check weight ≤ r² and site degree ≤ 4a(r − a); reason: these are the bounds the paper states just before Corollary 18 (PDF 31); they imply the qLDPC hypothesis of Theorem 15
--   - encoding: the quantum Tanner construction over F₃ on the square Cayley complex of [GK24] §3.1 → qutrits G_j × Fin r × Fin r (face (g, i, j) = {(g,00), (S_i g,01), (g S_j,10), (S_i g S_j,11)}, local coordinate (i, j) at each vertex), C_A ⊗ C_B as the r × r matrices with columns in C_A and rows in C_B, S_j as an injective family Fin r → G_j, and arbitrary bijections onto Fin n_j, Fin m_X, Fin m_Z; reason: [GK24] §3.1 identifies Q(v) with the A × B grid; tensor product of subspaces equals this matrix space; the properties are invariant under relabelling
--   - encoding: Ramanujan (λ(Γ) ≤ 2√(r − 1), [GK24] Definition 12) → Σ_g (Σ_i f(S_i g))² ≤ 4(r − 1) Σ_g f(g)² for every f : G → ℝ with Σ_g f(g) = 0; reason: the adjacency operator of an inverse-closed Cayley graph is symmetric, so this is the bound on every eigenvalue orthogonal to the constants
--   - encoding: ρ-product-expanding → [GK24] Definition 8 with F_q = F₃ and n = r: every x ∈ C₁ ⊗ F₃^r + F₃^r ⊗ C₂ is x = c + r' with |x| ≥ ρ r (|c|_col + |r'|_row); reason: the definition the paper cites
--   - encoding: unbounded block length; all sufficiently large n → index j ≥ 1 with n_j = |G_j| r² (which grows without bound with j); all j ≥ j₀; reason: the family is indexed by j in (148)
--   - encoding: Ω(ln N) → ∃ C > 0, N₂ with every preparation at dmax = 2 of depth ≥ C ln N for N ≥ N₂ (MagicDepthGE); reason: definition of Ω with existential constants
--   - encoding: defined for all sufficiently large N → ∃ N₁, the properties hold for every N ≥ N₁ (every N, not only Tanner sizes); reason: the paper's wording
--   - encoding: commuting projectors of norm one; zero ground energy → nonzero pairwise commuting orthogonal projectors; ker H_N ≠ 0; reason: norm one = nonzero; the terms are positive semidefinite
--   - encoding: m = Θ(N); bounded locality (and degree) → ∃ 0 < c₁ ≤ c₂ with c₁N ≤ m_N ≤ c₂N; ∃ ℓ (g) with every term supported on ≤ ℓ qubits (every qubit in ≤ g term supports); reason: the standard meaning of the asymptotic notation, uniform over the family
--   - encoding: n-qubit state ρ and Tr(Hρ) → density matrix on (Fin n → Fin 2) and Re Tr(Hρ); reason: Tr(Hρ) is real for Hermitian H and a state ρ
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Corollary 18, p. 29

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit
import Definitions.hex_c3.hex_43.Def_NLTMGauged_Soundness
import Definitions.hex_ea.hex_69.Def_NLTMGauged_TernaryCSS
import Definitions.hex_40.hex_30.Def_NLTMGauged_Tanner

open Matrix

namespace NLTMGauged

/-- **Corollary 18** (NLTM from Tanner codes, arXiv:2609.40220v1, p. 29).
(a) The ternary quantum Tanner codes of [GK24] specified in Appendix C.2 satisfy the hypotheses of
Theorem 15. There are `ρ_in > 0` and `h₀` such that for every `h ≥ h₀`, with `Q = 2^h`,
`r = Q + 1` and `a = ⌊r/4⌋`, the following hold.
* There exist local codes `C_A, C_B ⊆ F₃^r` of dimensions `a` and `r − a` with `(C_A, C_B)` and
  `(C_A^⊥, C_B^⊥)` both `ρ_in`-product-expanding.
* There exist, for every `j ≥ 1`, a group `G_j` of order `Q^{2j}(Q^{4j} − 1)` and an
  inverse-closed generating set `S_j` of `r` elements with `Cay(G_j, S_j)` Ramanujan.
* Every such choice of `C_A, C_B` and `(G_j, S_j)_{j ≥ 1}` works. Take `A_j = B_j = S_j`, any basis
  of `C_A ⊗ C_B` at each vertex of `V₀₀ ⊔ V₁₁` and of `C_A^⊥ ⊗ C_B^⊥` at each vertex of
  `V₀₁ ⊔ V₁₀`, and any enumeration of qutrits and checks. Then the quantum Tanner check matrices
  `H_X^{(j)}, H_Z^{(j)}` on `n_j = |G_j| r²` qutrits satisfy the following for every `j ≥ 1`.
  They form a ternary CSS code with `k_j ≥ 1`, the check list (rows of `H_X` as `X`-checks, rows of
  `H_Z` as `Z`-checks) generates the stabilizer group of an `[[n_j, k_j]]` code, every check has
  weight `≤ r²` and every qutrit lies in `≤ 4a(r − a)` checks. Moreover `B_{n_j} ≥ β₀ n_j` for some
  `β₀ > 0` and all large `j`.
(b) Consequently there exist a fixed constant `ε > 0` and a family of Hamiltonians `H_N`, defined
for all sufficiently large `N`, of bounded degree and locality, with the following properties.
Each `H_N` acts on `N` qubits, consists of `Θ(N)` commuting projectors of norm one, and has zero
ground energy (`ker H_N ≠ 0`). Every `N`-qubit state `ρ_N` with `Tr(H_N ρ_N) ≤ εN` has binary magic
circuit complexity `Ω(ln N)`: `C^{(2)}_magic(ρ_N) ≥ C ln N` for a constant `C > 0` and all large
`N`. -/
theorem corollary_18 :
    (∃ ρin : ℝ, 0 < ρin ∧ ∃ h₀ : ℕ, ∀ h r a : ℕ, h₀ ≤ h → r = 2 ^ h + 1 → a = r / 4 →
      (∃ CA CB : Submodule (ZMod 3) (Fin r → ZMod 3),
        Module.finrank (ZMod 3) CA = a ∧ Module.finrank (ZMod 3) CB = r - a ∧
        IsProductExpanding ρin CA CB ∧ IsProductExpanding ρin (orthCode CA) (orthCode CB)) ∧
      (∃ D : ℕ → CayleyData r, ∀ j, 1 ≤ j →
        Fintype.card (D j).G = (2 ^ h) ^ (2 * j) * ((2 ^ h) ^ (4 * j) - 1) ∧
          IsRamanujanCayley (D j).S) ∧
      ∀ (CA CB : Submodule (ZMod 3) (Fin r → ZMod 3)),
        Module.finrank (ZMod 3) CA = a → Module.finrank (ZMod 3) CB = r - a →
        IsProductExpanding ρin CA CB → IsProductExpanding ρin (orthCode CA) (orthCode CB) →
      ∀ D : ℕ → CayleyData r, (∀ j, 1 ≤ j →
        Fintype.card (D j).G = (2 ^ h) ^ (2 * j) * ((2 ^ h) ^ (4 * j) - 1) ∧
          IsRamanujanCayley (D j).S) →
      ∀ (dX dZ : ℕ) (bX : (j : ℕ) → Fin 2 → (D j).G → Fin dX → Fin r → Fin r → ZMod 3)
        (bZ : (j : ℕ) → Fin 2 → (D j).G → Fin dZ → Fin r → Fin r → ZMod 3),
        (∀ j, 1 ≤ j → AdmissibleBases (D j) CA CB (bX j) (bZ j)) →
      ∀ (n mX mZ : ℕ → ℕ) (eN : (j : ℕ) → TannerSite (D j) ≃ Fin (n j))
        (eX : (j : ℕ) → (Fin 2 × (D j).G × Fin dX) ≃ Fin (mX j))
        (eZ : (j : ℕ) → (Fin 2 × (D j).G × Fin dZ) ≃ Fin (mZ j)),
        (∀ j, 1 ≤ j →
          ∃ k : ℕ, IsTernaryCSS (reindex (eX j) (eN j) (tannerHX (D j) (bX j)))
              (reindex (eZ j) (eN j) (tannerHZ (D j) (bZ j))) k ∧ 1 ≤ k ∧
            IsQutritCode (cssChecks (reindex (eX j) (eN j) (tannerHX (D j) (bX j)))
              (reindex (eZ j) (eN j) (tannerHZ (D j) (bZ j)))) k ∧
            CheckWeightLE (cssChecks (reindex (eX j) (eN j) (tannerHX (D j) (bX j)))
              (reindex (eZ j) (eN j) (tannerHZ (D j) (bZ j)))) (r ^ 2) ∧
            CheckIncidenceLE (cssChecks (reindex (eX j) (eN j) (tannerHX (D j) (bX j)))
              (reindex (eZ j) (eN j) (tannerHZ (D j) (bZ j)))) (4 * a * (r - a))) ∧
        ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → 1 ≤ j →
          ENNReal.ofReal (β₀ * n j) ≤
            ((energyBarrier (cssChecks (reindex (eX j) (eN j) (tannerHX (D j) (bX j)))
              (reindex (eZ j) (eN j) (tannerHZ (D j) (bZ j)))) : ℕ∞) : ENNReal)) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∃ (N₁ ℓ g : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∃ (m : ℕ → ℕ) (h : (N : ℕ) → Fin (m N) → QOp (Fin N)),
        (∀ N, N₁ ≤ N →
          (∀ i, IsOrthProj (h N i) ∧ h N i ≠ 0) ∧ (∀ i j, h N i * h N j = h N j * h N i) ∧
          TermsLocal (h N) ℓ ∧ TermsDegree (h N) g ∧
          c₁ * N ≤ m N ∧ (m N : ℝ) ≤ c₂ * N ∧ matKer (hamOf (h N)) ≠ ⊥) ∧
        ∃ C : ℝ, 0 < C ∧ ∃ N₂ : ℕ, ∀ N, N₁ ≤ N → N₂ ≤ N →
          ∀ ρ : QOp (Fin N), IsDensity ρ → (hamOf (h N) * ρ).trace.re ≤ ε * N →
            MagicDepthGE 2 ρ (C * Real.log N)) := by sorry

end NLTMGauged
