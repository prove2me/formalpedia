-- Prove2me | Theorems.hex_0e.hex_6a.Thm_FermiLindbladLearn_lemma_C_2
-- name    : FermiLindbladLearn.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:59.699655+00:00
-- url     : https://prove2.me/theorems/0e6a09b2-fa7b-5fd2-b30b-0dae7b064a48
-- title:
--   Lemma C.2 — approximate internal-marker correction: defects $\le3\tau$, calibrated error $\le C_k(\varepsilon_L+\bar\alpha e^{-\mu L})$
-- statement:
--   Let $S$ be a nonempty region with $|S|\le k$, $X_1,X_2,X_3\subseteq S^c$ distinct singleton marker modes with marker Majoranas $\eta_i$, and $C,D\subseteq\mathcal M(S)$; $\tau(U,V)=\sum_{e\text{ meets }U\text{ and }V}\ell_e$. Then $|s_{ij}-b_i-b_j|\le3\tau(X_i,X_j)$ for $i\ne j$, and $|\Lambda^{S|i}_{C,D}-\Lambda_{C,D}-1\{\pi(C)=\pi(D)=1\}\delta_{C,D}b_i|\le3\tau(S,X_i)$ for each $i$. Under Definition 6.8 and Assumption C.1, if every internal and calibration derivative is estimated to error at most $\varepsilon_L$, the calibrated derivative (with $\hat b_i$ from (57)–(59)) obeys $|\hat\Lambda^{\mathrm{corr}}_{C,D}-\Lambda_{C,D}|\le C_k(\varepsilon_L+\bar\alpha e^{-\mu L})$ (105).
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - encoding: $b_i=2^{-|Y_i|}\mathrm{tr}_{Y_i}[\eta_i\mathcal K_i^{\langle1\rangle}(\eta_i)]$ → the normalized trace of the full algebra; reason: same value on $Y_i$-supported operators
--   - encoding: every internal and calibration derivative is estimated to error at most $\varepsilon_L$ → estimates of $s_{ij}$ ($i<j$) and of $\Lambda^{S|i}_{C,D}$ within $\varepsilon_L$, $\hat b_i$ by the triplet formulas; reason: the derivatives the calibration uses
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma C.2, p. 38

import Mathlib
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Lemma C.2 (Approximate internal-marker correction), arXiv:2610.00448v1, p. 38. Let `S` be a
nonempty region with `|S| ≤ k`, `X₁, X₂, X₃ ⊆ Sᶜ` distinct singleton marker modes carrying the
marker Majoranas `η_i = γ_{a_i}`, and `C, D ⊆ ℳ(S)`; `τ(U,V) = Σ_{e meets U and V} ℓ_e`. Then
(i) `|s_ij − b_i − b_j| ≤ 3τ(X_i, X_j)` for `i ≠ j`; (ii)
`|Λ^{S|i}_{C,D} − Λ_{C,D} − 1{π(C)=π(D)=1} δ_{C,D} b_i| ≤ 3τ(S, X_i)` for each `i`; (iii) under
Definition 6.8 and Assumption C.1 (marker scale `L`), if every internal and calibration derivative
is estimated to error at most `ε_L`, the calibrated derivative (62), with `b̂_i` from the triplet
formulas (57)–(59), obeys `|Λ̂^{corr}_{C,D} − Λ_{C,D}| ≤ C_k(ε_L + ᾱ e^{−μL})` (105). -/
theorem lemma_C_2 (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (D : Decomp m), IsWitness k D → ∀ (S : Finset (Fin m)) (a : Fin 3 → Fin (2 * m)),
      S.Nonempty → S.card ≤ k → Function.Injective (fun i => modeOf (a i)) →
      (∀ i, modeOf (a i) ∉ S) →
      (∀ i j : Fin 3, i ≠ j →
        ‖sPair (gen D) (a i) (a j) - bMarker D (a i) - bMarker D (a j)‖ ≤
          3 * tauStr D {modeOf (a i)} {modeOf (a j)}) ∧
      ∀ i : Fin 3, ∀ C ⊆ Mset S, ∀ D' ⊆ Mset S,
        ‖LamInt (gen D) (a i) C D' - Lam (gen D) C D' - oddDiag C D' * bMarker D (a i)‖ ≤
          3 * tauStr D S {modeOf (a i)}) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (G : SimpleGraph (Fin m)) (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (X : Finset (Fin m) → Fin 3 → Fin m) (K : ℕ) (col : Finset (Fin m) → Fin K),
      AssumptionC1 G k R L X K col →
      ∀ (S : Finset (Fin m)), IsRegion G k R S → ∀ a : Fin 3 → Fin (2 * m),
      (∀ i, modeOf (a i) = X S i) →
      ∀ (D : Decomp m), IsWitness k D → ∀ abar μ : ℝ, 0 < abar → 0 < μ → ExpTail G D abar μ →
      ∀ (εL : ℝ) (sh : Fin 3 → Fin 3 → ℂ) (Λh : Fin 3 → Lab m → Lab m → ℂ),
        (∀ i j : Fin 3, i < j → ‖sh i j - sPair (gen D) (a i) (a j)‖ ≤ εL) →
        ∀ i : Fin 3, ∀ C' ⊆ Mset S, ∀ D' ⊆ Mset S,
          ‖Λh i C' D' - LamInt (gen D) (a i) C' D'‖ ≤ εL →
          ‖Λh i C' D' - oddDiag C' D' * tripletB sh i - Lam (gen D) C' D'‖ ≤
            C * (εL + abar * Real.exp (-μ * L)) := by sorry

end FermiLindbladLearn
