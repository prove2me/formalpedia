-- Prove2me | Theorems.hex_2c.hex_10.Thm_FermiLindbladLearn_proposition_F_1
-- name    : FermiLindbladLearn.proposition_F_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:29.860788+00:00
-- url     : https://prove2.me/theorems/2c1012b4-1dc1-503b-b672-6a3ef3eee7b6
-- title:
--   Proposition F.1 — dressed preparations $\rho^\pm_D$ and measurements of $J_\eta(\Gamma_C)$ from local Gaussian control
-- statement:
--   For every $(C,D)$ with $|\mathrm{supp}_f(C,D)|\le k$, local fermionic Gaussian access on $S'=\mathrm{supp}_f(C,D)\cup\{x_{\mathrm{mark}}\}$ (Gaussian unitaries on $S'$, occupation states with chosen classical probabilities, occupation-parity measurements; all other modes maximally mixed) allows (i) preparation of $\rho^\pm_D=(1\pm J_\eta(\Gamma_D))/d_{\mathrm{ext}}$ (41) for $D\ne\emptyset$, as $U\sigma U^\dagger$ for a Gaussian unitary $U$ on $S'$ and an occupation-string state $\sigma$ on $S'$; and (ii) measurement of $J_\eta(\Gamma_C)$, which equals $\pm U'(\prod_{j\in Q}Z_j)U'^\dagger$ for a Gaussian unitary $U'$ on $S'$ and a set $Q\subseteq S'$ of occupation parities. For $D=\emptyset$ the maximally mixed input is used.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: local fermionic Gaussian access allows preparation of $\rho^\pm_D$ and measurement of $J_\eta(\Gamma_C)$ → the operator identities $\rho^\pm_D=U\sigma U^\dagger$ (Gaussian $U$ on $S'$, occupation-string state $\sigma$) and $J_\eta(\Gamma_C)=\pm U'(\prod_{j\in Q}Z_j)U'^\dagger$; reason: these identities are exactly what the access realizes (prepare $\sigma$, apply $U$; apply $U'^\dagger$, measure the commuting parities and multiply)
--   - encoding: $D=\emptyset$: use the maximally mixed input → no claim for $D=\emptyset$; reason: a protocol instruction, not an assertion
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition F.1, p. 46

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Proposition F.1 (Dressed preparations and measurements from Gaussian control),
arXiv:2610.00448v1, p. 46. For every `(C, D)` with `|supp_f(C, D)| ≤ k`, local fermionic Gaussian
access on `S' = supp_f(C, D) ∪ {x_mark}` (Gaussian unitaries on `S'`, occupation states with
chosen classical probabilities, occupation-parity measurements; all other modes maximally mixed)
allows (i) preparation of `ρ^±_D = (1 ± J_η(Γ_D))/d_ext` (41) for `D ≠ ∅`: `ρ^±_D = U σ U†` for a
Gaussian unitary `U` on `S'` and an occupation-string state `σ` on `S'` (maximally mixed
elsewhere); and (ii) measurement of `J_η(Γ_C)`: `J_η(Γ_C) = ±U' (∏_{j∈Q} Z_j) U'†` for a Gaussian
unitary `U'` on `S'` and a set `Q ⊆ S'` of occupation parities. (For `D = ∅` the protocol uses the
maximally mixed input.) -/
theorem proposition_F_1 {m k : ℕ} (C D : Lab m) (hCD : (suppF2 C D).card ≤ k) :
    (D ≠ ∅ → ∀ pos : Bool, ∃ U : MOp (m + 1),
      IsGaussianOn ((suppF2 C D).map Fin.castSuccEmb ∪ {Fin.last m}) U ∧
      ∃ p : (((suppF2 C D).map Fin.castSuccEmb ∪ {Fin.last m} : Finset (Fin (m + 1))) → Bool) → ℝ,
        (∀ ν, 0 ≤ p ν) ∧ ∑ ν, p ν = 1 ∧
        rhoPM pos D = U * occState ((suppF2 C D).map Fin.castSuccEmb ∪ {Fin.last m}) p * Uᴴ) ∧
    ∃ U : MOp (m + 1), IsGaussianOn ((suppF2 C D).map Fin.castSuccEmb ∪ {Fin.last m}) U ∧
      ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      ∃ Q ⊆ ((suppF2 C D).map Fin.castSuccEmb ∪ {Fin.last m}),
        Jeta C = σ • (U * (Q.toList.map (Zop (m + 1))).prod * Uᴴ) := by sorry

end FermiLindbladLearn
