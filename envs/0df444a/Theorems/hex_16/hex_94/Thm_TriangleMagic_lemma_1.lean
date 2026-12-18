-- Prove2me | Theorems.hex_16.hex_94.Thm_TriangleMagic_lemma_1
-- name    : TriangleMagic.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:34.976415+00:00
-- url     : https://prove2.me/theorems/169459f0-88ae-5340-b6c5-7589634d7ce3
-- title:
--   Lemma 1: for nearest-neighbour stabilizer states $\psi_1,\psi_2$ and stabilizer $\phi$, $\mathrm{Tr}(\psi_1\phi)/\mathrm{Tr}(\psi_2\phi)\in\{1/2,1,2\}$
-- statement:
--   **Lemma 1.** Let $\psi_1,\psi_2$ be pure stabilizer states with $\mathrm{Tr}(\psi_1\psi_2)=1/2$. Then for every pure stabilizer state $\phi$ with $\mathrm{Tr}(\psi_1\phi)\ne0$ and $\mathrm{Tr}(\psi_2\phi)\ne0$, the ratio $\mathrm{Tr}(\psi_1\phi)/\mathrm{Tr}(\psi_2\phi)$ is one of $1/2,\,1,\,2$.
--
--   Differences from the source:
--   - reading: "for any stabilizer state $\phi$" → for every pure stabilizer state $\phi$ (a unit vector); reason: the proof writes $|\phi\rangle$ in the affine normal form (A2), and for mixed stabilizer states the ratio takes other values
--   - encoding: $n$-qubit states with $n\ge1$ → no restriction on $n$; reason: at $n=0$ every two states have $\mathrm{Tr}(\psi_1\psi_2)=1$, so the hypothesis excludes it and no instance is added
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Lemma 1, p. 9

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 1** (arXiv:2512.16777v2, p. 9). If `ψ₁, ψ₂` are nearest-neighbour stabilizer pure states
(`Tr(ψ₁ψ₂) = 1/2`), then for every stabilizer pure state `ϕ` with both overlaps nonzero the ratio
`Tr(ψ₁ϕ)/Tr(ψ₂ϕ)` is `1/2`, `1` or `2`. -/
theorem lemma_1 {n : ℕ} (ψ₁ ψ₂ φ : Ket n) (h₁ : IsStabilizerState ψ₁)
    (h₂ : IsStabilizerState ψ₂) (hφ : IsStabilizerState φ)
    (h12 : ovl (proj ψ₁) (proj ψ₂) = 1 / 2)
    (h1φ : ovl (proj ψ₁) (proj φ) ≠ 0) (h2φ : ovl (proj ψ₂) (proj φ) ≠ 0) :
    ovl (proj ψ₁) (proj φ) / ovl (proj ψ₂) (proj φ) ∈ ({1 / 2, 1, 2} : Set ℝ) := by sorry

end TriangleMagic
