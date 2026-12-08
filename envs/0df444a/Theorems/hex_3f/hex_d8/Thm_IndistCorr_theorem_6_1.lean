-- Prove2me | Theorems.hex_3f.hex_d8.Thm_IndistCorr_theorem_6_1
-- name    : IndistCorr.theorem_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:22.077218+00:00
-- url     : https://prove2.me/theorems/3fd88413-bd65-5466-a91c-930d68c19068
-- title:
--   Theorem 6.1: PPT bosonic states on $S(\mathbb C^3\otimes\mathbb C^3)$ of rank 3, or rank 4 with diagonal $\langle e_i,e_i|\rho^{-1}|e_j,e_j\rangle$, are separable (corrected: weights $p_i^{-1}$)
-- statement:
--   Let $\rho$ be a bosonic mixed state acting in $S(\mathbb C^3\otimes\mathbb C^3)$, treated as a symmetrized space of Alice and Bob, with a positive partial transpose with respect to Alice. Then
--
--   I. if $r(\rho)=3$, $\rho$ has Slater number $1$ ($\rho\in Sl_1$), i.e. $\rho$ is separable;
--
--   II. if $r(\rho)=4$ and $|e_i,e_i\rangle$, $i=1,\dots,4$ ($e_i\ne0$), are product vectors in the range of $\rho$ with $\langle e_i,e_i|\rho^{-1}|e_j,e_j\rangle=p_i\delta_{ij}$ (inverse taken on the range), then $\rho\in Sl_1$ and
--   $$\rho=\sum_{i=1}^4p_i^{-1}\,|e_i,e_i\rangle\langle e_i,e_i|.$$
--
--   Differences from the source:
--   - correction: In such case ρ = Σᵢ pᵢ|eᵢ,eᵢ⟩⟨eᵢ,eᵢ| → ρ = Σᵢ pᵢ⁻¹|eᵢ,eᵢ⟩⟨eᵢ,eᵢ|; reason: if ρ = Σ qᵢ|xᵢ⟩⟨xᵢ| with linearly independent xᵢ = |eᵢ,eᵢ⟩ spanning the range then ⟨xᵢ|ρ⁻¹|xⱼ⟩ = δᵢⱼ/qᵢ, so qᵢ = 1/pᵢ; the proof's "⟨eᵢ,eᵢ|v⟩ = 1" drops the factor. Counterexample to the printed formula: ρ = ¼(|00⟩⟨00| + |11⟩⟨11| + |22⟩⟨22|) + (1/36)|ff⟩⟨ff|, f = (1,1,1), is PPT of rank 4 with p = (4,4,4,36), and Σ pᵢ|xᵢ⟩⟨xᵢ| has trace 336 ≠ 1 (DISPROOF.md)
--   - reading: "generically there exist exactly 4 product vectors of the form |eᵢ,eᵢ⟩ in the range of ρ" → not part of the Lean statement; clause II is stated for every family of four nonzero eᵢ with |eᵢ,eᵢ⟩ in the range; reason: the genericity notion is never defined (inventory: thm61.II.generic not planned, V2); the sufficiency clause does not use it
--   - reading: "the Slater rank of ρ, Sl(ρ) = 1" → ρ ∈ SlB 3 1 (Slater number 1, Definition 5.1'); reason: for a mixed state Sl(ρ) is the Slater number of Definition 5.1', as the "i.e. ρ is separable" confirms
--   - encoding: ρ⁻¹ "taken on the range" → pinvH ρ: eigenvalues λ ≠ 0 inverted, 0 kept (Moore-Penrose inverse); reason: for vectors in the range it is the inverse of ρ restricted to its range
--   - encoding: bosonic state on S(ℂ³⊗ℂ³), PPT with respect to Alice → density matrix on ℂ³⊗ℂ³ supported on the symmetric subspace; partial transpose on the first factor positive semidefinite; reason: first quantization; same states
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Theorem 6.1, p. 33 (PDF 33)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Theorem 6.1** (arXiv:quant-ph/0203060v1, p. 33; corrected weights in II). Let `ρ` be a bosonic
mixed state on `S(ℂ³⊗ℂ³)` whose partial transpose with respect to Alice is positive.
I. If `r(ρ) = 3`, then `ρ` has Slater number `1` (`ρ ∈ Sl₁`, separable).
II. If `r(ρ) = 4` and `|eᵢ, eᵢ⟩`, `i = 1..4` (`eᵢ ≠ 0`), lie in the range of `ρ` with
`⟨eᵢ,eᵢ|ρ⁻¹|eⱼ,eⱼ⟩ = pᵢ δᵢⱼ` (inverse on the range), then `ρ ∈ Sl₁` and
`ρ = Σᵢ pᵢ⁻¹ |eᵢ,eᵢ⟩⟨eᵢ,eᵢ|` (printed: `Σᵢ pᵢ |eᵢ,eᵢ⟩⟨eᵢ,eᵢ|`). -/
theorem theorem_6_1 (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (hρ : IsBosonicState ρ)
    (hppt : (partialTransposeA ρ).PosSemidef) :
    (ρ.rank = 3 → ρ ∈ SlB 3 1) ∧
      (ρ.rank = 4 → ∀ (e : Fin 4 → Fin 3 → ℂ) (p : Fin 4 → ℝ), (∀ i, e i ≠ 0) →
        (∀ i, prodVec (e i) ∈ rangeOp ρ) →
        (∀ i j, star (prodVec (e i)) ⬝ᵥ (pinvH ρ *ᵥ prodVec (e j)) =
          if i = j then (p i : ℂ) else 0) →
        ρ ∈ SlB 3 1 ∧ ρ = ∑ i, (((p i)⁻¹ : ℝ) : ℂ) • proj (prodVec (e i))) := by sorry

end IndistCorr
