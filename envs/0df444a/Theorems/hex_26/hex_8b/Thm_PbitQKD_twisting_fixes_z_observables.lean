-- Prove2me | Theorems.hex_26.hex_8b.Thm_PbitQKD_twisting_fixes_z_observables
-- name    : PbitQKD.twisting_fixes_z_observables
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:27.988577+00:00
-- url     : https://prove2.me/theorems/268b5b4d-7e60-5dc1-8a8c-12d7cd0b34c0
-- title:
--   Sec. II-D — the twisted $\sigma_z\otimes\sigma_z$ observable is untwisted, and the key measurement commutes with $U^{\otimes n}$
-- statement:
--   Let $U=\sum_{ij}|ij\rangle\langle ij|_{AB}\otimes U_{ij}$ be a twisting operator (Eq. (2), each $U_{ij}$ unitary on the shield $A'B'$ of any finite dimension).
--
--   (a) For qubit key registers ($d=2$): $\Gamma_z=U(\sigma_z\otimes\sigma_z\otimes I_{A'B'})U^\dagger=\sigma_z\otimes\sigma_z\otimes I_{A'B'}$.
--
--   (b) For every $d$ and every operator $D$ on $AB$ diagonal in the computational basis: $U(D\otimes I_{A'B'})U^\dagger=D\otimes I_{A'B'}$.
--
--   (c) For every $n$ and every operator $X$ on $n$ sites, the computational-basis measurement $\Delta$ of all key registers $A_kB_k$ commutes with conjugation by $U^{\otimes n}$: $\Delta(U^{\otimes n}XU^{\otimes n\dagger})=U^{\otimes n}\Delta(X)U^{\otimes n\dagger}$. Since $U^\dagger$ is again a twisting operator, the same holds for $U^{\otimes n\dagger}$; the classical postprocessing acts on the outcomes only.
--
--   Differences from the source:
--   - generalization: σz ⊗ σz on qubit key registers (d = 2) → clause (a) for d = 2 as printed, plus clause (b): every AB-diagonal operator D and every key dimension d; reason: σz ⊗ σz is diagonal in the computational basis; (b) specializes to (a)
--   - reading: the computational basis measurement to obtain the sifted raw key and the rest of the classical postprocessing all commute with U^{⊗n†} → Δ(U^{⊗n} X U^{⊗n†}) = U^{⊗n} Δ(X) U^{⊗n†} for every twisting U (so also for U†) and every X, Δ the dephasing of all A_kB_k; reason: the non-selective computational-basis measurement is the dephasing; postprocessing acts on its outcomes only; U† = Σ|ij⟩⟨ij|⊗U_ij† is twisting
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. II-D, twisted σz observable and key measurement (p. 8), p. 8

import Mathlib
import Definitions.hex_67.hex_13.Def_PbitQKD_Twisting
import Definitions.hex_b1.hex_0b.Def_BBPSSW_Distill_pauli

open Matrix
open scoped Kronecker

namespace PbitQKD

/-- **Sec. II-D, twisted `σ_z` observable and key measurement** (Horodecki, Horodecki, Horodecki,
Leung, Oppenheim, arXiv:quant-ph/0608195v4, p. 8). Let `U = Σ_{ij} |ij⟩⟨ij|_{AB} ⊗ U_{ij}` be a twisting
operator (Eq. (2)), with key registers `A, B ≅ ℂ^d` and a shield `A'B'` of any finite dimension.

(a) For `d = 2`: `Γ_z = U (σ_z ⊗ σ_z ⊗ I_{A'B'}) U† = σ_z ⊗ σ_z ⊗ I_{A'B'}`.
(b) More generally, for every `d` and every operator `D` on `AB` that is diagonal in the computational
basis, `U (D ⊗ I_{A'B'}) U† = D ⊗ I_{A'B'}`.
(c) On `n` sites, the computational-basis measurement (dephasing) `Δ` of all key registers `A_k B_k`
commutes with conjugation by `U^{⊗n}`: `Δ(U^{⊗n} X U^{⊗n†}) = U^{⊗n} Δ(X) U^{⊗n†}` for every operator
`X`. -/
theorem twisting_fixes_z_observables {K : Type} [Fintype K] [DecidableEq K] :
    (∀ U : Matrix ((Fin 2 × Fin 2) × K) ((Fin 2 × Fin 2) × K) ℂ, IsTwisting U →
      U * ((BBPSSW.Distill.pauli .z ⊗ₖ BBPSSW.Distill.pauli .z) ⊗ₖ (1 : Matrix K K ℂ)) * Uᴴ =
        (BBPSSW.Distill.pauli .z ⊗ₖ BBPSSW.Distill.pauli .z) ⊗ₖ (1 : Matrix K K ℂ)) ∧
    (∀ (d : ℕ) (U : Matrix ((Fin d × Fin d) × K) ((Fin d × Fin d) × K) ℂ), IsTwisting U →
      (∀ f : Fin d × Fin d → ℂ,
        U * (Matrix.diagonal f ⊗ₖ (1 : Matrix K K ℂ)) * Uᴴ = Matrix.diagonal f ⊗ₖ (1 : Matrix K K ℂ)) ∧
      ∀ (n : ℕ) (X : Matrix (Fin n → (Fin d × Fin d) × K) (Fin n → (Fin d × Fin d) × K) ℂ),
        dephaseAB (tensorPow U n * X * (tensorPow U n)ᴴ) =
          tensorPow U n * dephaseAB X * (tensorPow U n)ᴴ) := by sorry

end PbitQKD
