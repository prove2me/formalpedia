-- Prove2me | Theorems.hex_43.hex_3e.Thm_IndistCorr_eq_59_no_orthogonal_slater
-- name    : IndistCorr.eq_59_no_orthogonal_slater
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:26.392476+00:00
-- url     : https://prove2.me/theorems/433ef06a-6be1-55ac-a926-b44fa40d3f07
-- title:
--   Eq. (59): the state (56), $x,y\ne0$, is not a sum of two orthogonal Slater determinants in any single-particle basis (corrected: coefficient $1/6$ in (56))
-- statement:
--   Let $|w\rangle=x\,f^\dagger_1f^\dagger_2f^\dagger_3|0\rangle+y\,f^\dagger_3f^\dagger_5f^\dagger_6|0\rangle$ be the three-fermion state (56) in a six-dimensional single-particle space, $x,y\ne0$, $|x|^2+|y|^2=1$. Then there is no unitary transformation of the single-particle space after which $|w\rangle$ is a sum of orthogonal Slater determinants
--   $$z_1f'^\dagger_1f'^\dagger_2f'^\dagger_3|0\rangle+z_2f'^\dagger_4f'^\dagger_5f'^\dagger_6|0\rangle\qquad(59)$$
--   for any $z_1,z_2$.
--
--   Differences from the source:
--   - correction: (56): wᵢⱼₖ = (1/3)(x ε_{ijk456} + y ε_{12i4jk}) → wᵢⱼₖ = (1/6)(x ε_{ijk456} + y ε_{12i4jk}); reason: Σᵢⱼₖ wᵢⱼₖ f†ᵢf†ⱼf†ₖ|0⟩ with wᵢⱼₖ = c ε_{ijk456} is 6c f†₁f†₂f†₃|0⟩, so 1/6 gives the printed |w⟩ = x f†₁f†₂f†₃|0⟩ + y f†₃f†₅f†₆|0⟩ and the normalization (48) with |x|² + |y|² = 1; the claim is invariant under rescaling w
--   - encoding: "by a transformation of the single-particle space", w′ ∝ z₁ f†₁f†₂f†₃|0⟩ + z₂ f†₄f†₅f†₆|0⟩ → no unitary U and z₁, z₂ ∈ ℂ with transformTensor U w = (z₁ ε_{lmn456} + z₂ ε_{123lmn})/6; reason: proportionality is absorbed into arbitrary z₁, z₂ (including zero); (50) is the action of U
--   - encoding: single-particle labels 1, …, n → Fin n labels 0, …, n−1; ε = levi; reason: Lean convention; same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Eq. (59), p. 23 (PDF 23), with the state (56) of p. 22

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_b8.hex_26.Def_IndistCorr_SlaterTensors

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Eq. (59)** (arXiv:quant-ph/0203060v1, p. 23). The three-fermion state
`|w⟩ = x f†₁f†₂f†₃|0⟩ + y f†₃f†₅f†₆|0⟩` of (56) (single-particle dimension 6, `x, y ≠ 0`,
`|x|² + |y|² = 1`) cannot be written, after any unitary transformation of the single-particle
space, as a sum of orthogonal Slater determinants `z₁ f'†₁f'†₂f'†₃|0⟩ + z₂ f'†₄f'†₅f'†₆|0⟩`.
(Labels `0..5` for `1..6`; the coefficient tensor of `f†ₐf†_bf†_c|0⟩` is `ε/6`.) -/
theorem eq_59_no_orthogonal_slater (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    ¬ ∃ U ∈ unitaryGroup (Fin 6) ℂ, ∃ z₁ z₂ : ℂ,
      transformTensor U (fun f : Fin 3 → Fin 6 =>
          (x * (levi (Fin.append f ![3, 4, 5]) : ℂ) +
            y * (levi ![0, 1, f 0, 3, f 1, f 2] : ℂ)) / 6) =
        fun f : Fin 3 → Fin 6 =>
          (z₁ * (levi (Fin.append f ![3, 4, 5]) : ℂ) +
            z₂ * (levi (Fin.append ![0, 1, 2] f) : ℂ)) / 6 := by sorry

end IndistCorr
