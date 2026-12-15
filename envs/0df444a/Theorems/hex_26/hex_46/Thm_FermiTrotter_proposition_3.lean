-- Prove2me | Theorems.hex_26.hex_46.Thm_FermiTrotter_proposition_3
-- name    : FermiTrotter.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:49.889168+00:00
-- url     : https://prove2.me/theorems/264643b9-3d90-5dd6-9601-cb24fba10bba
-- title:
--   Proposition 3 — number-preserving operators form a closed unital †-subalgebra
-- statement:
--   On the Fock space of $n$ spin orbitals: (1) $I$ is number-preserving; (2) $\lambda X+\mu Y$ is number-preserving for number-preserving $X,Y$ and $\lambda,\mu\in\mathbb C$; (3) so is $XY$; (4) so is $X^\dagger$; (5) if every $X_i$ is number-preserving and $X_i\to L$, then $L$ is number-preserving.
--
--   Differences from the source:
--   - encoding: lim_{i→∞} X_i "if the limit exists" → Filter.Tendsto X atTop (nhds L) in the entrywise topology of matrices; reason: in finite dimension every norm topology is the entrywise one
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 3 (p. 12)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 3** (number-preserving operators form a closed unital †-subalgebra, p. 12).
1. `I` is number-preserving; 2. so is `λX + µY` for number-preserving `X, Y` and complex
`λ, µ`; 3. so is `XY`; 4. so is `X†`; 5. so is `lim_{i→∞} X_i` whenever the `X_i` are
number-preserving and the limit exists. -/
theorem proposition_3 (n : ℕ) :
    IsNumberPreserving (1 : Op n) ∧
    (∀ (X Y : Op n) (lam mu : ℂ), IsNumberPreserving X → IsNumberPreserving Y →
      IsNumberPreserving (lam • X + mu • Y)) ∧
    (∀ X Y : Op n, IsNumberPreserving X → IsNumberPreserving Y → IsNumberPreserving (X * Y)) ∧
    (∀ X : Op n, IsNumberPreserving X → IsNumberPreserving Xᴴ) ∧
    (∀ (X : ℕ → Op n) (L : Op n), (∀ i, IsNumberPreserving (X i)) →
      Filter.Tendsto X Filter.atTop (nhds L) → IsNumberPreserving L) := by sorry

end FermiTrotter
