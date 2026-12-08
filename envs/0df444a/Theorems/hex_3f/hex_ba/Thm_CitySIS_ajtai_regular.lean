-- Prove2me | Theorems.hex_3f.hex_ba.Thm_CitySIS_ajtai_regular
-- name    : CitySIS.ajtai_regular
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:00.382392+00:00
-- url     : https://prove2.me/theorems/3fba6c78-499e-5874-9012-83f812dbdd20
-- title:
--   Regularity of Ajtai's function (leftover hash lemma, matrix form)
-- statement:
--   Let $q \ge 1$ (not necessarily prime), $n \ge 0$, and let $\iota$ be a finite set with $m = |\iota|$. For uniform $A \in \mathbb{Z}_q^{n\times\iota}$, uniform $x \in \{0,1\}^\iota$ and uniform $u \in \mathbb{Z}_q^n$, $$\mathrm{sd}\big((A, Ax),\ (A, u)\big) \le \tfrac12\sqrt{q^n/2^m},$$ where $\mathrm{sd}$ is statistical distance. This is the matrix form of the leftover hash lemma: the same fact as the subset-sum claim of Regev (2009) for the group $\mathbb{Z}_q^n$, which is formalized elsewhere on the platform, restated for the joint distribution with the key.
-- source:
--   R. Impagliazzo, L. Levin, M. Luby, Pseudo-random generation from one-way functions, STOC 1989, https://doi.org/10.1145/73007.73009; O. Regev, On lattices, learning with errors, random linear codes, and cryptography, J. ACM 2009, https://doi.org/10.1145/1568318.1568324 (the subset-sum claim) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **Regularity of Ajtai's function** (leftover hash lemma for `x ↦ A x`, any modulus
`q ≥ 1`). For uniform `A ∈ ℤ_q^{n × ι}`, uniform `x ∈ {0,1}^ι` and uniform `u ∈ ℤ_q^n`,
the statistical distance between `(A, A x)` and `(A, u)` is at most
`(1/2) · √(q ^ n / 2 ^ |ι|)`. -/
theorem ajtai_regular {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι] :
    sd (fun w : Mat q n ι × (ι → Bool) => (w.1, ajtai w.1 w.2))
        (fun w : Mat q n ι × (Fin n → ZMod q) => w) ≤
      (1 / 2) * Real.sqrt ((q : ℝ) ^ n / 2 ^ Fintype.card ι) := by
  sorry

end CitySIS
