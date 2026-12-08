-- Prove2me | Theorems.hex_11.hex_8d.Thm_CityGadget_lhl_column
-- name    : CityGadget.lhl_column
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:05.545783+00:00
-- url     : https://prove2.me/theorems/118d7cd3-762f-5c2c-a375-c592767677af
-- title:
--   Leftover hash lemma for one binary column over $\mathbb{Z}_{2^k}$
-- statement:
--   Let $n,k,\bar m\in\mathbb{N}$ and $q=2^k$. Let $\bar A$ be uniform in $\mathbb{Z}_q^{n\times\bar m}$, $r$ uniform in $\{0,1\}^{\bar m}$ and $u$ uniform in $\mathbb{Z}_q^n$, independent. Then
--
--   $$\mathrm{SD}\big((\bar A,\ \bar Ar),\ (\bar A,\ u)\big)\le\tfrac12\sqrt{q^n/2^{\bar m}}.$$
--
--   Here $\mathrm{SD}$ is the statistical distance $\tfrac12\sum_x|P(x)-Q(x)|$ between the two output distributions, all inputs being uniform on their finite domains.
--
--   This is the regularity statement behind statistical trapdoor generation and behind Regev-type encryption. The modulus is composite; universality of $r\mapsto\bar Ar$ on binary inputs still holds.
--
--   **Formalization Note.** `SD` compares two maps out of finite sample spaces; the bound is `lhlBound n k mbar`.
-- source:
--   D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (cf. §4–5; cited by content, internal item numbers not checked); O. Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, STOC 2005, https://doi.org/10.1145/1568318.1568324 (subset-sum leftover hash lemma)

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-- **Leftover hash lemma for one binary column over `ℤ_{2^k}`** (the regularity step;
cf. Micciancio–Peikert 2012, §4–5, and Regev 2005): for uniform `Ā ∈ ℤ_q^{n × m̄}` and uniform
`r ∈ {0,1}^m̄`, the pair `(Ā, Ā r)` is within statistical distance
`(1/2)·√(q^n / 2^m̄)` of uniform on `ℤ_q^{n × m̄} × ℤ_q^n`.  (`q = 2^k` is composite; the
family is still universal because a nonzero difference of binary vectors has a unit entry.) -/
theorem lhl_column (n k mbar : ℕ) :
    SD (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × (Fin mbar → Bool) =>
          (p.1, p.1 *ᵥ castVec k (fun i => bitZ (p.2 i))))
       (fun p : Matrix (Fin n) (Fin mbar) (Zq k) × (Fin n → Zq k) => p)
      ≤ lhlBound n k mbar := by sorry

end CityGadget
