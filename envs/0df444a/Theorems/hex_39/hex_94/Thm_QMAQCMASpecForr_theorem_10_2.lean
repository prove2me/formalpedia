-- Prove2me | Theorems.hex_39.hex_94.Thm_QMAQCMASpecForr_theorem_10_2
-- name    : QMAQCMASpecForr.theorem_10_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:28.588465+00:00
-- url     : https://prove2.me/theorems/3994dca8-6836-577e-b302-a7414492e676
-- title:
--   Theorem 10.2 (corrected: r ≥ 1 unless v = 0 or v > ℓ) (p. 44): quasi-even condensate probability upper bound
-- statement:
--   For $r\ge1$ (or $v=0$, or $v>\ell$), with $\mathrm{QEC}_{(r,v/4)}$ acting only on the $S$ register and $\Pi_{\mathrm{succ}}$ the success operator (56): $\|\mathrm{QEC}_{(r,v/4)}\Pi_{\mathrm{succ}}\mathrm{QEC}_{(r,v/4)}\|_{op}\le2\big(\frac{4v(r^3+vr^2)\sqrt\ell}{2^{n/4}}\big)^v$ (58).
--
--   Differences from the source:
--   - correction: for all r → r >= 1 or v = 0 or v > l; reason: counterexample at r = 0: n = 1, l = 1, v = 1: QEC_(0,1/4) projects onto |init_S>, and QEC Pi_succ QEC = sum_z |z><z| (x) |<init|tt_z>|^2 |init><init| has norm 1/2, while the bound is 2(4*1*0*1/2^{1/4}) = 0. At r = 0 the bound is 0 for v >= 1 and the left side is positive exactly when 1 <= v <= l; v = 0 (bound 2, left side <= 1) and v > l (Pi_succ = 0) are kept. The paper applies it with r = c(vt)^{10} >= 1
--   - encoding: QEC acting only on the S register → onS: id on the guess registers ({0,1}^n)^v tensor QEC; reason: the same operator
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
--   - encoding: sum over multisets S of size l → sum over l-tuples weighted by prod_x l_x!/l!; reason: a multiset with multiplicities l_x has exactly l!/prod_x l_x! orderings
-- source:
--   arXiv:2511.09551v2, Theorem 10.2, p. 44

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 10.2 (Quasi-even condensate probability upper bound; corrected: `r ≥ 1` unless `v = 0` or `v > ℓ`)**
(arXiv:2511.09551v2, p. 44). With `QEC_(r,v/4)` acting on the `S` register only,
`‖QEC_(r,v/4) · Π_succ · QEC_(r,v/4)‖_op ≤ 2(4v(r³ + vr²)√ℓ / 2^{n/4})^v` (58). -/
theorem theorem_10_2 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r v : ℕ) (hr : 1 ≤ r ∨ v = 0 ∨ ℓ < v) :
    opNorm (onS (X := Fin v → Cube n) (QEC (ℓ := ℓ) (r : ℝ) ((v : ℝ) / 4)) * PiSucc n ℓ v *
        onS (QEC (r : ℝ) ((v : ℝ) / 4))) ≤
      2 * (4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ℓ /
        (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v := by sorry

end QMAQCMASpecForr
