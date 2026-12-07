-- Prove2me | Theorems.hex_05.hex_f9.Thm_CityYao_yao_private
-- name    : CityYao.yao_private
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:15.073975+00:00
-- url     : https://prove2.me/theorems/05f9987f-5e07-5639-9314-b10a4b99d1d4
-- title:
--   Simulation-based privacy of Yao's garbled circuits
-- statement:
--   For every well-formed circuit $C$ with $n$ inputs and $G$ gates, input $x$ and distinguisher $D$,
--   $$\Bigl|\Pr[D(\mathrm{garble}(C,x))=1]-\Pr[D(\mathrm{sim}(C,C(x)))=1]\Bigr|\le\sum_{i<n+G}\mathrm{Adv}^{\mathrm{prf}}_F(\mathrm{privRed}_{F,C,x,D,i}),$$
--   where $D$ sees the garbled tables, the encoded input and the decoding information, the simulator gets only $C$ and $C(x)$, and `privRed` is a fixed black-box reduction.
-- source:
--   Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175, Theorem 4 (privacy part); Bellare–Hoang–Rogaway, Foundations of Garbled Circuits, CCS 2012, https://eprint.iacr.org/2012/265, prv.sim for Garble1

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Simulation-based privacy of Yao's garbling** (Lindell–Pinkas proof, PRF instantiation).
For every well-formed circuit `C`, input `x` and distinguisher `D`, the advantage of `D` in
telling `(garbled tables, encoded x, decoding information)` from `sim F C (C(x))` is at most
the sum over wires `i` of the PRF advantages of the fixed reductions `privRed F C x D i`. -/
theorem yao_private {n G m κ : ℕ} (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (D : Dist (GC n G m κ)) :
    advPriv F C x D ≤ ∑ i : Fin (n + G), advPRF F (privRed F C x D i) := by sorry

end CityYao
