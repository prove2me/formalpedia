-- Prove2me | Theorems.hex_42.hex_4e.Thm_HILL_PRG_construction_6_8_ptime
-- name    : HILL.PRG.construction_6_8_ptime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T22:25:15.392141+00:00
-- url     : https://prove2.me/theorems/424e1f58-7bdc-5d54-bbf9-abf326d45ada
-- title:
--   Construction (6.8) is P-time computable
-- statement:
--   Let $f$ be a P-time function ensemble with input length $n$, $k_n$ a P-time polynomial parameter, and $h$, $h'$ P-time keyed families with the lengths of (6.2) and (6.7). Then the false-entropy construction (6.8) is a mildly nonuniform P-time function ensemble with advice $m_n$ from (6.6). The same holds for its comparison law $\mathcal E$, in which the $m_n$ hashed bits are replaced by extra uniform input bits $z$:
--
--   $$
--   \mathrm{seed}\ \mapsto\ g(m_n;\mathrm{seed}),\qquad (\mathrm{seed},z)\ \mapsto\ \big\langle z,\ f'^{k_n}(X',I',R'),\ U,\ Y'\big\rangle
--   $$
--
--   are computed by fixed polynomial-time machines from the binary encoding of the finite seed $(X',I',R',U,Y')$ and the unary advice $m_n$.
--
--   This is the efficiency assertion implicit in "P-time function ensemble" in (6.8) and in the statement of Theorem 6.2 ("mildly nonuniform false-entropy generator").
--
--   **Formalization Note** Polynomial time is Mathlib's TM2 model. Seeds and outputs use the fixed-width encodings `encodeSeed64` and `encodeOut64`. The length hypotheses on $h$ and $h'$ are assumed only for $n\ge1$, as in the formalized Theorem 6.2.
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, p. 1386, construction (6.3), (6.7)–(6.8), and Theorem 6.2 (mildly nonuniform P-time ensemble); https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions

namespace HILL.PRG

/-- Construction (6.8) and its comparison law ℰ are polynomial-time computable from the
encoded finite seed, with the advice `m64 F k n`. -/
theorem construction_6_8_ptime (F : FunEns) (hf : ∀ n, F.t n = n)
    (hF : F.PTime (fun _ => 0)) (k : ℕ → ℕ) (hkpt : PTimeParam k)
    (h hp : HashFamily) (hh : h.PTime) (hhp : hp.PTime)
    (hin : ∀ n, 1 ≤ n → h.inLen n = n)
    (hout : ∀ n, 1 ≤ n → h.outLen n = n + Nat.clog 2 (2 * n))
    (hpin : ∀ n, 1 ≤ n → hp.inLen n = k n)
    (hpout : ∀ n, 1 ≤ n → hp.outLen n = m64 F k n) :
    (∃ M : Bits → Bits, PolyTimeComputable M ∧
      ∀ n, ∀ seed : Seed64 n (k n) (h.keyLen n) (hp.keyLen n),
        M (encAdvice n (m64 F k n) (encodeSeed64 seed)) =
          encodeOut64 F h hp n (k n) (outD64 F h hp n (k n) seed)) ∧
    (∃ M : Bits → Bits, PolyTimeComputable M ∧
      ∀ n, ∀ seed : Seed64 n (k n) (h.keyLen n) (hp.keyLen n),
      ∀ z : Fin (m64 F k n) → Bool,
        M (encAdvice n (m64 F k n) (encodeSeed64 seed ++ List.ofFn z)) =
          encodeOut64 F h hp n (k n)
            (outE64 F h hp n (k n) (m64 F k n) seed z)) := by sorry

end HILL.PRG
