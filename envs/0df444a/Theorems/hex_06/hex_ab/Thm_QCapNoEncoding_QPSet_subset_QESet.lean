-- Prove2me | Theorems.hex_06.hex_ab.Thm_QCapNoEncoding_QPSet_subset_QESet
-- name    : QCapNoEncoding.QPSet_subset_QESet
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-09T19:34:04.368025+00:00
-- url     : https://prove2.me/theorems/06ab1daa-1f34-5bb6-98ff-d087d7f265ac
-- title:
--   Protected-subspace achievable rates are entanglement-fidelity achievable
-- statement:
--   Let $\chi : \mathcal{L}(\mathcal{H}_a) \to \mathcal{L}(\mathcal{H}_b)$ be a trace-preserving completely positive quantum channel between finite-dimensional Hilbert spaces. Every rate $q \in \mathbb{R}$ achievable in the protected-subspace sense ($q \in Q_P\text{-set}(\chi)$, meaning that for every $\varepsilon > 0$ there exist $N \ge 1$, a nonzero subspace $V \subseteq \mathcal{H}_a^{\otimes N}$ with $q = N^{-1}\log_2 \dim V$, and a decoder $\mathcal{D}$ with $\langle\psi|(\mathcal{D}\circ\chi^{\otimes N})(|\psi\rangle\langle\psi|)|\psi\rangle > 1 - \varepsilon$ for all unit $|\psi\rangle \in V$) is also achievable in the entanglement-fidelity sense ($q \in Q_E\text{-set}(\chi)$):
--
--   $$Q_P\text{-set}(\chi) \subseteq Q_E\text{-set}(\chi).$$
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Sec. I and III, pp. 4--5, 15 (citing Barnum--Knill--Nielsen 2000)

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-- Subspace-to-entanglement capacity inclusion (Barnum--Smolin--Terhal, Sec. I/III, pp. 4--5;
Barnum--Knill--Nielsen 2000): every rate achievable with protected subspaces (`QPSet χ`) is
also achievable with entanglement fidelity (`QESet χ`) for any trace-preserving completely
positive quantum channel `χ`. -/
theorem QPSet_subset_QESet {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (χ : Op a b) (hχ : IsChannel χ) :
    QPSet χ ⊆ QESet χ := by sorry

end QCapNoEncoding
