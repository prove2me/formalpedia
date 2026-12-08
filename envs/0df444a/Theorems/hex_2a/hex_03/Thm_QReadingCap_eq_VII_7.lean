-- Prove2me | Theorems.hex_2a.hex_03.Thm_QReadingCap_eq_VII_7
-- name    : QReadingCap.eq_VII_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:05.356283+00:00
-- url     : https://prove2.me/theorems/2a0317c5-4538-5b2b-a57d-e4884159065e
-- title:
--   Eq. (VII.7) — $\|\mathcal M^{x^n}-\mathcal M^{y^n}\|_\diamond<2$ for $x^n\ne y^n$
-- statement:
--   For the channels $\mathcal M^1,\mathcal M^2$ of (VII.1)–(VII.6), every $n\in\mathbb N$ and all $x^n\ne y^n\in\{1,2\}^n$,
--   $$\big\|\mathcal M^{x_1}\otimes\cdots\otimes\mathcal M^{x_n}-\mathcal M^{y_1}\otimes\cdots\otimes\mathcal M^{y_n}\big\|_\diamond<2,$$
--   so no non-adaptive strategy discriminates the two channel sequences perfectly. Here $\|\Psi\|_\diamond=\sup_r\sup_{\|X\|_1\le1}\|(\mathrm{id}_{\mathbb C^r}\otimes\Psi)(X)\|_1$ (unhalved).
--
--   Differences from the source:
--   - encoding: diamond norm of [13, Eq. (1)] (max over states with a reference of the input dimension) → published DepolGaussian.diamondNorm: sup over every reference dimension r and every input of trace norm ≤ 1, unhalved; reason: for a difference of channels the supremum is attained at a pure state with a reference of the input dimension; same value
--   - encoding: alphabet {1, 2} → Fin 2 with 0 ↦ M¹, 1 ↦ M²; reason: relabelling
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Eq. (VII.7) (Section VII-A)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
import Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
import Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3.

Eq. (VII.7) (Section VII-A, p. 15): "non-adaptive strategies can never realize perfect
discrimination of the sequences M^{x^n}_{B′^n→B^n} and M^{y^n}_{B′^n→B^n}, for any finite number n of
channel uses if x^n ≠ y^n. Equivalently, for x^n ≠ y^n ‖M^{x^n}_{B′^n→B^n} − M^{y^n}_{B′^n→B^n}‖_⋄ < 2
for all n ∈ N, where ‖·‖_⋄ is the diamond norm (defined in [13, Equation 1])."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem eq_VII_7 (n : ℕ) (x y : Fin n → Fin 2) (hxy : x ≠ y) :
    DepolGaussian.diamondNorm (fun X : Matrix (Fin n → Fin 2 × Fin 2) (Fin n → Fin 2 × Fin 2) ℂ =>
        tensorMap (fun i => sec7Cell (x i)) X - tensorMap (fun i => sec7Cell (y i)) X) < 2 := by sorry

end QReadingCap
