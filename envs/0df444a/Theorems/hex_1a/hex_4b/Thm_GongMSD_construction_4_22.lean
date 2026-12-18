-- Prove2me | Theorems.hex_1a.hex_4b.Thm_GongMSD_construction_4_22
-- name    : GongMSD.construction_4_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:43.677519+00:00
-- url     : https://prove2.me/theorems/1a4ba937-d20c-5485-af32-4c5c46e06922
-- title:
--   Construction 4.22 — $8CS\to1\mathrm{TOF}^\#$ at $d=2$ from the Hermitian curve $y^2+y=x^3$
-- statement:
--   For every $\omega\in\mathbb F_4$ with $\omega^2=\omega+1$, on the 8 affine $\mathbb F_4$-points of $y^2+y=x^3$ the rows $\mathrm{ev}(y),\mathrm{ev}(x^2),\mathrm{ev}(x)$ (logical) and $\mathrm{ev}(1)$ form an X-generator matrix with three logical rows and Z-distance $2$. Binarized in $(\omega,\omega^2)$, with logical qubits $1,\dots,6=(x_1,y_1,x_2,y_2,x_3,y_3)$ ($z_a=x_a\omega+y_a\omega^2$), transversal $CS$ implements, up to Clifford corrections, $CS$ on logical qubits $1,2$ times the $\mathbb F_4$-qudit CCZ $(-1)^{\mathrm{tr}(z_1z_2z_3)}$ on qubits $1,\dots,6$ (exponent $x_1y_1+2\,\mathrm{tr}(z_1z_2z_3)$ mod 4); with logical qubit $1$ set to $|0\rangle$, this logical gate on qubits $2,\dots,6$ is Clifford equivalent to $\mathrm{TOF}^\#$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
--   - reading: "yields the logical gate CCZ$_{013}$CCZ$_{014}$CCZ$_{023}$" on the printed binary matrix (75) → the logical action computed on the $(\omega,\omega^2)$-binarization of the $\mathbb F_4$ matrix, as CS on qubits 1,2 times the $\mathbb F_4$-qudit CCZ; reason: the printed binary matrices use their own row/column order; the text's description "CS on qubits 1,2 together with an F4-qudit CCZ on qubits 1 to 6" is stated; evidence/chk_cs2.py
--   - encoding: the evaluation points → columns labelled by the point set; reason: order-free
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.22, p. 36

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

open Classical in
/-- **Construction 4.22** (`8CS → 1TOF#` at `d = 2`, p. 36; arXiv:2608.09727v1). On the 8 affine points of the Hermitian curve `y² + y = x³` over `F_4`, the rows `ev(y), ev(x²), ev(x)` (logical) and `ev(1)` form an X-generator matrix with three logical rows. Binarized in `(ω, ω²)` with logical
qubits `1,…,6` = `(x_1, y_1, x_2, y_2, x_3, y_3)` of the three logical rows, transversal `CS`
implements `CS` on qubits `1, 2` times the `F_4`-qudit `CCZ` `(-1)^{tr(z_1z_2z_3)}` on qubits `1,…,6`
up to Clifford corrections; with logical qubit `1` set to `0`, this gate on qubits `2,…,6` is Clifford
equivalent to `TOF#`; the Z-distance is `2`. -/
theorem construction_4_22 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    let z : (Fin 4 × Fin 2 → ZMod 2) → Fin 3 → BinField 2 := fun w t =>
      bitsVal ![ω, ω ^ 2] fun j => w (⟨t.val, by omega⟩, j)
    let L : (Fin 4 × Fin 2 → ZMod 2) → ZMod 4 := fun w =>
      liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) + 2 * liftBit 4 (tr (z w 0 * z w 1 * z w 2))
    IsXGenerator (mat422 (F := BinField 2)) 3 ∧ zDistance (mat422 (F := BinField 2)) 3 = 2 ∧
      ImplementsUpToClifford 4 (csExponent ω (mat422 (F := BinField 2))) L ∧
      CliffordEquivalent
        (phaseGate 4 fun x : Fin 5 → ZMod 2 =>
          L (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x))
        tofSharp := by sorry

end GongMSD
