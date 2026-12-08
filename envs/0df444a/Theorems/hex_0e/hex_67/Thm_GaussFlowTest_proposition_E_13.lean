-- Prove2me | Theorems.hex_0e.hex_67.Thm_GaussFlowTest_proposition_E_13
-- name    : GaussFlowTest.proposition_E_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:34.323927+00:00
-- url     : https://prove2.me/theorems/0e67b1b4-f395-5eb0-9105-80ffe70483e1
-- title:
--   Proposition E.13 — four-mode examples: $d=t$, $R_{GF,2}=\frac12t^2(1-t^2)$, $R_{S,2}=\frac23t^2(1-t^2)$ (sharpness of $\ell_{1/8}$, $\ell_{1/6}$)
-- statement:
--   Let $n\ge4$ (four modes plus modes in vacuum) and $0\le t\le1/\sqrt2$. For $\psi_t=\sqrt{1-t^2}|0000\rangle+t|1111\rangle$: $d_{G_F}(\psi_t)=d_{G_F^+}(\psi_t)=t$ and $R_{GF,2}(\psi_t)=\frac12t^2(1-t^2)=\ell_{1/8}(t^2)$; after one Majorana operator (parity exchanged) the distance to $G_F$ and to $G_F^-$ is $t$ and the rejection is the same. For $\sqrt{1-t^2}|e_1\wedge e_2\rangle+t|e_3\wedge e_4\rangle$: $d_S=t$ and $R_{S,2}=\frac23t^2(1-t^2)=\ell_{1/6}(t^2)$ (E.128). Thus the first branches of $\ell_{1/8},\ell_{1/6}$ are attained on $0\le d^2\le1/2$, with the plateau values at $d^2=1/2$.
--
--   Differences from the source:
--   - encoding: orthonormal orbitals $e_1,\dots,e_4$; parity exchange → the first four modes; the Majorana $\gamma_0$; reason: a passive unitary maps any orthonormal orbitals to modes and commutes with the tests
-- source:
--   arXiv:2609.40270v1, Proposition E.13, p. 62

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Proposition E.13** (sharp four-mode fermionic examples), arXiv:2609.40270v1, p. 62.
On `n ≥ 4` modes (four modes plus modes in vacuum), for `0 ≤ t ≤ 1/√2`:
`ψ_t = √(1 − t²)|0000⟩ + t|1111⟩` has `d_{G_F}(ψ_t) = t` and `R_{GF,2}(ψ_t) = ½t²(1 − t²)`, also
after a parity-exchanging Majorana operator (distance to `G_F^−`); `√(1 − t²)|e₁∧e₂⟩ + t|e₃∧e₄⟩` has
`d_S = t` and `R_{S,2} = ⅔t²(1 − t²)` (E.128). Thus `R = ℓ_{1/8}(d²)`, resp. `ℓ_{1/6}(d²)`, on
`0 ≤ d² ≤ 1/2`, including the plateau values `1/8`, `1/6` at `d² = 1/2`.
The orbitals `e₁, …, e₄` are the first four modes. -/
theorem proposition_E_13 (n : ℕ) (hn : 4 ≤ n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / Real.sqrt 2) :
    (distTo (twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4)))) (Gf n) = t ∧
      distTo (twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))))
        (GFsig n 0) = t ∧
      rejProb (testGf n) (twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4)))) =
        t ^ 2 * (1 - t ^ 2) / 2 ∧
      rejProb (testGf n) (twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4)))) =
        ellK (1 / 8) (t ^ 2)) ∧
    (distTo (fvec ((majorana n ⟨0, by omega⟩).mulVec (fun x =>
        twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))) x))) (Gf n) = t ∧
      distTo (fvec ((majorana n ⟨0, by omega⟩).mulVec (fun x =>
        twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))) x))) (GFsig n 1) = t ∧
      rejProb (testGf n) (fvec ((majorana n ⟨0, by omega⟩).mulVec (fun x =>
        twoState t (fvec (basisVec n (occRange n 0 0))) (fvec (basisVec n (occRange n 0 4))) x))) =
        t ^ 2 * (1 - t ^ 2) / 2) ∧
    (distTo (twoState t (fvec (basisVec n (occRange n 0 2))) (fvec (basisVec n (occRange n 2 4)))) (slaterSet n) = t ∧
      rejProb (testS2 n) (twoState t (fvec (basisVec n (occRange n 0 2))) (fvec (basisVec n (occRange n 2 4)))) =
        2 / 3 * t ^ 2 * (1 - t ^ 2) ∧
      rejProb (testS2 n) (twoState t (fvec (basisVec n (occRange n 0 2))) (fvec (basisVec n (occRange n 2 4)))) =
        ellK (1 / 6) (t ^ 2)) := by sorry

end GaussFlowTest
