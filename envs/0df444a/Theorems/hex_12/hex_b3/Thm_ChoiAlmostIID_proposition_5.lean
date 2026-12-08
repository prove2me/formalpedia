-- Prove2me | Theorems.hex_12.hex_b3.Thm_ChoiAlmostIID_proposition_5
-- name    : ChoiAlmostIID.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:02.237145+00:00
-- url     : https://prove2.me/theorems/12b36867-b8b1-5280-bf24-f9a6c8f30500
-- title:
--   Proposition 5 (outer quantum error correction), Eq. (146) — $\le2^{m+1+\frac{5\ell-2}2r}\binom mr^{1/2}(2\varepsilon)^{\frac{t-r+1}2}$
-- statement:
--   Let $\ell\ge1$ be an integer, $Q\simeq(\mathbb C^2)^{\otimes\ell}$, and $0\le r\le t\le m$ integers ($m\ge1$). Suppose (i) $\Lambda\in\mathrm{CPTP}(Q,Q)$ satisfies $\|\Lambda-\mathrm{id}_Q\|_\diamond\le\varepsilon<1/2$; (ii) $\mathcal M^{(m)}\in\mathrm{CPTP}(Q^m,Q^m)$ is $(m\ r)$-Choi-almost-iid along $\Lambda$; (iii) there is an $((\ell m,|M|,2\ell t+1))$ quantum error-correcting code with encoding isometry $U:M\to Q^m$ and recovery channel $\mathcal R\in\mathrm{CPTP}(Q^m,M)$ (correcting all $\ell t$-qubit errors, Definition 8; the $\ell m$ qubits of $Q^m$ are labelled by (block, qubit)). With $\mathcal U=\mathrm{Ad}_U$,
--   $$\tfrac12\big\|\mathcal R\circ\mathcal M^{(m)}\circ\mathcal U-\mathrm{id}_M\big\|_\diamond\le2^{m+1+\frac{5\ell-2}2r}\binom mr^{1/2}(2\varepsilon)^{\frac{t-r+1}2}.$$
--   The diamond norm is unhalved in (i) and halved in the conclusion, as printed.
--
--   Differences from the source:
--   - generalization: an ((lm, |M|, 2lt+1)) QECC (distance exactly 2lt + 1) → code distance at least 2lt + 1 (N-infinity valued); reason: the proof uses only that the code corrects all lt-qubit errors (Corollary 2), which holds for every distance >= 2lt + 1; distance exactly 2lt + 1 is a special case
--   - reading: (iii) "recovery channel R" of the QECC (error set not named) → R is a channel with the recovery property (C3) for (U, E^(lm)_{lt}); reason: the proof on p. 44 uses exactly that the code corrects all lt-qubit errors via Corollary 2 and Lemma 4
--   - encoding: Q ~ (C^2)^(l), Q^m identified with lm qubits → Q = C^(Fin l -> Fin 2), qubits of Q^m labelled Fin m x Fin l via currying; reason: weight is invariant under relabelling qubits; an error on one block has weight at most l
--   - encoding: integers 0 <= r <= t <= m → additionally m >= 1; reason: Definition 2 is stated for n >= 1, so (ii) is undefined at m = 0; excluded case m = 0 only
--   - encoding: channels: completely positive trace-preserving linear maps → maps with a finite Choi-Kraus decomposition (the published WildeQIT.QChannel); reason: Choi-Kraus theorem: in finite dimension these are exactly the CPTP maps
--   - encoding: diamond norm (standard, not defined in the paper) → sup over all reference dimensions n and density operators on R_n Q of the trace norm of (id tensor Psi)(rho); reason: equals the stabilized norm with reference of the input dimension; agrees with the published WildeQIT.diamondNorm on differences of channels
-- source:
--   arXiv:2610.00442v1, Proposition 5, p. 26

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID
import Definitions.hex_22.hex_8c.Def_ChoiAlmostIID_Constructions
import Definitions.hex_c0.hex_27.Def_ChoiAlmostIID_QECC

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

namespace ChoiAlmostIID

/-- Proposition 5, Eq. (146), p. 26 (outer quantum error correction): `ℓ ≥ 1`,
`Q = (ℂ²)^{⊗ℓ}`, integers `0 ≤ r ≤ t ≤ m`; (i) `Λ ∈ CPTP(Q, Q)` with `‖Λ − id_Q‖_⋄ ≤ ε < 1/2`;
(ii) `ℳ^{(m)}` is `(m r)`-Choi-almost-iid along `Λ`; (iii) an `((ℓm, |M|, 2ℓt + 1))` code with
encoding isometry `U : M → Q^m` and recovery channel `ℛ ∈ CPTP(Q^m, M)` (correcting the
`ℓt`-qubit errors, Definition 8; the `ℓ m` qubits are labelled `(block, qubit)`). Then
`½ ‖ℛ ∘ ℳ^{(m)} ∘ Ad_U − id_M‖_⋄ ≤ 2^{m + 1 + ((5ℓ−2)/2) r} C(m, r)^{1/2} (2ε)^{(t−r+1)/2}`. -/
theorem proposition_5 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (ℓ m r t : ℕ)
    (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (hrt : r ≤ t) (htm : t ≤ m) (ε : ℝ) (hε : ε < 1 / 2)
    (Λ : SupOp (Fin ℓ → Fin 2) (Fin ℓ → Fin 2)) (hΛ : IsCPTP Λ)
    (hΛε : diamondNorm (fun X => Λ X - idMap X) ≤ ε)
    (Mm : SupOp (Fin m → Fin ℓ → Fin 2) (Fin m → Fin ℓ → Fin 2)) (hM : IsChoiAlmostIID m r Λ Mm)
    (U : Matrix (Fin m × Fin ℓ → Fin 2) M ℂ) (hU : IsIsometry U)
    (hd : ((2 * ℓ * t + 1 : ℕ) : ℕ∞) ≤ codeDistance U)
    (R : SupOp (Fin m × Fin ℓ → Fin 2) M) (hR : IsCPTP R)
    (hRrec : IsRecovery R U
      (errSpace (Fin m × Fin ℓ) (ℓ * t) : Set (Matrix (Fin m × Fin ℓ → Fin 2) (Fin m × Fin ℓ → Fin 2) ℂ))) :
    (1 / 2 : ℝ) * diamondNorm (fun X => outerComposite R Mm U X - idMap X) ≤
      (2 : ℝ) ^ ((m : ℝ) + 1 + (5 * (ℓ : ℝ) - 2) / 2 * r) * ((m.choose r : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        (2 * ε) ^ (((t : ℝ) - r + 1) / 2) := by sorry

end ChoiAlmostIID
