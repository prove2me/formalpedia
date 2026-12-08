-- Prove2me | Theorems.hex_22.hex_ed.Thm_FermiLindbladLearn_proposition_D_2
-- name    : FermiLindbladLearn.proposition_D_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:47.676501+00:00
-- url     : https://prove2.me/theorems/22ed2d4b-089f-5b4a-b666-37bf51139048
-- title:
--   Proposition D.2 — modewise-ancilla process shadow: second moments $\mathcal O_k(m^{\lfloor k/2\rfloor})$, $N=\mathcal O_k(m^{\lfloor k/2\rfloor}\varepsilon_M^{-2}\log\frac{2m}\delta)$
-- statement:
--   For every $\varepsilon_M>0$ and $\delta\in(0,1)$, with the $m$ idle ancillary modes and the two-mode even preparations and measurements of Appendix D (vertical input pairs with uniform even axes and signs, the target-independent random output pairing, uniform even axes measured on every output block), at every selected time $t$ one common dataset estimates all $M^\eta_{C,D}(t)$, $(C,D)\in\mathcal Q_k$, to uniform accuracy $\varepsilon_M$ with failure probability at most $\delta$ using $N\le C_km^{\lfloor k/2\rfloor}\varepsilon_M^{-2}\log(2m/\delta)$ samples (117); its unbiased single-sample estimators have second moments at most $C_km^{\lfloor k/2\rfloor}$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_k(m^{\lfloor k/2\rfloor}\varepsilon_M^{-2}\log\frac{2m}{\delta})$ → $C_km^{\lfloor k/2\rfloor}\varepsilon_M^{-2}\log(2m/\delta)$ (no polylogarithmic factor); reason: Lemma 5.6 with $|\mathcal Q_k|=\mathcal O_k(m^k)$ gives this bound; brief's declared reading of $\tilde{\mathcal O}_k$ as $\mathcal O_k$
--   - encoding: the target-independent output distribution → uniform on its support `appDPairings m k` (the map from the random choices to pairings is injective with uniform weights); reason: the same law
--   - reading: unbiased single-sample estimators; one common dataset estimates → the estimators are fixed functions of the records, chosen before the generator and the time; reason: an estimator computed from data cannot depend on the unknown generator; the paper's estimator formula does not involve $t$
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition D.2, p. 43

import Mathlib
import Definitions.hex_9b.hex_29.Def_FermiLindbladLearn_Shadow

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Proposition D.2 (Modewise-ancilla process shadow), arXiv:2610.00448v1, p. 43. There is `C_k`
such that, with the experiment of Appendix D (the `m` idle ancillary modes; vertical input pairs
with uniform even axes and signs `(1 + S_bR_b)/4`; the target-independent output pairing drawn
uniformly from its support; uniform even axes measured on every output block), at every time
`t ≥ 0` and for every `L ∈ L_k`: (i) every `M^η_{C,D}(t)`, `(C, D) ∈ 𝒬_k`, has an unbiased
single-sample estimator with second moment at most `C_k m^{⌊k/2⌋}`; (ii) for every `ε_M > 0` and
`δ ∈ (0,1)`, one common dataset of `N ≤ C_k m^{⌊k/2⌋} ε_M^{−2} log(2m/δ)` samples (117) estimates
all `M^η_{C,D}(t)`, `(C, D) ∈ 𝒬_k`, to uniform accuracy `ε_M` with failure probability at most `δ`. -/
theorem proposition_D_2 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m →
      (∀ p ∈ Qk m k, ∃ Xest : PairPair (m + m) → AxisSeed (m + m) → Outcome (m + m) → ℝ,
        ∀ D : Decomp m, IsWitness k D → ∀ t : ℝ, 0 ≤ t →
          ((shotExpect (appDPairs m k) (fun _ => ((appDPairs m k).card : ℝ)⁻¹)
              (evolution (ext m (gen D)) t) Xest : ℝ) : ℂ) = Mcurve (gen D) t p.1 p.2 ∧
          shotExpect (appDPairs m k) (fun _ => ((appDPairs m k).card : ℝ)⁻¹)
              (evolution (ext m (gen D)) t) (fun s a y => Xest s a y ^ 2) ≤
            C * (m : ℝ) ^ (k / 2)) ∧
      ∀ εM δ : ℝ, 0 < εM → 0 < δ → δ < 1 →
        ∃ N : ℕ, (N : ℝ) ≤ C * (m : ℝ) ^ (k / 2) / εM ^ 2 * Real.log (2 * m / δ) ∧
        ∃ est : (Fin N → (PairPair (m + m) × AxisSeed (m + m)) × Outcome (m + m)) →
            Lab m → Lab m → ℂ,
          ∀ D : Decomp m, IsWitness k D → ∀ t : ℝ, 0 ≤ t →
            1 - δ ≤ shotIidProb (appDPairs m k) (fun _ => ((appDPairs m k).card : ℝ)⁻¹)
              (evolution (ext m (gen D)) t) N
              (fun ρ => ∀ p ∈ Qk m k, ‖est ρ p.1 p.2 - Mcurve (gen D) t p.1 p.2‖ ≤ εM) := by sorry

end FermiLindbladLearn
