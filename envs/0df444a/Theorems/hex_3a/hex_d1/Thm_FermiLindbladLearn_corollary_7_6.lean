-- Prove2me | Theorems.hex_3a.hex_d1.Thm_FermiLindbladLearn_corollary_7_6
-- name    : FermiLindbladLearn.corollary_7_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:46.964764+00:00
-- url     : https://prove2.me/theorems/3ad1ec43-e858-5e0b-a275-9054be4f7402
-- title:
--   Corollary 7.6 — stability to model misspecification $\|\tilde x-x(\mathcal K)\|_\infty\le C_{\mathrm{inv}}(\varepsilon_L+\ell^2\|\mathcal L-\mathcal K\|_\diamond)$
-- statement:
--   Let $\mathcal L$ be the unknown time-independent, parity-covariant Lindbladian governing the experiments. Choose the experimental access of Theorem 6.5, Corollary 7.4 or Remark 7.5, and let $\mathcal K$ satisfy the corresponding model assumptions with weighted strength at most $\bar\alpha$ (including marker separation in the geometric case). Fix $0<\varepsilon_L\le\bar\alpha$ and $\delta\in(0,1)$. Using the polynomial degree $\ell$, sampling times and curve-estimation accuracy of Proposition F.3 with $\beta=0$, allocating failure probability $\delta$ to curve estimation, unthresholded inversion returns canonical coefficient estimates $\tilde x$ with $\|\tilde x-x(\mathcal K)\|_\infty\le C_{\mathrm{inv}}(\varepsilon_L+\ell^2\|\mathcal L-\mathcal K\|_\diamond)$ with probability at least $1-\delta$, where $C_{\mathrm{inv}}=C_{k,r,\Delta}$ for geometric learning and $C_{\mathrm{inv}}=C_km^{k-1}$ for all-to-all learning (ancillary and separate-query access); the curve-estimation sample counts at nominal accuracy $\varepsilon_L$ are unchanged.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - reading: use the degree $\ell$, sampling times and curve accuracy of Proposition F.3 with $\beta=0$; the sample counts at nominal accuracy $\varepsilon_L$ are unchanged → for each access model there are constants and, for all inputs, a degree $\ell\le A(1+\log(1+4k\bar\alpha/\varepsilon_L))$ and a protocol of the access with the nominal sample count ($C\bar\alpha^2\varepsilon_L^{-2}\log(2m/\delta)(1+\log(1+\bar\alpha/\varepsilon_L))^C$ geometric, times $m^{\lfloor k/2\rfloor}$ ancillary, times $m^k$ separate-query) satisfying the bound; reason: the nominal counts are those of Theorem 6.5, Proposition D.2 and Remark 7.5 at derivative accuracy $\varepsilon_L$ (no inversion amplification); $\ell$ is the degree of Proposition F.3 with $1/(T\varepsilon_L)=4k\bar\alpha/\varepsilon_L$
--   - reading: the experimental access of Theorem 6.5, Corollary 7.4 or Remark 7.5 → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy, respectively, `PairBlockSetting` with every block inside an extended block `W(S)` of the marker assignment (`BlocksWithin`), `AncSetting m`, `SepSetting m k`; reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: the model assumptions with marker separation in the geometric case → geometric case: `GeoLocal G k r` and strength for $\mathcal K$'s decomposition with `MarkerPacking G k r X`; all-to-all cases: `IsWitness k` and strength; reason: Assumption 6.1 with term diameters at most $r$ gives the termwise separation of the markers
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 7.6, p. 29

import Mathlib
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 7.6 (Stability to model misspecification), arXiv:2610.00448v1, p. 29. Let `L` be the
unknown time-independent, parity-covariant Lindbladian governing the experiments, and `K` any
comparison generator satisfying the model assumptions of the chosen access with weighted strength
at most `ᾱ` (including marker separation in the geometric case). Fix `0 < ε_L ≤ ᾱ`, `δ ∈ (0,1)`.
The nominal protocol — curve estimation with the degree `ℓ`, times and accuracy of
Proposition F.3 at `β = 0` (nominal sample count at derivative accuracy `ε_L`), followed by
unthresholded inversion — returns canonical coefficient estimates `x̃` with, with probability at
least `1 − δ`, `‖x̃ − x(K)‖_∞ ≤ C_inv(ε_L + ℓ²‖L − K‖_◇)`, where `C_inv = C_{k,r,Δ}` for the
geometric access of Theorem 6.5, and `C_inv = C_k m^{k−1}` for the ancillary access of
Corollary 7.4 and for the separate-query access of Remark 7.5. -/
theorem corollary_7_6 (k r Δ : ℕ) (hk : 1 ≤ k) :
    (∃ C Acon : ℝ, 0 < C ∧ 0 < Acon ∧ ∀ (m : ℕ), 1 ≤ m → ∀ G : SimpleGraph (Fin m),
      MaxDegLE G Δ → ∀ X : Finset (Fin m) → Fin 3 → Fin m, MarkerPacking G k r X →
      ∀ abar εL δ : ℝ, 0 < abar → 0 < εL → εL ≤ abar → 0 < δ → δ < 1 →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ Acon * (1 + Real.log (1 + 4 * k * abar / εL)) ∧
      ∃ P : Protocol m (CoeffArray m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k r S ∧ W = Wblock X S} s) ∧ P.TimesIn (4 * k * abar)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 / εL ^ 2 * Real.log (2 * m / δ) *
          (1 + Real.log (1 + abar / εL)) ^ C ∧
        ∀ L : SOp m, IsLindbladian L → IsParityCov L →
        ∀ DK : Decomp m, GeoLocal G k r DK → StrengthLE DK abar →
          1 - δ ≤ succProb P L (fun x => CoeffClose k
            (C * (εL + (ℓ : ℝ) ^ 2 * diamond (L - gen DK))) x (coeffs (gen DK)))) ∧
    (∃ C Acon : ℝ, 0 < C ∧ 0 < Acon ∧ ∀ (m : ℕ), 1 ≤ m →
      ∀ abar εL δ : ℝ, 0 < abar → 0 < εL → εL ≤ abar → 0 < δ → δ < 1 →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ Acon * (1 + Real.log (1 + 4 * k * abar / εL)) ∧
      ∃ P : Protocol (m + m) (CoeffArray m), P.Uses (AncSetting m) ∧
        P.TimesIn (4 * k * abar)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (m : ℝ) ^ (k / 2) / εL ^ 2 * Real.log (2 * m / δ) *
          (1 + Real.log (1 + abar / εL)) ^ C ∧
        ∀ L : SOp m, IsLindbladian L → IsParityCov L →
        ∀ DK : Decomp m, IsWitness k DK → StrengthLE DK abar →
          1 - δ ≤ succProb P (ext m L) (fun x => CoeffClose k
            (C * (m : ℝ) ^ (k - 1) * (εL + (ℓ : ℝ) ^ 2 * diamond (L - gen DK))) x
              (coeffs (gen DK)))) ∧
    (∃ C Acon : ℝ, 0 < C ∧ 0 < Acon ∧ ∀ (m : ℕ), 1 ≤ m →
      ∀ abar εL δ : ℝ, 0 < abar → 0 < εL → εL ≤ abar → 0 < δ → δ < 1 →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ Acon * (1 + Real.log (1 + 4 * k * abar / εL)) ∧
      ∃ P : Protocol (m + 1) (CoeffArray m), P.Uses (SepSetting m k) ∧
        P.TimesIn (4 * k * abar)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (m : ℝ) ^ k / εL ^ 2 * Real.log (2 * m / δ) *
          (1 + Real.log (1 + abar / εL)) ^ C ∧
        ∀ L : SOp m, IsLindbladian L → IsParityCov L →
        ∀ DK : Decomp m, IsWitness k DK → StrengthLE DK abar →
          1 - δ ≤ succProb P (ext 1 L) (fun x => CoeffClose k
            (C * (m : ℝ) ^ (k - 1) * (εL + (ℓ : ℝ) ^ 2 * diamond (L - gen DK))) x
              (coeffs (gen DK)))) := by sorry

end FermiLindbladLearn
