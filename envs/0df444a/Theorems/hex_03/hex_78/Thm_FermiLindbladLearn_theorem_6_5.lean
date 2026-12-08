-- Prove2me | Theorems.hex_03.hex_78.Thm_FermiLindbladLearn_theorem_6_5
-- name    : FermiLindbladLearn.theorem_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:37.533485+00:00
-- url     : https://prove2.me/theorems/0378d0d6-b032-5a67-bfee-7387c14829d7
-- title:
--   Theorem 6.5 — geometric fermionic Lindbladian learning: entrywise $\varepsilon_\chi$ and valid $\hat{\mathcal L}\in\mathbb L^{\mathrm{geo}}_{k,r}$ with diamond error $\varepsilon_\diamond$
-- statement:
--   Fix $k$, $r$ and $\delta\in(0,1)$. Let $G$ be a known graph of maximum degree $\Delta$, and suppose $\mathcal L$ admits a decomposition as in Definition 3.1 with $|e|\le k$, $\mathrm{diam}_G(e)\le r$ and $\alpha(\{\mathcal L_e\})\le\bar\alpha$. The learner receives $k$, $r$ and $\bar\alpha>0$, but neither the decomposition nor the nonzero coefficient locations; a marker assignment satisfying Assumption 6.1 is known, and the pair-block operations of Proposition 6.3 are available. There is a constant $C=C(k,r,\Delta)$ such that a nonadaptive protocol using only local even preparations and measurements on modes of the system has the following guarantees: for $0<\varepsilon_\chi\le\bar\alpha$ it estimates all induced Hamiltonian coefficients $h_A$ and Kossakowski entries $G_{A,B}$ to entrywise error $\varepsilon_\chi$ using $N\le C\bar\alpha^2\varepsilon_\chi^{-2}\log(2m/\delta)(1+\log(1+\bar\alpha/\varepsilon_\chi))^C$ samples (69); for $0<\varepsilon_\diamond\le m\bar\alpha$ it returns a valid $\hat{\mathcal L}\in\mathbb L^{\mathrm{geo}}_{k,r}$ with $\|\hat{\mathcal L}-\mathcal L\|_\diamond\le\varepsilon_\diamond$ using $N\le C\bar\alpha^2m^2\varepsilon_\diamond^{-2}\log(2m/\delta)(1+\log(1+m\bar\alpha/\varepsilon_\diamond))^C$ samples (70). Each guarantee holds with probability at least $1-\delta$. All evolution times lie in $[0,(4k\bar\alpha)^{-1}]$ and no control is applied during evolution.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+\bar\alpha/\varepsilon_\chi\text{ (resp. }m\bar\alpha/\varepsilon_\diamond)))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - reading: a nonadaptive protocol using only local even preparations and measurements on modes of the system (pair-block operations of Proposition 6.3) → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `PairBlockSetting` and `BlocksWithin` the extended blocks `W(S) = S ∪ X₁(S) ∪ X₂(S) ∪ X₃(S)` of the regions of the marker assignment (so every block is local); reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - reading: a marker assignment satisfying Assumption 6.1 is known or constructible from $G$ → the marker assignment `X` is an input quantified before the protocol, with `MarkerPacking G k r X`; the degree bound is `MaxDegLE G Δ`; reason: known or constructible means the learner has it; quantifying over every admissible assignment covers both
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - encoding: estimates all induced coefficients $h_A$, $G_{A,B}$ → `CoeffClose k ε_χ` on all nonempty parity-compatible indices with $|\mathrm{supp}_f|\le k$, with the canonical coefficients (19)–(20) of $\mathcal L$; reason: the canonical coefficients are the $h$, $G$ of (14)–(15) and are determined by $\mathcal L$
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Theorem 6.5, p. 21

import Mathlib
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 6.5 (Geometric fermionic Lindbladian learning), arXiv:2610.00448v1, p. 21. Fix `k`,
`r` and the degree bound `Δ`. There is a constant `C = C(k, r, Δ)` such that for every known graph
`G` on `m` modes of maximum degree at most `Δ`, every known marker assignment satisfying
Assumption 6.1, every supplied `ᾱ > 0` and every `δ ∈ (0,1)`:
* for `0 < ε_χ ≤ ᾱ` there is a nonadaptive protocol using only local even (pair-block and
  singleton-parity) preparations and measurements on modes of the system, every prepared or
  measured block lying inside an extended block `W(S)` of the marker assignment, evolution times in
  `[0, (4kᾱ)^{−1}]` and `N ≤ C ᾱ² ε_χ^{−2} log(2m/δ) (1 + log(1 + ᾱ/ε_χ))^C` samples (69), which, for
  every `L` admitting a decomposition (Definition 3.1) with `|e| ≤ k`, `diam_G(e) ≤ r` and
  `α({L_e}) ≤ ᾱ` (neither the decomposition nor the coefficient locations are supplied), estimates
  all canonical coefficients `h_A`, `G_{A,B}` to entrywise error `ε_χ` with probability at least
  `1 − δ`;
* for `0 < ε_◇ ≤ mᾱ` there is such a protocol with
  `N ≤ C ᾱ² m² ε_◇^{−2} log(2m/δ) (1 + log(1 + mᾱ/ε_◇))^C` samples (70) whose output is, with
  probability at least `1 − δ`, a valid `L̂ ∈ L^{geo}_{k,r}` with `‖L̂ − L‖_◇ ≤ ε_◇`. -/
theorem theorem_6_5 (k r Δ : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ G : SimpleGraph (Fin m), MaxDegLE G Δ →
      ∀ X : Finset (Fin m) → Fin 3 → Fin m, MarkerPacking G k r X →
      ∀ abar δ : ℝ, 0 < abar → 0 < δ → δ < 1 →
      (∀ εχ : ℝ, 0 < εχ → εχ ≤ abar →
        ∃ P : Protocol m (CoeffArray m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k r S ∧ W = Wblock X S} s) ∧ P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 / εχ ^ 2 * Real.log (2 * m / δ) *
            (1 + Real.log (1 + abar / εχ)) ^ C ∧
          ∀ D : Decomp m, GeoLocal G k r D → StrengthLE D abar →
            1 - δ ≤ succProb P (gen D) (fun x => CoeffClose k εχ x (coeffs (gen D)))) ∧
      (∀ εd : ℝ, 0 < εd → εd ≤ m * abar →
        ∃ P : Protocol m (SOp m), P.Uses (fun s => PairBlockSetting s ∧
          BlocksWithin {W | ∃ S, IsRegion G k r S ∧ W = Wblock X S} s) ∧ P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * (m : ℝ) ^ 2 / εd ^ 2 * Real.log (2 * m / δ) *
            (1 + Real.log (1 + m * abar / εd)) ^ C ∧
          ∀ D : Decomp m, GeoLocal G k r D → StrengthLE D abar →
            1 - δ ≤ succProb P (gen D) (fun Lh => InLgeo G k r Lh ∧ diamond (Lh - gen D) ≤ εd)) := by sorry

end FermiLindbladLearn
