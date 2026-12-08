-- Prove2me | Theorems.hex_40.hex_72.Thm_FermiLindbladLearn_corollary_6_9
-- name    : FermiLindbladLearn.corollary_6_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:11.815576+00:00
-- url     : https://prove2.me/theorems/4072ab78-731b-54cf-9d90-30104d0da678
-- title:
--   Corollary 6.9 — exponential tails on a periodic lattice: entrywise and diamond recovery with polylogarithmic overhead
-- statement:
--   Let $\mathcal L$ admit a decomposition as in Definition 6.8 on the known nearest-neighbour mode graph $G=(\mathbb Z/M\mathbb Z)^D$, $m=M^D$. Fix $\delta\in(0,1)$, $0<\varepsilon_\chi\le\bar\alpha$, $0<\varepsilon_\diamond\le m\bar\alpha$. There is $C=C(k,D,\mu)>0$ such that, with $R_\chi=\lceil C\log(e+\bar\alpha/\varepsilon_\chi)\rceil$, $R_\diamond=\lceil C\log(e+m\bar\alpha/\varepsilon_\diamond)\rceil$ and $4\max\{R_\chi,R_\diamond\}+3<M/2$, and with the pair-block access of Proposition 6.3, nonadaptive protocols using only system modes and even preparations and measurements, with no control and evolution times at most $(4k\bar\alpha)^{-1}$, estimate all canonical coefficients to entrywise error $\varepsilon_\chi$, or return a valid generator with interaction range at most $R_\diamond$ and diamond error at most $\varepsilon_\diamond$, using respectively $N_{\mathrm{coeff}}\le C\bar\alpha^2\varepsilon_\chi^{-2}\log(2m/\delta)(1+\log(1+\bar\alpha/\varepsilon_\chi))^C$ (75) and $N_\diamond\le C\bar\alpha^2m^2\varepsilon_\diamond^{-2}\log(2m/\delta)(1+\log(1+m\bar\alpha/\varepsilon_\diamond))^C$ (76) samples, each with probability at least $1-\delta$.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\tilde{\mathcal O}_{\mathrm{params}}(f)$ → $C\,f\,(1+\log(1+\bar\alpha/\varepsilon_\chi\text{ (resp. }m\bar\alpha/\varepsilon_\diamond)))^C$ with one constant $C$ depending only on the subscript parameters, fixed before all other quantities; reason: standing assumption S8 of the brief: the theorem says $\tilde{\mathcal O}$ hides polylogarithmic interpolation factors (Proposition F.3's degree, which grows with the accuracy ratio) and constants fixed by the displayed parameters
--   - reading: $\log(m/\delta)$ → $\log(2m/\delta)$; reason: standing assumption S9: at $m=1$, $\delta\to1$ the printed factor tends to $0$ and would force zero samples, which no protocol achieves; $\log(2m/\delta)\le 2\log(m/\delta)$ once $m/\delta\ge2$
--   - reading: nonadaptive protocols using only system modes and even preparations and measurements (pair-block access on the marker blocks of Appendix C) → a `Protocol` (a fixed list of samples whose settings are drawn independently and uniformly from finite seed sets, Born-rule outcomes under the evolution, a classical output map), chosen before the unknown generator, all of whose settings satisfy `PairBlockSetting` and `BlocksWithin` the sets of torus diameter at most $5R+3$ ($R=R_\chi$, resp. $R_\diamond$), the diameter bound of the marker blocks constructed in Appendix C (p. 41); reason: Assumptions 5.1 and 5.4 made explicit; the paper's protocols use finite uniform randomness and fixed per-sample times, so they are of this form
--   - encoding: all evolution times lie in $[0,(4k\bar\alpha)^{-1}]$, no control during evolution → `P.TimesIn (4kᾱ)⁻¹`; each sample of a `Protocol` is one uninterrupted evolution for its preassigned time; reason: same requirement
--   - encoding: $\mathcal L$ admits a decomposition as in Definition 3.1 (fixed, not supplied) → a decomposition `D : Decomp m` quantified after the protocol, with `gen D` the generator; reason: the learner never sees the decomposition: it is universally quantified after the protocol (quantifier order S7)
--   - encoding: the nearest-neighbour graph $(\mathbb Z/M\mathbb Z)^D$ on the $m=M^D$ modes → `torusGraph M D ι` for an arbitrary bijection `ι` of the modes with the sites; reason: every labelling of the modes by sites is covered
--   - encoding: valid generator with interaction range at most $R_\diamond$ → `InLgeo (torusGraph M D ι) k R_◇`; reason: valid local PSD decomposition with term diameters at most $R_\diamond$
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Corollary 6.9, p. 24

import Mathlib
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry
import Definitions.hex_f4.hex_2a.Def_FermiLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 6.9 (Exponential tails on a periodic lattice), arXiv:2610.00448v1, p. 24. Fix `k`,
`D ≥ 1` and `μ > 0`. There is `C = C(k, D, μ) > 0` such that on the known nearest-neighbour mode
graph `G = (ℤ/Mℤ)^D` (`m = M^D` modes), for `δ ∈ (0,1)`, `0 < ε_χ ≤ ᾱ`, `0 < ε_◇ ≤ mᾱ`,
`R_χ = ⌈C log(e + ᾱ/ε_χ)⌉`, `R_◇ = ⌈C log(e + mᾱ/ε_◇)⌉` and `4 max{R_χ, R_◇} + 3 < M/2`, there are
nonadaptive protocols using only system modes, even pair-block preparations and measurements on
blocks of diameter at most `5R + 3` (`R = R_χ`, resp. `R_◇`: the marker blocks of Appendix C), no
control and evolution times at most `(4kᾱ)^{−1}`, such that for every `L` with a decomposition as
in Definition 6.8 (parameters `ᾱ, μ`), with probability at least `1 − δ`, the first estimates all
canonical coefficients to entrywise error `ε_χ` using
`N_coeff ≤ C ᾱ² ε_χ^{−2} log(2m/δ) (1 + log(1 + ᾱ/ε_χ))^C` samples (75), and the second returns a
valid generator of interaction range at most `R_◇` with `‖L̂ − L‖_◇ ≤ ε_◇` using
`N_◇ ≤ C ᾱ² m² ε_◇^{−2} log(2m/δ) (1 + log(1 + mᾱ/ε_◇))^C` samples (76). -/
theorem corollary_6_9 (k Dd : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ Dd) (μ : ℝ) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 1 ≤ M → ∀ ι : Fin (M ^ Dd) ≃ (Fin Dd → ZMod M),
      ∀ abar δ εχ εd : ℝ, 0 < abar → 0 < δ → δ < 1 → 0 < εχ → εχ ≤ abar → 0 < εd →
        εd ≤ (M ^ Dd : ℕ) * abar →
        4 * max ⌈C * Real.log (Real.exp 1 + abar / εχ)⌉₊
            ⌈C * Real.log (Real.exp 1 + (M ^ Dd : ℕ) * abar / εd)⌉₊ + 3 < (M : ℝ) / 2 →
        (∃ P : Protocol (M ^ Dd) (CoeffArray (M ^ Dd)), P.Uses (fun s => PairBlockSetting s ∧
            BlocksWithin {W | DiamLE (torusGraph M Dd ι) W
              (5 * ⌈C * Real.log (Real.exp 1 + abar / εχ)⌉₊ + 3)} s) ∧
          P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 / εχ ^ 2 * Real.log (2 * (M ^ Dd : ℕ) / δ) *
            (1 + Real.log (1 + abar / εχ)) ^ C ∧
          ∀ D : Decomp (M ^ Dd), IsWitness k D → ExpTail (torusGraph M Dd ι) D abar μ →
            1 - δ ≤ succProb P (gen D) (fun x => CoeffClose k εχ x (coeffs (gen D)))) ∧
        (∃ P : Protocol (M ^ Dd) (SOp (M ^ Dd)), P.Uses (fun s => PairBlockSetting s ∧
            BlocksWithin {W | DiamLE (torusGraph M Dd ι) W
              (5 * ⌈C * Real.log (Real.exp 1 + (M ^ Dd : ℕ) * abar / εd)⌉₊ + 3)} s) ∧
          P.TimesIn (4 * k * abar)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * ((M ^ Dd : ℕ) : ℝ) ^ 2 / εd ^ 2 *
            Real.log (2 * (M ^ Dd : ℕ) / δ) * (1 + Real.log (1 + (M ^ Dd : ℕ) * abar / εd)) ^ C ∧
          ∀ D : Decomp (M ^ Dd), IsWitness k D → ExpTail (torusGraph M Dd ι) D abar μ →
            1 - δ ≤ succProb P (gen D) (fun Lh =>
              InLgeo (torusGraph M Dd ι) k ⌈C * Real.log (Real.exp 1 + (M ^ Dd : ℕ) * abar / εd)⌉₊ Lh ∧
              diamond (Lh - gen D) ≤ εd)) := by sorry

end FermiLindbladLearn
