-- Prove2me | Theorems.hex_35.hex_d8.Thm_FermiLindbladLearn_proposition_E_2
-- name    : FermiLindbladLearn.proposition_E_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:55:05.754295+00:00
-- url     : https://prove2.me/theorems/35d8fd90-c7e4-5511-9251-c01bc499f13d
-- title:
--   Proposition E.2 — lower bound $Q_{\mathrm{evol}}=\Omega(\varepsilon_1^{-2})$, $N=\Omega(t_{\max}^{-2}\varepsilon_1^{-2})$, $T^{\max}_{\mathrm{evol}}=\Omega(t_{\max}^{-1}\varepsilon_1^{-2})$
-- statement:
--   There is an absolute constant $c>0$ such that: fix a nonempty $S\subseteq[m]$ with $|S|\le k$ and $0<\varepsilon_1\le\bar\alpha/4$. Every protocol of Appendix E with evolution time at most $t_{\max}$ per sample that estimates $h_{A_S}=\theta$ to error $\varepsilon_1$ with success probability at least $2/3$ for every member of the family $\mathcal L_\theta=-i[\theta\Gamma_{A_S},\cdot]$, $|\theta|\le\bar\alpha/2$, has $Q_{\mathrm{evol}}\ge c\varepsilon_1^{-2}$; consequently $N\ge c/(t_{\max}^2\varepsilon_1^2)$ and $T^{\max}_{\mathrm{evol}}\ge c/(t_{\max}\varepsilon_1^2)$ (121). Each $\mathcal L_\theta$ is a single local term on $S$ with $h_{A_S}=\theta$ and weighted interaction strength at most $\bar\alpha$; for a singleton $S$ it lies in the geometric class.
--
--   Differences from the source:
--   - encoding: Majorana labels $1,\dots,2m$ on modes $1,\dots,m$, an abstract $2^m$-dimensional CAR representation → 0-indexed labels `Fin (2m)` (mode $j$ carries $2j, 2j+1$) in the published Jordan–Wigner register; reason: every statement is invariant under relabelling and under the choice of CAR representation; same instances
--   - reading: $\Omega(\cdot)$ → one absolute constant $c>0$ fixed before all other quantities; reason: the proof gives $c=1/256$
--   - encoding: protocols of Appendix E with at most $N$ samples → a `FreshProtocol` with exactly $N$ samples (zero-time padding); reason: the padding is the paper's own
--   - encoding: places it in the geometric class → `InLgeo G k r` for every graph $G$ and every $r$; reason: a singleton term has diameter $0$
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Proposition E.2, p. 45

import Mathlib
import Definitions.hex_bd.hex_a1.Def_FermiLindbladLearn_LowerBound
import Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

namespace FermiLindbladLearn

/-- Proposition E.2 (Coefficient lower bound), arXiv:2610.00448v1, p. 45. There is an absolute
`c > 0` (the proof gives `c = 1/256`) such that: fix a nonempty `S ⊆ [m]` with `|S| ≤ k` and
`0 < ε₁ ≤ ᾱ/4`. Every adaptive protocol of Appendix E (evolution time at most `t_max` per sample,
`N` samples) that estimates `h_{A_S} = θ` to error `ε₁` with success probability at least `2/3`
for every member of the family `L_θ = −i[θ Γ_{A_S}, ·]`, `|θ| ≤ ᾱ/2`, has `Q_evol ≥ c ε₁^{−2}`,
hence `N ≥ c/(t_max² ε₁²)` and `T^{max}_evol ≥ c/(t_max ε₁²)` (121). Moreover, each `L_θ` is a single
local term on `S` with `h_{A_S}(L_θ) = θ` and weighted interaction strength at most `ᾱ`, and for a
singleton `S` it lies in the geometric class `L^{geo}_{k,r}` of every graph. -/
theorem proposition_E_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ (m k : ℕ) (S : Finset (Fin m)), S.Nonempty → S.card ≤ k →
      ∀ abar ε1 tmax : ℝ, 0 < ε1 → ε1 ≤ abar / 4 → 0 < tmax →
      (∀ {Ω : Type} [MeasurableSpace Ω] (p : FreshProtocol m Ω), p.Admissible tmax →
        ∀ est : List Ω → ℝ, RealEstMeasurable est →
        (∀ θ : ℝ, |θ| ≤ abar / 2 →
          2 / 3 ≤ freshProb p (hamSuper ((θ : ℂ) • Gam m (Mset S)))
            (fun h => decide (|est h - θ| ≤ ε1))) →
        c / ε1 ^ 2 ≤ Qevol p ∧ c / (tmax ^ 2 * ε1 ^ 2) ≤ (p.N : ℝ) ∧
          c / (tmax * ε1 ^ 2) ≤ Tmaxevol p) ∧
      ∀ θ : ℝ, |θ| ≤ abar / 2 →
        (coeffs (hamSuper ((θ : ℂ) • Gam m (Mset S)))).1 (Mset S) = θ ∧
        ∃ D : Decomp m, gen D = hamSuper ((θ : ℂ) • Gam m (Mset S)) ∧ IsWitness k D ∧
          StrengthLE D abar ∧ (∀ e, e ≠ S → D.term e = 0) ∧
          (S.card = 1 → ∀ (G : SimpleGraph (Fin m)) (r : ℕ),
            InLgeo G k r (hamSuper ((θ : ℂ) • Gam m (Mset S)))) := by sorry

end FermiLindbladLearn
