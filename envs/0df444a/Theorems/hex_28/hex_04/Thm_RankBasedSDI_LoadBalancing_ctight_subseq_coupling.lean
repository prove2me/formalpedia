-- Prove2me | Theorems.hex_28.hex_04.Thm_RankBasedSDI_LoadBalancing_ctight_subseq_coupling
-- name    : RankBasedSDI.LoadBalancing.ctight_subseq_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:15.213335+00:00
-- url     : https://prove2.me/theorems/2804119b-96c1-5898-a3d1-18069712c7ad
-- title:
--   C-tightness gives a coupling-convergent subsequence (Prokhorov + Skorokhod)
-- statement:
--   **C-tight sequences have almost surely convergent Skorokhod representations along a subsequence.**
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space and let $Z^n=(Z^n(t))_{t\ge 0}$, $n\in\mathbb N$, be $\mathbb R^m$-valued processes such that
--
--   1. for every $t\ge 0$ the random vector $Z^n(t)$ is (almost everywhere) measurable;
--   2. almost surely, every coordinate of $t\mapsto Z^n(t)$ is càdlàg on $[0,\infty)$;
--   3. the sequence $(Z^n)$ is $C$-tight: it is tight in $D(\mathbb R_+,\mathbb R^m)$ and every subsequential weak limit has continuous paths.
--
--   Then there exist a strictly increasing $\psi:\mathbb N\to\mathbb N$, a probability space $(\Omega',\mathcal F',P')$ and a process $Z$ on it whose paths are continuous on $[0,\infty)$ for every $\omega$, such that $Z^{\psi(k)}\Rightarrow Z$ in the strong (coupling) sense: on a further probability space $(\Omega'',\mathcal F'',P'')$ there are processes $Y^k$ and $Y$ with
--
--   $$
--   \operatorname{Law}(Y^k)=\operatorname{Law}(Z^{\psi(k)})\ \text{(eventually)},\qquad \operatorname{Law}(Y)=\operatorname{Law}(Z),
--   $$
--
--   all paths of every $Y^k$ càdlàg, and almost surely
--
--   $$
--   \sup_{0\le s\le t}\ \|Y^k(s)-Y(s)\|_1\ \longrightarrow\ 0\qquad\text{for every } t\ge 0 .
--   $$
--
--   This combines Prokhorov's theorem on the Polish space $D(\mathbb R_+,\mathbb R^m)$ with the Skorokhod representation theorem, together with the fact that $J_1$-convergence to a continuous limit is locally uniform convergence. It is the first step in the proof of Proposition 4.1(iii) of Atar–Ichiba, where the tightness of part (i) is turned into a convergent subsequence.
--
--   **Formalization Note** Laws of processes are compared as laws of the path maps $\omega\mapsto (Z(\omega,t))_{t\in\mathbb R_{\ge 0}}$ on the product σ-algebra (`IdentDistrib` of paths indexed by `ℝ≥0`); the coupling convergence is the mission's `CouplingConverges`, and $C$-tightness is the mission's `IsCTight` (compact containment at each time plus the modulus-of-continuity condition, Jacod–Shiryaev VI.3.26).
-- source:
--   Jacod–Shiryaev, Limit Theorems for Stochastic Processes, 2nd ed., Prop. VI.3.26 and Cor. VI.3.33; Billingsley, Convergence of Probability Measures, 2nd ed., Thm 5.1 (Prokhorov) and Thm 6.7 (Skorokhod representation); used in Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(iii)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem ctight_subseq_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} (Z : ℕ → Ω → ℝ → Fin m → ℝ)
    (hmeas : ∀ n (t : ℝ≥0), AEMeasurable (fun ω => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, ∀ i : Fin m, IsCadlag (fun t => Z n ω t i))
    (hct : IsCTight P Z) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (Zlim : Ω' → ℝ → Fin m → ℝ), IsProbabilityMeasure P' ∧
      (∀ ω (i : Fin m), ContinuousOn (fun t => Zlim ω t i) (Set.Ici 0)) ∧
      CouplingConverges P P' (fun k => Z (ψ k)) Zlim := by sorry

end RankBasedSDI.LoadBalancing
