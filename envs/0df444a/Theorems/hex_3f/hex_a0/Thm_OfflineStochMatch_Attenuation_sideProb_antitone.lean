-- Prove2me | Theorems.hex_3f.hex_a0.Thm_OfflineStochMatch_Attenuation_sideProb_antitone
-- name    : OfflineStochMatch.Attenuation.sideProb_antitone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:08:25.709271+00:00
-- url     : https://prove2.me/theorems/3fa0f864-4451-5847-a531-f4e2ef9c3b07
-- title:
--   $x\mapsto\mathrm{sideProb}_r(x)$ is non-increasing on $[0,1]$ with values in $[0,1]$
-- statement:
--   Let $G=(V,E)$ be a finite graph, $e$ an edge, $r$ a vertex, and $E(r)=\delta(r)\setminus\{e\}$. Let $p_f,y_f\in[0,1]$ for every edge $f$, and let the attenuation probabilities $a_f=\tilde a(p_fy_f)$ lie in $[0,1]$. Let $\mathrm{sideProb}_r(x)$ be the one-sided relaxed probability of the SideProb definition file. Each edge of $E(r)$ arrives before $e$ independently with probability $x$, and the event asks that no early edge is probed successfully and that fewer than $t_r$ early edges are probed.
--
--   Then for all $0\le x\le x'\le 1$,
--
--   $$0\;\le\;\mathrm{sideProb}_r(x')\;\le\;\mathrm{sideProb}_r(x)\;\le\;1 .$$
--
--   In words, $x\mapsto \mathrm{sideProb}_r(x)$ is a non-increasing function from $[0,1]$ into $[0,1]$. The event is monotone decreasing in the set of edges that arrive early, so more arrivals can only hurt.
--
--   This is the property used when $x\mapsto\Pr[Q_0(v)<t_v\mid\pi(e)=x]$ serves as the non-increasing weight $\lambda$ of Proposition 1, in the proof of Lemma 6 on p. 15 of the paper. It is needed for every argument that compares $\int_0^1 \mathrm{sideProb}_u\,\mathrm{sideProb}_v$ with a product of explicit functions.
--
--   **Formalization Note.** The hypothesis on $a_f$ holds for both attenuation functions $e^{-z/2}$ and $1-z/2$ on $[0,1]$; it is stated in this general form for reuse.
-- source:
--   Brubach, Grammel, Ma, MacRury, Srinivasan, Improved Guarantees for Offline Stochastic Matching via New Ordered Contention Resolution Schemes, arXiv:2106.06892v3, §3.2.2 p. 15, proof of Lemma 6: 'The function λ(x) := e^{-y(E1(v))} Pr[Q0(v) < tv | π(e) = x] is non-negative and non-increasing', here for the one-sided relaxed probability with fractional p_f

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting
import Definitions.hex_4a.hex_dc.Def_OfflineStochMatch_Attenuation_SideProb

namespace OfflineStochMatch.Attenuation

theorem sideProb_antitone {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdmondsMatching65.Polyhedron.Graph V E) (p y : E → ℝ) (t : V → ℕ∞) (aT : ℝ → ℝ)
    (hp : ∀ f, 0 ≤ p f ∧ p f ≤ 1) (hy : ∀ f, 0 ≤ y f ∧ y f ≤ 1)
    (ha : ∀ f, 0 ≤ attProb aT p y f ∧ attProb aT p y f ≤ 1) (e : E) (r : V)
    (x x' : ℝ) (hx : 0 ≤ x) (hxx' : x ≤ x') (hx' : x' ≤ 1) :
    0 ≤ sideProb G p t y aT e r x' ∧ sideProb G p t y aT e r x' ≤ sideProb G p t y aT e r x ∧
      sideProb G p t y aT e r x ≤ 1 := by sorry

end OfflineStochMatch.Attenuation
