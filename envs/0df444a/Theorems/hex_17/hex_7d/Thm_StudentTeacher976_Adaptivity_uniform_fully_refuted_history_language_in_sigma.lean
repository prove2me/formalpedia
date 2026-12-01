-- Prove2me | Theorems.hex_17.hex_7d.Thm_StudentTeacher976_Adaptivity_uniform_fully_refuted_history_language_in_sigma
-- name    : StudentTeacher976.Adaptivity.uniform_fully_refuted_history_language_in_sigma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:10:48.499547+00:00
-- url     : https://prove2.me/theorems/177d6fa9-390a-557c-bf30-b7e546541fb9
-- title:
--   Fully refuted legal histories give a next-level existential language
-- statement:
--   Fix a hierarchy level $i$, an efficient test predicate $\varphi(x,y,z)$ whose triple-encoding language lies in $\Delta_{i+1}^p$, a polynomial reply width $c$, polynomial-time round and query functions $r,q$, and a uniform causal student $f$. On every legal prefix within budget, assume that the student outputs the prescribed number of candidates. No winning or totality premise is imposed.
--
--   The language of inputs admitting a fully refuted complete legal history lies in the next existential hierarchy level:
--
--   $$
--   \begin{gathered}
--   L=\{x:\exists H\text{ legal of length }r(\max(1,|x|)),\\
--   \forall t<r(\max(1,|x|))\;\forall j<q(\max(1,|x|)),\\
--   \neg\varphi(x,f(x,t,H_{<t})_j,H_{t,j})\},
--   \qquad L\in\Sigma_{i+1}^p.
--   \end{gathered}
--   $$
--
--   A legal history has the prescribed number of replies in each batch, each of exact length $c(|x|)$. Effective resources use their length-one values at the empty input. Zero-width replies and zero resource values are allowed.
--
--   The history is a polynomial-size certificate of operational failure on an input. The result concerns existence of such certificates, and does not produce a same-level refutation-search algorithm or alter the assigned separation theorem.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 polynomial reply widths, causal students and universal-history winning disjunction; Section3.1 pp20–21 actual-run simulation. Derived next-level certificate language for the negation of the per-input universal-history disjunction. Bounded existential closure uses Arora–Barak, Computational Complexity, web draft https://theory.cs.princeton.edu/complexity/phchap.pdf, Section5.2 Definition5.4, printed p93, PDF p5.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_fully_refuted_history_language_in_sigma (i : ℕ) (test : Word → Word → Word → Prop)
    (heff : {s | ∃ x y z,s=tup [x,y,z] ∧ test x y z}∈Delta i) (c : Polynomial ℕ)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (f x t H).length=resource q x.length) :
    {x : Word | ∃ H : List (List Word),
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
