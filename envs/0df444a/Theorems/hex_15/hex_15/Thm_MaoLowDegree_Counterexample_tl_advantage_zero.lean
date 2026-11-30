-- Prove2me | Theorems.hex_15.hex_15.Thm_MaoLowDegree_Counterexample_tl_advantage_zero
-- name    : MaoLowDegree.Counterexample.tl_advantage_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:39.921415+00:00
-- url     : https://prove2.me/theorems/1515b700-0814-4e8e-8e27-787a85029625
-- title:
--   Exactly uniform marginals give zero low-degree advantage
-- statement:
--   If a graph law $P$ on $n$ vertices has exactly uniform marginals on every set of at most $D$ edges, then its centered low-degree advantage at degree $D$ vanishes:
--   $$\|\mathcal L^{\le D}-1\|_{L^2(Q_n)}=0.$$
--
--   Each Walsh character of degree between $1$ and $D$ has mean zero under $P$, as under $Q_n$, so the projection of the likelihood ratio is the constant $1$ (Corollary 2.7).
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, Corollary 2.7, p.11

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_advantage_zero {n : ℕ} (P : GraphLaw n) (D : ℕ)
    (hP : MarginalUniform P D) : advantage P D = 0 := by sorry

end MaoLowDegree.Counterexample
