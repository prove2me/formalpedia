-- Prove2me | Theorems.hex_0e.hex_e4.Thm_OAI_Release075_Discrete_Path_integral_form_quadratic
-- name    : OAI.Release075.Discrete.Path.integral_form_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T08:29:16.446335+00:00
-- url     : https://prove2.me/theorems/0ee46d9a-36d8-4ad7-ba46-d6076c498163
-- title:
--   The tent form integrates quadratically along a geodesic
-- statement:
--   Let $d$ be a metric on $V$ with values in $\mathbb N$. A discrete path from $a$ to $b$ has length $n$ and points $p_0=a,\dots,p_n=b$ with consecutive points at distance $\le1$; it is geodesic if $n=d(a,b)$. Let $p$ be a geodesic from $a$ to $b$, $o=p_t$ a point on it with $d(o,b)\ge T$, and $\omega$ the tent form with centre $o$, base point $a$ and radius $T$:
--   $$
--   \omega(x,y)=(\tau(x)+\tau(y))(d(a,y)-d(a,x)),\quad\tau(x)=\max(0,T-d(o,x)).
--   $$
--   Then
--   $$
--   \Bigl\lfloor\tfrac T2\Bigr\rfloor^2\le\int_p\omega .
--   $$
--
--   Combined with a linear bound on such integrals over closed paths, this forces bypasses to be long.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Hyperbolic/DiscreteMetric.lean#L394-L437

import Mathlib
import Definitions.hex_18.hex_ee.Def_TorsionFreeHyperbolic
import Definitions.hex_d0.hex_e3.Def_OAI_GroupTheory_Hyperbolic_MatrixRank
import Definitions.hex_cb.hex_ba.Def_OAI_GroupTheory_Hyperbolic_Incidence
import Definitions.hex_5a.hex_e3.Def_OAI_GroupTheory_Hyperbolic_Presentation
import Definitions.hex_50.hex_cc.Def_OAI_GroupTheory_Hyperbolic_WordPaths
import Definitions.hex_ba.hex_8d.Def_OAI_GroupTheory_Hyperbolic_PermutationCycles
import Definitions.hex_88.hex_ee.Def_OAI_GroupTheory_Hyperbolic_Planarity
import Definitions.hex_ba.hex_45.Def_OAI_GroupTheory_Hyperbolic_RePairing
import Definitions.hex_a2.hex_4b.Def_OAI_GroupTheory_Hyperbolic_TriangleFilling
import Definitions.hex_ff.hex_17.Def_OAI_GroupTheory_Hyperbolic_Words
import Definitions.hex_8b.hex_10.Def_OAI_GroupTheory_Hyperbolic_Dipoles
import Definitions.hex_78.hex_fa.Def_OAI_GroupTheory_Hyperbolic_Ribbons
import Definitions.hex_83.hex_f0.Def_OAI_GroupTheory_Hyperbolic_Links
import Definitions.hex_53.hex_c2.Def_OAI_GroupTheory_Hyperbolic_LiftedFilling
import Definitions.hex_af.hex_93.Def_OAI_GroupTheory_Hyperbolic_Spheres
import Definitions.hex_2d.hex_ed.Def_OAI_GroupTheory_Hyperbolic_FullFilling
import Definitions.hex_98.hex_68.Def_OAI_GroupTheory_Hyperbolic_FullGluing
import Definitions.hex_d9.hex_ec.Def_OAI_GroupTheory_Hyperbolic_Chains
import Definitions.hex_b9.hex_80.Def_OAI_GroupTheory_Hyperbolic_CyclicAction
import Definitions.hex_05.hex_4f.Def_OAI_GroupTheory_Hyperbolic_FullChains
import Definitions.hex_b1.hex_9b.Def_OAI_GroupTheory_Hyperbolic_BasedWords
import Definitions.hex_57.hex_7d.Def_OAI_GroupTheory_Hyperbolic_DiscreteMetric

open OAI OAI.Release075 OAI.Release075.Discrete OAI.Release075.Discrete.Path
variable {V : Type} {M : Metric V}
variable {a b c d e f : V}

theorem OAI.Release075.Discrete.Path.integral_form_quadratic (p : Path M a b) (hp : p.Geodesic) {t T : ℕ}
    (ht : t ≤ p.length) (hend : T ≤ M.dist (p.point t) b) :
    ((T/2:ℕ):ℤ)^2 ≤ p.integral (M.form (p.point t) a T) := by sorry
