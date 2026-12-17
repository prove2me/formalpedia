-- Prove2me | Theorems.hex_37.hex_b5.Thm_OAI_NumberTheory_Beal_Cyclic_global_shape_local
-- name    : OAI.NumberTheory.Beal.Cyclic.global_shape_local
-- status  : Open
-- author  : @Tariolle
-- created : 2026-12-17T00:56:20.276486+00:00
-- url     : https://prove2.me/theorems/37b546e2-1acb-55e2-916e-553c3acb024a
-- title:
--   Global cyclic height inequality for the cyclic local predicate
-- statement:
--   The global cyclic height inequality holds for the cyclic local predicate:
--
--   $$\operatorname{Global}(\operatorname{Local}).$$
--
--   Explicitly: for every shape $s$ (square or hexagonal), every root $w$ of $s$, every inverse-stable finite set $R\subset\overline{\mathbb Q}$ avoiding $0,\pm1$ and every nonempty finite family $(a_i,b_i)$ with $a_i/b_i\in R$, archimedean size at most $A$, and local data $d_i$ satisfying the cyclic local predicate at every prime with $|I|\,g(p)\le\sum_i(d_i+\operatorname{padMin})$ and $9+\sum_p\mathrm{cap}(p)\log p\le A$, one has
--
--   $$\sum_p g(p)\log p\le A+\delta_s+\max\Bigl(0,\log\frac{n_s|R|}{2}+\operatorname{budget}(q)\Bigr).$$
--
--   In the source this is `global_of_spectral Spectral.inequality localBridge`: it follows from the spectral inequality of the cyclic method and the local bridge between jet estimates and spectral flags. It is the only analytic input of the Brocard reduction: together with explicit local estimates it bounds every solution of $n!+1=m^2$ by $n<10^6$.
--
--   **Formalization Note** The statement is exactly the Prop `Global Shape.Local` of the source library, whose definitions are published verbatim as platform definitions.
-- source:
--   F. Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture, https://arxiv.org/abs/2612.26449, Proposition 2 (hexagonal instance, attributed to OpenAI). Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Bridge.lean#L35 (global_of_spectral, from Spectral.inequality and localBridge); statement: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean#L38-L59; used as brocard_global in https://github.com/Tariolle/brocard-ramanujan/blob/8b32ea8c3760efc3223aad0cb3e71935fa5222fc/lean/BrocardBound.lean#L11

import Definitions.hex_6a.hex_b5.Def_OAI_NumberTheory_Beal_Cyclic_Global
import Definitions.hex_8f.hex_3f.Def_OAI_NumberTheory_Beal_Cyclic_Local

open OAI.NumberTheory.Beal.Cyclic

theorem OAI.NumberTheory.Beal.Cyclic.global_shape_local : Global Shape.Local := by sorry
