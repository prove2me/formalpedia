-- Prove2me | Theorems.hex_40.hex_d8.Thm_AirrW2NonShannonStar_zhang_yeung_4var_entropic
-- name    : AirrW2NonShannonStar.zhang_yeung_4var_entropic
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:28:06.812536+00:00
-- url     : https://prove2.me/theorems/40d87d39-d605-59c4-bcb5-ca6c60cdb7fd
-- title:
--   Zhang–Yeung (1998) 4-Variable Non-Shannon Inequality
-- statement:
--   Warm-up: prove $\mathrm{Ing}(A,B;C,D) + I(A;B\mid C) + I(A;C\mid B) + I(B;C\mid A) \ge 0$ for all finite discrete 4-variable distributions.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-2S971N6HCZ8ZRSK1`](https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-2S971N6HCZ8ZRSK1, https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_a1.hex_a5.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem AirrW2NonShannonStar.zhang_yeung_4var_entropic {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (μ : JointDist4 A B C D) :
    0 ≤ ingleton μ + I_AB_C μ + I_AC_B μ + I_BC_A μ := by sorry
