-- Prove2me | Theorems.hex_3d.hex_2c.Thm_HADA_seed_measurableSet
-- name    : HADA.seed_measurableSet
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:02.529654+00:00
-- url     : https://prove2.me/theorems/3d2c5caf-3c60-52a5-b068-aceb0f722ac9
-- title:
--   Every set of seeds is measurable
-- statement:
--   The seed space $(\mathbb Z^M)^C$, with $C$ finite, is countable and carries the product of the discrete $\sigma$-algebras; every subset of it is measurable.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Theorem 3.8, p.25

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- Every set of seeds is measurable (the seed space is countable and discrete). -/
theorem seed_measurableSet (C : Type) [Fintype C] (M : ℕ) (A : Set (C → Fin M → ℤ)) :
    MeasurableSet A := by sorry

end HADA
