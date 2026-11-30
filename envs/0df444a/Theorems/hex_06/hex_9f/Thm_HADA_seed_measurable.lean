-- Prove2me | Theorems.hex_06.hex_9f.Thm_HADA_seed_measurable
-- name    : HADA.seed_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:01.629799+00:00
-- url     : https://prove2.me/theorems/069f3d81-6a62-53ec-a555-f7bd4dd76042
-- title:
--   Every function of the seed is measurable
-- statement:
--   Every function from the countable discrete seed space $(\mathbb Z^M)^C$ to a measurable space is measurable.
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Theorem 3.8, p.25

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

theorem seed_measurable (C : Type) [Fintype C] (M : ℕ) {β : Type} [MeasurableSpace β]
    (f : (C → Fin M → ℤ) → β) : Measurable f := by sorry

end HADA
