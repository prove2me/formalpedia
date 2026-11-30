-- Prove2me | Theorems.hex_46.hex_dd.Thm_HADA_vecMeas_singleton
-- name    : HADA.vecMeas_singleton
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:02.050201+00:00
-- url     : https://prove2.me/theorems/46dd277f-a984-59ce-9838-d2aab35b14bc
-- title:
--   Mass of a single noise vector
-- statement:
--   The law $\nu_{M,\sigma}$ of a vector of $M$ independent discrete Laplace coordinates gives each vector $\eta\in\mathbb Z^M$ the mass
--   $$\nu_{M,\sigma}(\{\eta\})=\prod_{i<M}p_\sigma(\eta_i).$$
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Definition 2.2, p.12

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

theorem vecMeas_singleton (M : ℕ) (σ : ℝ) (η : Fin M → ℤ) :
    vecMeas M σ {η} = ∏ i, dlap σ (η i) := by sorry

end HADA
