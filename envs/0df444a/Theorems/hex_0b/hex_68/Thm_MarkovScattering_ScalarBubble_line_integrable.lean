-- Prove2me | Theorems.hex_0b.hex_68.Thm_MarkovScattering_ScalarBubble_line_integrable
-- name    : MarkovScattering.ScalarBubble.line_integrable
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:23:33.119367+00:00
-- url     : https://prove2.me/theorems/0b686f67-67ef-5a81-891b-6896ddac5b3f
-- title:
--   The positive-energy Euclidean line factor is integrable
-- statement:
--   For real a>0, the line factor Lₐ(k)=2a/(a²+k²) is Lebesgue integrable over the real loop-energy axis.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ScalarBubble.lean#L21-L24

import Definitions.hex_d3.hex_ed.Def_MarkovScattering_ScalarBubbleIntegral

set_option autoImplicit false
open MeasureTheory Filter Topology MarkovScattering.ScalarBubble
noncomputable section

theorem MarkovScattering.ScalarBubble.line_integrable {a : ℝ} (ha : 0 < a) : Integrable (line a) := by sorry
