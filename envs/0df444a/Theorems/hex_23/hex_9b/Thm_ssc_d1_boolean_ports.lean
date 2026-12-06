-- Prove2me | Theorems.hex_23.hex_9b.Thm_ssc_d1_boolean_ports
-- name    : ssc_d1_boolean_ports
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:19.283988+00:00
-- url     : https://prove2.me/theorems/239b7964-7cf9-53a1-9b04-3ee2987ca740
-- title:
--   The Boolean lift preserves all edge and vertex conditions of Theorem D.1
-- statement:
--   Each indexed edge occurs once on each side after grouping the edges by endpoint. The Boolean lift therefore satisfies the general input bounds whenever the original network meets the stated size, precision and degree assumptions, including parallel edges and isolated vertices.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, specialization of the ordered ports. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift

theorem ssc_d1_boolean_ports {l r e : ℕ} (s prec C b : ℕ) (G : Ssc.Network l r e)
    (hs : 2 ≤ s) (hp : 1 ≤ prec) (hpC : prec ≤ C*s) (he : e ≤ C*s)
    (hv : l+r ≤ (s+2)^b)
    (hl : ∀ v, (Ssc.leftEdges G v).length ≤ ⌈(s : ℝ)^(9/10:ℝ)⌉₊)
    (hr : ∀ v, (Ssc.rightEdges G v).length ≤ ⌈(s : ℝ)^(9/10:ℝ)⌉₊) :
    Ssc.D1.Admissible C b (Ssc.D1.booleanLift s prec G) := by sorry
