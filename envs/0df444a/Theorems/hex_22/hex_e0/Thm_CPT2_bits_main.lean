-- Prove2me | Theorems.hex_22.hex_e0.Thm_CPT2_bits_main
-- name    : CPT2.bits_main
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:07:55.575873+00:00
-- url     : https://prove2.me/theorems/22e0e8f5-4a69-50c3-8510-09b4ab28f9af
-- title:
--   Carbon pricing: decoding the bit encoding of a rational network in polynomial time
-- statement:
--   There is a decoder $\mathrm{parse}$ from bit strings to algorithm inputs with two properties.
--
--   1. For every rational network $D$ and budget $B\in\mathbb Q$, decoding the mission's bit encoding returns the canonical input record:
--   $$\mathrm{parse}\big(\mathrm{enc}(D,B)\big)=\mathrm{toInp}(D,B).$$
--   2. For every function $f$ from input records to $\mathbb Q$ that is computable in polynomial time (inputs in the binary record encoding, outputs in the standard rational encoding), the composite bit-string map $w\mapsto \mathrm{enc}_{\mathbb Q}\big(f(\mathrm{parse}(w))\big)$ is computable in polynomial time.
--
--   This is the interface between the mission's bit-level complexity notion `PolyTimeBits` and the structured record on which the minimal-price algorithm operates: it reduces Theorem 5.2 to a polynomial-time algorithm on records.
--
--   **Formalization Note** Polynomial time is the Complexitylib notion `ComputableInPolyTime` for multi-tape Turing machines.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, Theorem 5.2 (p. 32); input-encoding step of the polynomial-time algorithm

import Definitions.hex_83.hex_3c.Def_CPT2_Core
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists

open Turing.MultiTapeTM

theorem CPT2.bits_main : ∃ parse : List Bool → CPT2.Inp,
    (∀ (D : CarbonPricingTraffic.RatNetwork) (B : ℚ), parse (D.encodeWithBudget B) = CPT2.toInp D B) ∧
    ∀ f : CPT2.Inp → ℚ, ComputableInPolyTime f CPT2.encInpB Encoding.encRat →
      CarbonPricingTraffic.PolyTimeBits (fun bits => CarbonPricingTraffic.encRat (f (parse bits))) := by sorry
