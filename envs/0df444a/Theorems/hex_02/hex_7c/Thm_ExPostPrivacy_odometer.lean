-- Prove2me | Theorems.hex_02.hex_7c.Thm_ExPostPrivacy_odometer
-- name    : ExPostPrivacy.odometer
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:50:20.675424+00:00
-- url     : https://prove2.me/theorems/027c615d-9c2d-525c-81d9-0387d95fb3e5
-- title:
--   The additive odometer as an ex-post certificate
-- statement:
--   In a finite-round pure adaptive game on countable seed and answer spaces, the sum of the realized per-round costs certifies the seed and transcript with zero failure.
-- source:
--   Ligett et al. https://arxiv.org/pdf/1705.10829 §1 and Definition 2.3, exercise using RRV16 Theorem 3.4

import Definitions.hex_d3.hex_f0.Def_ExPostPrivacy_Certificate
import Definitions.hex_43.hex_83.Def_RRV16_Interaction

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem odometer {S Y : Type} [Countable S] [Countable Y]
    [MeasurableSpace (S × List Y)] [MeasurableSingletonClass (S × List Y)]
    (seed : PMF S) (G : S → RRV16.PureGame Y) (k : ℕ) :
    Certified (fun b b' : Bool => b ≠ b')
      (fun b => (RRV16.view seed G (fun _ => True) b k).toMeasure)
      (fun v => (RRV16.schedule (G v.1) v.2).sum) 0 := by sorry

end ExPostPrivacy
