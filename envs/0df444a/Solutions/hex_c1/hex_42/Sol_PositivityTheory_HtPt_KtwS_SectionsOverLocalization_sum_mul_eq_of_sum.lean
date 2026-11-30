-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.sum_mul_eq_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:24:50.688582+00:00
-- url     : https://prove2.me/submissions/51138b80-d2ab-44c5-8eda-aaadb410de58

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
theorem _root_.solution {n : ℤ} {m' : ℕ} {u x' : Fin m' → Ω} {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∑ l, u l * (x' l * (a ^ n * b ^ (-1 : ℤ))) = 1) : ∑ l, u l * x' l = a ^ (-n) * b := by
  have han : a ^ n ≠ 0 := zpow_ne_zero n ha
  have h1 : a ^ n * b ^ (-1 : ℤ) * (a ^ (-n) * b) = 1 := by
    rw [zpow_neg_one, zpow_neg]
    field_simp
  have e1 : ∑ l, u l * x' l = (∑ l, u l * (x' l * (a ^ n * b ^ (-1 : ℤ)))) * (a ^ (-n) * b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    calc u l * x' l = u l * x' l * (a ^ n * b ^ (-1 : ℤ) * (a ^ (-n) * b)) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [e1, h, one_mul]
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
