-- Prove2me | solution 1 for GlobalTheory.Fam.RatioUnit.padicValRat_ne_zero_of_dvd_num
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T03:05:49.596486+00:00
-- url     : https://prove2.me/submissions/eb56bf97-df34-4e85-bd11-ca807cdc5828

import Mathlib
import Definitions.hex_ad.hex_57.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TailRd
import Definitions.hex_97.hex_73.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PairForm
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnitRatio
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_f6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationEqZeroOfRootOfSUnitRatio
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl GlobalTheory.SeeSaw ValuativeRel IsLocalRing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam GlobalTheory.Fam.RatioUnit
theorem solution {r : ℚ} (hr : r ≠ 0) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ r.num.natAbs) : padicValRat p r ≠ 0 := by
  have := Fact.mk hp
  have hden : ¬ p ∣ r.den := by
    intro h2
    have h := Nat.dvd_gcd hd h2
    rw [r.reduced.gcd_eq_one] at h
    exact hp.one_lt.ne' (Nat.dvd_one.mp h)
  have h2 : padicValNat p r.den = 0 := padicValNat.eq_zero_of_not_dvd hden
  have hn : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hr)
  have h1 : 1 ≤ padicValInt p r.num := by
    rw [padicValInt]; exact one_le_padicValNat_of_dvd hn hd
  unfold padicValRat
  rw [h2]
  omega
