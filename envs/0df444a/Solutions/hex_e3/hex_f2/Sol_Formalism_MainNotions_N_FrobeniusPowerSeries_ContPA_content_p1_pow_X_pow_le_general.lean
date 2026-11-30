-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.content_p1_pow_X_pow_le_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:49:38.169737+00:00
-- url     : https://prove2.me/submissions/4772c4fd-30b8-4453-8dc3-afe2278272b3

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Theorems.hex_e5.hex_a0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_isDist_p1_pow_wdeg
import Theorems.hex_85.hex_28.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_content_p1_pow_X_pow_eq_iInf
import Theorems.hex_38.hex_3d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_padicValNat_choose_le_logb
import Theorems.hex_fd.hex_92.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_m2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0) (he : IsUnit e)
    (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (y b : ℕ) (hy : 1 ≤ y) (hb : 1 ≤ b) :
    cont ϖ (p1 ^ y) ((X : O⟦X⟧) ^ b) ≠ ⊤ ∧
    ((cont ϖ (p1 ^ y) ((X : O⟦X⟧) ^ b)).toNat : ℝ) ≤
      (IsDiscreteValuationRing.addVal O (l : O)).toNat * max 0 ((b : ℝ) / l - y + 2 + Real.logb l b) := by
  set E := (IsDiscreteValuationRing.addVal O (l : O)).toNat
  have hl2 : 2 ≤ l := hlp.out.two_le
  have hab : l * (b / l) ≤ b := Nat.mul_div_le b l
  have hab2 : b < l * (b / l + 1) := by
    have h1 := Nat.div_add_mod b l
    have h2 := Nat.mod_lt b (by omega : 0 < l)
    rw [mul_add, mul_one]; omega
  generalize b / l = a at hab hab2
  obtain ⟨hg, -⟩ := isDist_p1_pow_wdeg hl hu hp y
  have hm2 := m2 hϖ hg ((X : O⟦X⟧) ^ (l * (a + 1) - b)) ((X : O⟦X⟧) ^ b)
  rw [← pow_add, Nat.sub_add_cancel hab2.le, content_p1_pow_X_pow_eq_iInf hϖ hl hl0 he hu hp (a + 1) y hy] at hm2
  set i0 := min (a + 1) (y - 1) with hi0
  have hmem : i0 ∈ Finset.range (min (a + 1) (y - 1) + 1) := Finset.mem_range.mpr (by omega)
  have hle := hm2.trans (iInf₂_le i0 hmem)
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, ?_⟩
  have hnat := ENat.toNat_le_of_le_natCast hle
  refine (Nat.cast_le.mpr hnat).trans ?_
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  by_cases hcase : a + 1 ≤ y - 1
  · have : i0 = a + 1 := by omega
    rw [this, Nat.sub_self, Nat.choose_self, padicValNat_one_right]
    simp
  · have hi : i0 = y - 1 := by omega
    refine le_trans ?_ (le_max_right _ _)
    have hv := padicValNat_choose_le_logb (l := l) (a + 1) i0
    have hlog : Real.logb l ((a + 1 : ℕ) : ℝ) ≤ Real.logb l b := by
      apply Real.logb_le_logb_of_le (by exact_mod_cast hlp.out.one_lt) (by positivity)
      have : a + 1 ≤ b := by
        have : 2 * a ≤ l * a := Nat.mul_le_mul_right a hl2
        omega
      exact_mod_cast this
    have hsub : ((a + 1 - i0 : ℕ) : ℝ) = (a : ℝ) + 2 - y := by
      rw [Nat.cast_sub (by omega)]
      have : (i0 : ℝ) + 1 = y := by exact_mod_cast (show i0 + 1 = y by omega)
      push_cast; linarith
    have hal : (a : ℝ) ≤ b / l := by
      rw [le_div_iff₀ (by positivity)]
      have : ((l * a : ℕ) : ℝ) ≤ b := by exact_mod_cast hab
      push_cast at this; linarith
    rw [hsub]
    push_cast at hv hlog
    linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
