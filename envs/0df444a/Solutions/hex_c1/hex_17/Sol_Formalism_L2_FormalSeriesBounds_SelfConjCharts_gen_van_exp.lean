-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_van_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:44:01.137238+00:00
-- url     : https://prove2.me/submissions/23668c27-b6f5-4356-bbe0-96615be6d607

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_d3.hex_49.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_mul_right
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_FormalSeriesBounds_Van_mul_right
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {τ : Type} {T : Set τ} {E : MvPowerSeries τ C} (hE : Van T E) : Van T (mvExp E - 1) := by
  intro ν hν
  have hk : ∀ k, k ≠ 0 → MvPowerSeries.coeff ν (E ^ k) = 0 := fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ']
    exact (hE.mul_right _) ν hν
  have e : MvPowerSeries.coeff ν (mvExp E) =
      ∑ k ∈ Finset.range (ν.degree + 1), MvPowerSeries.coeff ν (E ^ k) / (k.factorial : C) := rfl
  rw [map_sub, e, Finset.sum_eq_single 0 (fun k _ h => by rw [hk k h, zero_div]) (by simp)]
  simp
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
