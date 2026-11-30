-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.pt_eq_of_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:03.319584+00:00
-- url     : https://prove2.me/submissions/a40a78db-6036-4442-81bb-439cc659d3dc

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_48.hex_52.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_constantCoeff_unshift_logarithm
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FBChart_lg_const
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_eb.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_uncurry_X
import Theorems.hex_9e.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_uncurry_comp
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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
theorem _root_.solution (Y : FBChart C V O dd) {τ : Type} {A B : Fin dd → MvPowerSeries τ C}
    (hA : ∀ j, MvPowerSeries.constantCoeff (A j) = 0) (hB : ∀ j, MvPowerSeries.constantCoeff (B j) = 0)
    (h : ∀ i, MvPowerSeries.subst A (un1 (Y.lg i)) = MvPowerSeries.subst B (un1 (Y.lg i))) : A = B := by
  have hL : MvPowerSeries.HasSubst (fun j => un1 (Y.lg j)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => constantCoeff_unshift_logarithm Y j
  have key : ∀ A : Fin dd → MvPowerSeries τ C, (∀ j, MvPowerSeries.constantCoeff (A j) = 0) → ∀ i,
      MvPowerSeries.subst (fun j => MvPowerSeries.subst A (un1 (Y.lg j))) (un1 (Y.ex i)) = A i := by
    intro A hA i
    have hA' := MvPowerSeries.hasSubst_of_constantCoeff_zero hA
    have hx : un1 (comp1 Y.ex Y.lg i) = (MvPowerSeries.X i : MvPowerSeries (Fin dd) C) := by
      rw [Y.ex_lg]; exact uncurry_X i
    rw [← MvPowerSeries.subst_comp_subst_apply hL hA', uncurry_comp Y.lg_const, hx, MvPowerSeries.subst_X hA']
  funext i
  rw [← key A hA i, ← key B hB i]
  simp only [h]
end Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
