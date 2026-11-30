-- Prove2me | solution 1 for GlobalTheory.SW.isHeat_swd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:37:23.016816+00:00
-- url     : https://prove2.me/submissions/4d921a0c-8871-4bdc-8d5e-6fd6d5f63fb8

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_66.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsHeatThHStatement
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisensteinSeriesOfSchwartzIsHolomorphic
import Definitions.hex_60.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisensteinSeriesOfSchwartzIsHolomorphicStatement
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsHeatSwd
import Theorems.hex_94.hex_32.Thm_GlobalTheory_SW_SwdHeat_isHeat_sum
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_SW_SwdHeat_isHeat_sub
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_SW_SwdHeat_isSB_member
import Theorems.hex_98.hex_ac.Thm_GlobalTheory_SW_EisHeat_isHeat_const_mul
import Theorems.hex_3f.hex_12.Thm_GlobalTheory_SW_finite_cls_and_stab
import Theorems.hex_a8.hex_15.Thm_GlobalTheory_T_eisenstein_series_of_schwartz_is_holomorphic
import Theorems.hex_4d.hex_20.Thm_GlobalTheory_T_isHeat_thH_of_isSB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real
open GlobalTheory.SW.EisHeat GlobalTheory.SW.SwdHeat
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Finset (E →+* ℂ)), IsType Ψ → ∀ (n N : ℕ), Even n → 4 * N < n → ∀ (M R : ℕ) (φ : Fam E n N), admitted M R φ → IsHeat Ψ (swd Ψ M φ) := by
  intro E _ _ _ Ψ hΨ n N hn hN M R φ hφ
  haveI := (finite_cls_and_stab E n M hφ.pos.1).1
  haveI := Fintype.ofFinite (Cls E n M)
  have h := isHeat_sum Ψ (ι := Cls E n M) fun c => isHeat_const_mul Ψ
    (isHeat_sub Ψ (GlobalTheory.T.isHeat_thH_of_isSB E Ψ hΨ n N _ (isSB_member hφ (Quot.out c).2))
      (GlobalTheory.T.eisenstein_series_of_schwartz_is_holomorphic E Ψ hΨ n N hn hN _ (isSB_member hφ (Quot.out c).2))) (wt M (Quot.out c).1 : ℂ)
  convert h using 3 with Z z
  funext z'
  exact finsum_eq_sum_of_fintype _
end GlobalTheory.SW
