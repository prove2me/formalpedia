-- Prove2me | solution 1 for Formalism.L2.DIV.meanEmb_eq_meanLog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:13:42.347775+00:00
-- url     : https://prove2.me/submissions/6ede47f3-fba7-4eef-9e6f-2e98b726209b

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Theorems.hex_8d.hex_ba.Thm_Formalism_BasicNotions_nPl_two_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.DIV
theorem _root_.solution [IsTotallyComplex K] (κ : InfinitePlace K → ℝ) (g : (K →+* ℂ) → ℝ)
    (hg : ∀ σ, g σ = Real.log (κ (InfinitePlace.mk σ))) :
    (∑ σ, g σ) / (Module.finrank ℚ K : ℝ) = Formalism.DivisionValues.meanLog κ := by
  classical
  have h2 := Formalism.BasicNotions.nPl_two_mul K
  have hsum : (∑ σ, g σ) = ∑ v : InfinitePlace K, 2 * Real.log (κ v) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun σ : K →+* ℂ => InfinitePlace.mk σ) g]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e1 : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v), g σ = Real.log (κ v) := by
      intro σ hσ
      rw [hg σ, (Finset.mem_filter.1 hσ).2]
    rw [Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq,
      InfinitePlace.mult, if_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v))]
    norm_num
  have hpos : (0 : ℝ) < (Formalism.HN.nPl K : ℝ) := by
    unfold Formalism.HN.nPl
    exact_mod_cast Fintype.card_pos
  unfold Formalism.DivisionValues.meanLog
  rw [hsum, ← h2, ← Finset.mul_sum]
  field_simp
end Formalism.L2.DIV
