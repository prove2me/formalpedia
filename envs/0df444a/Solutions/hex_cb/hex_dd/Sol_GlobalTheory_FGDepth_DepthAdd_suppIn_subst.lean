-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.suppIn_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:28:28.340262+00:00
-- url     : https://prove2.me/submissions/081bb1ad-77c7-411b-ac26-11820e11719c

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_dc.hex_e9.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_finsuppProd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution {T : Set σ} {τ : Type} {a : τ → MvPowerSeries σ C} (ha : HasSubst a)
    (h : ∀ i, SuppIn T (a i)) (f : MvPowerSeries τ C) : SuppIn T (subst a f) := by
  intro α hα
  rw [coeff_subst ha] at hα
  by_contra hc
  apply hα
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  have : coeff α (e.prod fun s n => a s ^ n) = 0 := by
    by_contra hne
    exact hc (suppIn_finsuppProd e a (fun i _ => h i) α hne)
  rw [this, smul_zero]
end GlobalTheory.FGDepth.DepthAdd
