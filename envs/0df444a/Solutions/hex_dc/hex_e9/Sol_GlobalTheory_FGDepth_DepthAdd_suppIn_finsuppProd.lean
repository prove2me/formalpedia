-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.suppIn_finsuppProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:48.505147+00:00
-- url     : https://prove2.me/submissions/cd25e586-9948-4499-9f4f-56ece88879c3

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_mul
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_one
import Theorems.hex_13.hex_68.Thm_GlobalTheory_FGDepth_DepthAdd_suppIn_pow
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
theorem _root_.solution {T : Set σ} {τ : Type} (β : τ →₀ ℕ) (a : τ → MvPowerSeries σ C)
    (h : ∀ i ∈ β.support, SuppIn T (a i)) : SuppIn T (β.prod fun i n => a i ^ n) :=
  Finset.prod_induction _ (SuppIn T) (fun _ _ => suppIn_mul) (suppIn_one T)
    (fun i hi => suppIn_pow (h i hi) _)
end GlobalTheory.FGDepth.DepthAdd
