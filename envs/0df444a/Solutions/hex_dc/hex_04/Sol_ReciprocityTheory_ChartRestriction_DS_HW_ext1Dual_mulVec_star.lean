-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.ext1Dual_mulVec_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:32:57.403547+00:00
-- url     : https://prove2.me/submissions/84001822-e460-424c-96ea-2ff0bc4bc6c4

import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {G : Fin n → Fin n → Matrix ι ι ℂ} (hGu : ∀ a b, ε a = ε b → G b a = (G a b)ᴴ)
    {a b : Fin n} (hab : ε a = ε b) (f : ι → ℂ) : matrixFamilyDual G a b *ᵥ star f = -star (G b a *ᵥ f) := by
  rw [hGu a b hab]
  ext i
  simp [matrixFamilyDual, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply, star_sum, mul_comm]
end ReciprocityTheory.ChartRestriction.DS.HW
