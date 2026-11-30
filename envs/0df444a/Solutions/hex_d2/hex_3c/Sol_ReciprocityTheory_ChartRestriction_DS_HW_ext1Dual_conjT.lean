-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.ext1Dual_conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:33:56.711192+00:00
-- url     : https://prove2.me/submissions/2157740a-046c-4f3d-9bfe-91bf5d4d23d1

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
theorem _root_.solution {G : Fin n → Fin n → Matrix ι ι ℂ} (hGu : ∀ a b, ε a = ε b → G b a = (G a b)ᴴ) :
    ∀ a b, ε a = ε b → matrixFamilyDual G b a = (matrixFamilyDual G a b)ᴴ := by
  intro a b h
  ext i j
  simp [matrixFamilyDual, hGu a b h, Matrix.conjTranspose_apply, Matrix.transpose_apply]
end ReciprocityTheory.ChartRestriction.DS.HW
