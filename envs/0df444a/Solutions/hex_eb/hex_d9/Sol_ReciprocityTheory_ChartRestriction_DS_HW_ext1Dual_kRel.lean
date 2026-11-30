-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.ext1Dual_kRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:32:55.453859+00:00
-- url     : https://prove2.me/submissions/502c96f4-02af-4e83-ba08-fe49a77dc495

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
theorem _root_.solution {G : Fin n → Fin n → Matrix ι ι ℂ} (hG : Formalism.REAL.KRel ε G) :
    Formalism.REAL.KRel ε (matrixFamilyDual G) := by
  intro a b c d hab hcd
  have h := hG a b c d hab hcd
  have h2 : matrixFamilyDual G a b * matrixFamilyDual G c d - matrixFamilyDual G c d * matrixFamilyDual G a b =
      -(G a b * G c d - G c d * G a b)ᵀ := by
    simp only [matrixFamilyDual, neg_mul_neg]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_sub]
  rw [h2, h]
  split_ifs <;> simp [matrixFamilyDual, Matrix.transpose_sub] <;> abel
end ReciprocityTheory.ChartRestriction.DS.HW
