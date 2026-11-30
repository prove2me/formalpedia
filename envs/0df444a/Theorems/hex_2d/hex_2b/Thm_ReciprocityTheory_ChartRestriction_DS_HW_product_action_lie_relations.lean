-- Prove2me | Theorems.hex_2d.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_product_action_lie_relations
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.product_action_lie_relations
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:48.154907+00:00
-- url     : https://prove2.me/theorems/2d2ba091-ad7b-5154-b364-67678a0abf55
-- title:
--   HW: product action lie relations
-- statement:
--   The HW construction uses the product action lie relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/ParthasarathyTensorMatrix.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/ParthasarathyTensorMatrix.lean#L27-L36

import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_7f.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_ParthasarathyTensorMatrix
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
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 Formalism.REAL
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.HW.product_action_lie_relations {E : Fin n → Fin n → Module.End ℂ P} {F : Fin n → Fin n → Module.End ℂ M}
    (hE : KRel ε E) (hF : KRel ε F) : KRel ε (prodEndomorphismFamily E F) := by sorry
