-- Prove2me | Theorems.hex_28.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensor_action_single
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:29:48.992159+00:00
-- url     : https://prove2.me/theorems/2876d74a-0541-5c84-a258-2dd38ec4a291
-- title:
--   HW: tensor action single
-- statement:
--   The HW construction uses the tensor action single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L169-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/PRVComponents/TensorActionLieRelations.lean#L169-L179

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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

theorem ReciprocityTheory.ChartRestriction.DS.HW.tensor_action_single [DecidableEq ι] (A : Fin n → Fin n → Module.End ℂ V) (G : Fin n → Fin n → Matrix ι ι ℂ)
    (a b : Fin n) {p : V} {c : ℂ} (hc : A a b p = c • p) (i : ι) :
    tensAct A (matrixFamilyDual G) a b (WithLp.toLp 2 (Pi.single i p) : PiLp 2 (fun _ : ι => V)) =
      c • (WithLp.toLp 2 (Pi.single i p) : PiLp 2 (fun _ : ι => V)) -
        ∑ j, G a b i j • (WithLp.toLp 2 (Pi.single j p) : PiLp 2 (fun _ : ι => V)) := by sorry
