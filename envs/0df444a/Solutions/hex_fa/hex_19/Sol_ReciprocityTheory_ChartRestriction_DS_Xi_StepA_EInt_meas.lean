-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.StepA.EInt_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T13:10:01.553653+00:00
-- url     : https://prove2.me/submissions/ef0c8d22-00b0-41e9-ae41-d53ba5829b10

import Definitions.hex_1f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergRankOneDecomposition
import Definitions.hex_25.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_RankOneLeviComm
import Definitions.hex_da.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HpkNegMp
import Definitions.hex_24.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_EIntBound
import Definitions.hex_8a.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergFactsOfInductiveInput
import Theorems.hex_fc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heisenberg_map_continuous
import Theorems.hex_81.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_cont
import Theorems.hex_bb.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_gN_cont
import Theorems.hex_4a.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_heisenberg_map_continuous
import Theorems.hex_5b.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_gN_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Xi.StepA
theorem _root_.solution (A : ℝ) (c : ℂ) : Measurable (fun g : Mt k r' => EInt k r' A c (Matrix.of g)) := by
  unfold EInt
  have h1 := heisenberg_map_continuous k r'
  have h2 := lev_cont k r'
  have h3 := gN_cont k (1 + r')
  refine Measurable.lintegral_prod_right'
    (f := fun p : Mt k r' × HPar k r' =>
      ENNReal.ofReal (gN (w0 k r' c * ιLev k 1 r' (Matrix.of p.1) * heis0 k r' p.2) ^ (-A))) ?_
  exact ((by fun_prop : Continuous fun p : Mt k r' × HPar k r' =>
    gN (w0 k r' c * ιLev k 1 r' (Matrix.of p.1) * heis0 k r' p.2)).measurable.pow_const _).ennreal_ofReal
end ReciprocityTheory.ChartRestriction.DS.Xi.StepA
