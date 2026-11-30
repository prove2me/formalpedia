-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.StepA.heis_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T12:58:39.543031+00:00
-- url     : https://prove2.me/submissions/90c3948a-ab81-40a9-9f3b-bc24fe26ad45

import Definitions.hex_1f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergRankOneDecomposition
import Definitions.hex_25.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_RankOneLeviComm
import Definitions.hex_da.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HpkNegMp
import Definitions.hex_24.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_EIntBound
import Definitions.hex_8a.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergFactsOfInductiveInput
import Theorems.hex_fc.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heisenberg_map_continuous
import Theorems.hex_4a.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_heisenberg_map_continuous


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
theorem _root_.solution (hHH : HeisHaar) (F : Mt k (1 + r') → ℝ≥0∞) (hF : Measurable F) (z : HPar k r') :
    ∫⁻ x, F (heis0 k r' z * heis0 k r' x) = ∫⁻ x, F (heis0 k r' x) := by
  have hc : @Continuous (HPar k r') (Mt k (1 + r')) _ _ (fun x => heis0 k r' x) := heisenberg_map_continuous k r'
  have hm : @Measurable (HPar k r') (Mt k (1 + r')) _ _ (fun x => heis0 k r' x) := hc.measurable
  have hl : Measurable (lmulM (heis0 k r' z) : Mt k (1 + r') → Mt k (1 + r')) :=
    (by unfold lmulM; fun_prop : Continuous (lmulM (heis0 k r' z) : Mt k (1 + r') → Mt k (1 + r'))).measurable
  calc ∫⁻ x, F (heis0 k r' z * heis0 k r' x) = ∫⁻ n, F (lmulM (heis0 k r' z) n) ∂(μHeis k r') := by
        rw [μHeis]; exact (lintegral_map (hF.comp hl) hm).symm
    _ = ∫⁻ n, F n ∂((μHeis k r').map (lmulM (heis0 k r' z))) := (lintegral_map hF hl).symm
    _ = ∫⁻ n, F n ∂(μHeis k r') := by rw [(hHH k r').left _ ⟨z, rfl⟩]
    _ = ∫⁻ x, F (heis0 k r' x) := by rw [μHeis]; exact lintegral_map hF hm
end ReciprocityTheory.ChartRestriction.DS.Xi.StepA
