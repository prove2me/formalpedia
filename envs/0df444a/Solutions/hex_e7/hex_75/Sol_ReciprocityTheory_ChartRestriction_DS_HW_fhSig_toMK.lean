-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fhSig_toMK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:45:19.35045+00:00
-- url     : https://prove2.me/submissions/300f54a3-5974-4859-869d-25e1a5825f7c

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Theorems.hex_48.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fhSig_of_mem
import Theorems.hex_6e.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepK_toMK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (τ : KG ε →* unitary (V →L[ℂ] V)) (k : KG ε) :
    fhSig τ (toMK k) = ((τ k : unitary (V →L[ℂ] V)) : V →L[ℂ] V) := by
  rw [fhSig_of_mem τ (g := toMK k) k.2, torepK_toMK]
end ReciprocityTheory.ChartRestriction.DS.HW
