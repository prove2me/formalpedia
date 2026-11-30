-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.mulVec_fix_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:51:15.260725+00:00
-- url     : https://prove2.me/submissions/66428ed6-672b-48a2-ac05-ff0415f17ba5

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Theorems.hex_0b.hex_52.Thm_UpperTheory_Reformulated_B_Qi20_mulVec_fix_of_supp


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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {m : ℕ} (y : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ)
    (h : ∀ j, v j ≠ 0 → ∀ i, y i j = if i = j then 1 else 0) : y *ᵥ v = v := by
  first | exact UpperTheory.Reformulated.B.Qi20.mulVec_fix_of_supp .. | (apply UpperTheory.Reformulated.B.Qi20.mulVec_fix_of_supp <;> assumption) | (intros; apply UpperTheory.Reformulated.B.Qi20.mulVec_fix_of_supp <;> assumption) | (apply @UpperTheory.Reformulated.B.Qi20.mulVec_fix_of_supp <;> assumption) | (intros; apply @UpperTheory.Reformulated.B.Qi20.mulVec_fix_of_supp <;> assumption) | (apply @UpperTheory.Reformulated.B.Qi20.mulVec_fix_of_supp <;> first | assumption | infer_instance)
end ReciprocityTheory.ChartRestriction.DS.Lap
