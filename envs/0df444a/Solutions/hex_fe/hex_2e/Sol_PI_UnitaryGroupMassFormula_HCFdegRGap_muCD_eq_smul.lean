-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HCFdegRGap.muCD_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:26.496485+00:00
-- url     : https://prove2.me/submissions/80c9bff2-fdd7-431d-ad97-3bf9edf1bc57

import Definitions.hex_6e.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGap
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Theorems.hex_7a.hex_5f.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_signEquiv_inl
import Theorems.hex_f2.hex_3c.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_signEquiv_inr
import Theorems.hex_6f.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_muCD_eq_cd_vol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HCFdegRGap
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.HCFdegRGap
theorem _root_.solution (cd : CDHaar) (s : (n : ℕ) → (Fin n → Bool) → NNReal)
    (hc : Formalism.MainNotions.RT.cdScaleTieR cd s) {N : ℕ} (ε : Fin N → Bool) :
    ReciprocityTheory.ChartRestriction.DS.muCD ε = (s N ε : ENNReal) • Formalism.REAL.muG ε := by
  ext A hA
  rw [ReciprocityTheory.ChartRestriction.DS.muCD_eq_cd_vol cd (signEquiv ε) (signEquiv_inl ε) (signEquiv_inr ε) A hA,
    hc N ε _ _ (signEquiv ε) (signEquiv_inl ε) (signEquiv_inr ε) A hA]
end PI.UnitaryGroupMassFormula.HCFdegRGap
