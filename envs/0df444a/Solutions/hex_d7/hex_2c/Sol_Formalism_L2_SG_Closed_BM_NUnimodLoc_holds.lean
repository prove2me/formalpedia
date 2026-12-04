-- Prove2me | solution 1 for Formalism.L2.SG.Closed.BM.NUnimodLoc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:21:07.145673+00:00
-- url     : https://prove2.me/submissions/ede780b3-6c68-4e82-a5cc-001df3bf6729

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c8.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLoc
import Definitions.hex_af.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_BesselNVGapPf
import Definitions.hex_63.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ScWlocExists
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_46.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NUnimodLoc
import Definitions.hex_a6.hex_5d.Def_Formalism_PeriodIntegrals_NUnimodLoc
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_dc.hex_7d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_CoefWeightedLocHolds
import Theorems.hex_af.hex_07.Thm_n_unimodular_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed Formalism.L2.SG.Closed.BM
namespace Formalism.L2.SG.Closed.BM
theorem _root_.solution : Formalism.L2.SG.Pf.WFL.NUnimodLoc := by
  have h := n_unimodular_local
  intro k r ε e f wf z0 z c hF hc hz
  exact h k r ε e f wf z0 z c ⟨hF.ee, hF.ff, hF.ef, hF.ez, hF.fz, hF.zz, hF.ww, hF.ew, hF.fw, hF.zw⟩ hc hz
end Formalism.L2.SG.Closed.BM
