-- Prove2me | solution 1 for CompanionTheory.Lime.BM.inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:22:09.656016+00:00
-- url     : https://prove2.me/submissions/40e23759-dbd4-426f-aba6-65822df07f66

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_4f.hex_59.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdmOne
import Definitions.hex_00.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecLowPf
import Definitions.hex_6f.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_DecInfPf
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Theorems.hex_ae.hex_54.Thm_Formalism_L2_SG_BesselDiscreteSeries_decInf
import Theorems.hex_74.hex_01.Thm_Formalism_L2_SG_Pf_k_finite_smooth
import Theorems.hex_1c.hex_2f.Thm_Formalism_L2_SG_Pf_k_finite_smooth_bessel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
namespace CompanionTheory.Lime.BM
theorem _root_.solution : CompanionTheory.D.Upq.BesselFunctionalConstruction.Inputs := by
  refine ⟨Formalism.L2.SG.OwnFacts.factDecLow.out, Formalism.L2.SG.BesselDiscreteSeries.decInf, ?_, trivial⟩
  first
    | exact Formalism.L2.SG.Pf.k_finite_smooth
    | exact Formalism.L2.SG.Pf.k_finite_smooth_bessel
end CompanionTheory.Lime.BM
