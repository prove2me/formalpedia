-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.uniform_restriction_of_finite_energy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:46.956676+00:00
-- url     : https://prove2.me/submissions/6fd02971-2ee7-4f37-a347-4ae29a280bd5

import Definitions.hex_3f.hex_74.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfEnergy
import Definitions.hex_99.hex_bf.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_CovarianceFormula
import Definitions.hex_01.hex_2b.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_RankOneTermInvariant
import Definitions.hex_81.hex_c5.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfFiniteEnergy
import Theorems.hex_06.hex_75.Thm_Formalism_MainStatements_RowRest_uniqOfPin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f0.hex_79.Thm_Formalism_MainStatements_RowRest_covariance_formula
import Theorems.hex_da.hex_2a.Thm_Formalism_MainStatements_RowRest_uniform_restriction_of_energy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
namespace Formalism.MainStatements.RowRest
theorem _root_.solution (hE : EnergyFin) : Formalism.L2.SG.Pf.ThmBChain6.AmplitudeBoundsAllChoicesUniform :=
  uniform_restriction_of_energy covariance_formula uniqOfPin hE
end Formalism.MainStatements.RowRest
