-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Tau.reductionTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:48.379496+00:00
-- url     : https://prove2.me/submissions/7d50d28b-8231-4ba6-a624-ca00f66afcd4

import Definitions.hex_f2.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ReductionTheoryOfLattice
import Definitions.hex_5b.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_MinkowskiSubmoduleShortVector
import Definitions.hex_b3.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_T8m
import Definitions.hex_95.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ReductionTau
import Theorems.hex_ba.hex_59.Thm_Formalism_L2_SG_Pf_Tau_lattice_finitelyGenerated_of_commensurable
import Theorems.hex_bd.hex_9c.Thm_Formalism_L2_SG_Pf_Tau_minkowski_submodule_short_vector
import Theorems.hex_23.hex_84.Thm_Formalism_L2_SG_Pf_Tau_reductionTau_of_minkowskiSubmodule
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_3c.hex_7b.Thm_Formalism_L2_SG_Pf_Tau_t2
import Theorems.hex_9d.hex_24.Thm_Formalism_L2_SG_Pf_Tau_t8m


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
namespace Formalism.L2.SG.Pf.Tau
theorem _root_.solution : ReductionTau :=
  reductionTau_of_minkowskiSubmodule (minkowski_submodule_short_vector (lattice_finitelyGenerated_of_commensurable t0) t2 t8m)
end Formalism.L2.SG.Pf.Tau
