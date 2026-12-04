-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.localAdelicEquiv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:45.655369+00:00
-- url     : https://prove2.me/submissions/c432cf7e-9831-411b-9361-b6907ef114de

import Definitions.hex_78.hex_37.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_CommensurableHolds
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
import Theorems.hex_f2.hex_b9.Thm_Formalism_L2_GenusGluing_Gen_localToAdelic_holds
import Theorems.hex_7e.hex_c4.Thm_Formalism_L2_GenusGluing_Gen_adelicToLocal_holds
import Theorems.hex_52.hex_45.Thm_Formalism_L2_GenusGluing_Gen_bridge_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : Bridge := bridge_of localToAdelic_holds adelicToLocal_holds
end Formalism.L2.GenusGluing.Gen
