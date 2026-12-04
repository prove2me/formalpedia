-- Prove2me | solution 1 for GlobalTheory.theta_bound_tStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:41.500044+00:00
-- url     : https://prove2.me/submissions/89e96857-b93a-4e2f-bb7b-79a1f82a5b95

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_23.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PerFactor
import Definitions.hex_19.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaS
import Definitions.hex_19.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_DimStatement
import Definitions.hex_87.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExtAllInputs
import Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GreedySplittingPrincipalTorusExistsStatement
import Definitions.hex_7f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaBound
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_T_greedy_splitting_principal_torus_exists
import Theorems.hex_59.hex_f0.Thm_GlobalTheory_ext_all_inputs
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_93.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_I2_gSup
import Theorems.hex_a6.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_I2_tOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : TStatement :=
  tOf ext_all_inputs GlobalTheory.T.greedy_splitting_principal_torus_exists (gSup ext_all_inputs.1) dim
end GlobalTheory
