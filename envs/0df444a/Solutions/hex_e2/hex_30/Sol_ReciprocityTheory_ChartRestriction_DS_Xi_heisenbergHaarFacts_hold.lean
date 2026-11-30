-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.heisenbergHaarFacts_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T17:53:21.177847+00:00
-- url     : https://prove2.me/submissions/48c46c84-92c0-4faa-b111-7f74022bebad

import Definitions.hex_84.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_InductiveHeisenbergInputs
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarScaling
import Definitions.hex_dd.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergHaarFactsHold
import Theorems.hex_cb.hex_ab.Thm_Formalism_FourierDecayAlt_P_compact_group_haar_exists
import Theorems.hex_9c.hex_50.Thm_Formalism_FourierDecayAlt_P_conjugation_invariance_every_setting
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_ae.hex_68.Thm_Formalism_FourierDecayAlt_P_haar_measure_unique_up_to_scalar
import Theorems.hex_b1.hex_3f.Thm_Formalism_FourierDecayAlt_P_heisMul_statement
import Theorems.hex_72.hex_50.Thm_Formalism_FourierDecayAlt_P_heisenberg_action_formula
import Theorems.hex_96.hex_f7.Thm_Formalism_FourierDecayAlt_P_heisenberg_conjugation_by_levi
import Theorems.hex_49.hex_88.Thm_Formalism_FourierDecayAlt_P_heisenberg_haar_measure
import Theorems.hex_30.hex_c9.Thm_Formalism_FourierDecayAlt_P_heisenberg_inverse
import Theorems.hex_4d.hex_fe.Thm_Formalism_FourierDecayAlt_P_heisenberg_levi_conjugation_measure
import Theorems.hex_b8.hex_1b.Thm_Formalism_FourierDecayAlt_P_heisenberg_mem_unipotent
import Theorems.hex_d6.hex_81.Thm_Formalism_FourierDecayAlt_P_heisenberg_subgroup_closed
import Theorems.hex_d9.hex_f4.Thm_Formalism_FourierDecayAlt_P_levi_haar_measure_exists
import Theorems.hex_aa.hex_16.Thm_Formalism_FourierDecayAlt_P_matrix_norm_ge_one
import Theorems.hex_c8.hex_f5.Thm_Formalism_FourierDecayAlt_P_norm_power_integrable_sharp
import Theorems.hex_2b.hex_79.Thm_Formalism_FourierDecayAlt_P_rank_one_coordinates_formula
import Theorems.hex_90.hex_ee.Thm_Formalism_FourierDecayAlt_P_stabilizer_integration_formula
import Theorems.hex_91.hex_87.Thm_Formalism_FourierDecayAlt_P_stabilizer_one_parameter_mem
import Theorems.hex_1d.hex_d5.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_base_case
import Theorems.hex_d2.hex_5c.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_exists
import Theorems.hex_7b.hex_f1.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_recursion
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_46.hex_7e.Thm_Formalism_FourierDecayAlt_P_unitary_group_haar_exists
import Theorems.hex_40.hex_8d.Thm_Formalism_FourierDecayAlt_P_weyl_haar_exists
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
namespace ReciprocityTheory.ChartRestriction.DS.Xi
theorem _root_.solution : InductiveHeisenbergInputs :=
  ⟨Formalism.FourierDecayAlt.P.stabilizer_integration_formula,
    Formalism.FourierDecayAlt.P.rank_one_coordinates_formula,
    Formalism.FourierDecayAlt.P.stabilizer_one_parameter_mem,
    Formalism.FourierDecayAlt.P.unipotent_haar_recursion,
    Formalism.FourierDecayAlt.P.unipotent_haar_base_case,
    Formalism.FourierDecayAlt.P.heisenberg_conjugation_by_levi,
    Formalism.FourierDecayAlt.P.heisenberg_levi_conjugation_measure,
    Formalism.FourierDecayAlt.P.heisenberg_inverse,
    Formalism.FourierDecayAlt.P.heisMul_statement,
    Formalism.FourierDecayAlt.P.heisenberg_mem_unipotent,
    Formalism.FourierDecayAlt.P.heisenberg_subgroup_closed,
    Formalism.FourierDecayAlt.P.heisenberg_haar_measure,
    Formalism.FourierDecayAlt.P.conjugation_invariance_every_setting,
    Formalism.FourierDecayAlt.P.weyl_subgroup_compact,
    Formalism.FourierDecayAlt.P.norm_power_integrable_sharp,
    Formalism.FourierDecayAlt.P.matrix_norm_ge_one,
    Formalism.FourierDecayAlt.P.haar_measure_unique_up_to_scalar,
    Formalism.FourierDecayAlt.P.haar_measure_inversion,
    Formalism.FourierDecayAlt.P.compact_group_haar_exists,
    Formalism.FourierDecayAlt.P.unitary_group_closed,
    Formalism.FourierDecayAlt.P.unipotent_radical_closed,
    Formalism.FourierDecayAlt.P.weyl_subgroup_closed,
    Formalism.FourierDecayAlt.P.levi_haar_measure_exists,
    Formalism.FourierDecayAlt.P.weyl_haar_exists,
    Formalism.FourierDecayAlt.P.unipotent_haar_exists,
    Formalism.FourierDecayAlt.P.unitary_group_haar_exists,
    Formalism.FourierDecayAlt.P.heisenberg_action_formula⟩
end ReciprocityTheory.ChartRestriction.DS.Xi
