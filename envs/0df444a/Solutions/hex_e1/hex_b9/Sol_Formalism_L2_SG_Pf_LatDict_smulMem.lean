-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.smulMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:06:36.179637+00:00
-- url     : https://prove2.me/submissions/65e7dd27-b35b-485e-9e37-a2eaab43fb78

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_c3.hex_83.Thm_Bl_CyclicComponents_goal1
import Theorems.hex_06.hex_c3.Thm_Bl_DetNormLeProdRows_goal1
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_91.hex_88.Thm_Bl_NatMulIsIntegral_goal1
import Theorems.hex_40.hex_06.Thm_Bl_NearbyExistence_goal1
import Theorems.hex_53.hex_86.Thm_Bl_VolumeRatioCancellation_goal1
import Theorems.hex_79.hex_dc.Thm_Bl_general_b_fact_left_alt_goal1
import Theorems.hex_f6.hex_0f.Thm_Bl_general_b_fact_left_form_goal1
import Theorems.hex_89.hex_70.Thm_Bl_general_b_fact_right_alt_form_goal1
import Theorems.hex_aa.hex_15.Thm_Bl_general_b_fact_right_last_goal1
import Theorems.hex_a2.hex_12.Thm_Bl_general_b_fact_right_rest_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_de.hex_23.Thm_Bl_general_b_fact_second_last_goal1
import Theorems.hex_cd.hex_a6.Thm_Bl_general_b_fact_second_rest_goal1
import Theorems.hex_11.hex_f2.Thm_Bl_general_b_fact_second_variant_goal1
import Theorems.hex_49.hex_e2.Thm_Bl_general_b_fact_third_ter_form_goal1
import Theorems.hex_b6.hex_36.Thm_Bl_general_b_fact_upper_version_goal1
import Theorems.hex_27.hex_1d.Thm_P2M_Bl_general_b_fact_second_______goal1_d3261d09d138
import Theorems.hex_15.hex_df.Thm_P2M_Bl_general_b_fact_second______goal1_b283150bff17
import Theorems.hex_f3.hex_eb.Thm_P2M_Bl_general_b_fact_third_______goal1_4ace80324855
import Theorems.hex_6b.hex_7a.Thm_P2M_Bl_general_b_fact_third______goal1_8a6e23b527cd
import Theorems.hex_11.hex_9c.Thm_P2M_Bl_general_b_fact_third_____goal1_dd5cc179dc85
import Theorems.hex_a9.hex_e3.Thm_P2M_Bl_general_b_fact_third__goal1_122fd7030837


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution {K W : Type} [Field K] [NumberField K] [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] (Λ : Submodule (𝓞 K) W) [hΛ : Submodule.IsLattice K Λ] (v : W) :
    ∃ s : 𝓞 K, s ≠ 0 ∧ s • v ∈ Λ := by
  first | exact Bl.general_b_fact_third_ter_form.goal1 .. | (apply Bl.general_b_fact_third_ter_form.goal1 <;> assumption) | (intros; apply Bl.general_b_fact_third_ter_form.goal1 <;> assumption)
end Formalism.L2.SG.Pf.LatDict
