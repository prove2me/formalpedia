-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.weightStatement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:39.515545+00:00
-- url     : https://prove2.me/submissions/40783091-ac83-410b-a6b6-80d9202f7af2

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_5d.hex_9e.Thm_Formalism_MainNotions_BridgeLemma_weightStatement_of_section
import Theorems.hex_0f.hex_90.Thm_Formalism_MainNotions_BridgeLemma_cell_weight_lemma
import Theorems.hex_13.hex_94.Thm_Formalism_MainNotions_BridgeLemma_weight_admissible_mono
import Theorems.hex_90.hex_53.Thm_Formalism_MainNotions_BridgeLemma_constant_bound_mono
import Theorems.hex_e7.hex_8a.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_sectionExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 A Cn C1 CPT Cc C : ℝ) (hCn : 0 ≤ Cn)
    (hC : max CPT 0 + max Cc 0 + 6 ≤ C) : VanishingOnXAndXPlusBranching.HodgeTateFromSandwich D large₂ C' Cl Cg cb Cu cT CT C0 A Cn C1 CPT Cc C :=
  fun hA1 hP1 => weightStatement_of_section D large₂ C' Cl Cg cb Cu cT CT C0 A Cn C1 (max CPT 0) (max Cc 0) C (cell_weight_lemma D)
    Formalism.FourierDecayAlt.P.SettingConstruction.sectionExists hCn (le_max_right _ _) (le_max_right _ _) hC
    (weight_admissible_mono D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CPT _ (le_max_left _ _) hA1)
    (constant_bound_mono D large₂ C' Cl Cg cb Cu cT CT C0 C1 Cc _ (le_max_left _ _) hP1)
end Formalism.MainNotions.BridgeLemma
