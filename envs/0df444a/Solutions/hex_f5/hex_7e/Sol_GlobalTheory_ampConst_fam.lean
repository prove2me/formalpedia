-- Prove2me | solution 1 for GlobalTheory.ampConst_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:48:47.026124+00:00
-- url     : https://prove2.me/submissions/b7512285-3906-48cd-b590-750cc8ba152a

import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_c2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpBoundsUniformOfInputs
import Theorems.hex_90.hex_fb.Thm_GlobalTheory_ampConst_of_rd_le_b
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_family_sizes_eventually_large


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
noncomputable section
open GlobalTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.S.Cnt Formalism.FourierDecayAlt
open scoped ENNReal
namespace GlobalTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cg cb Cu cT CT C0 C1 CS : ℝ)
    (hS : OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.adm11 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 C1 CS)
    (hW : VanishingOnXAndXPlusBranching.FamilyTwelfthHypothesis Fm) :
    OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.Conclusion1 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 C1 (CS + Cg + 2) := by
  unfold OwnEv at hS ⊢
  obtain ⟨x0, hx0⟩ := hS
  obtain ⟨x1, hx1⟩ := family_sizes_eventually_large eps Fm 0
  refine ⟨max x0 x1, fun x hx i => ?_⟩
  have h1 := hx0 x (le_trans (le_max_left _ _) hx) i
  have h2 := (hx1 x (le_trans (le_max_right _ _) hx) i).2.2.2.2.1
  exact ampConst_of_rd_le_b (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 _ _ (CS + Cg + 2) h2
    (by linarith) h1 (hW x i)
end GlobalTheory
