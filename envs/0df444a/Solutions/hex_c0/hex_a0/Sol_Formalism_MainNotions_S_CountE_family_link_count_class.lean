-- Prove2me | solution 1 for Formalism.MainNotions.S.CountE.family_link_count_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:57.275693+00:00
-- url     : https://prove2.me/submissions/16f92db7-f779-44d5-adac-fea8379d92a2

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_b0.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplitsCompletelyIff
import Definitions.hex_f3.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LocalFormOfHypotheses
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Definitions.hex_5f.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_a5.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_WeightedProjectionSumSelfAdjoint
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Theorems.hex_aa.hex_46.Thm_Formalism_MainNotions_BridgeLemma_family_abstract_projector_statement
import Theorems.hex_f7.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_family_decay_of_formula
import Theorems.hex_da.hex_a7.Thm_Formalism_MainNotions_BridgeLemma_family_projector_section_local
import Theorems.hex_ac.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_family_spherical_L1_statement
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.S.CountE
open Formalism.MainNotions.PlaceDegreeData NumberField
variable (P : ∀ I : AutInst, Measure I.Gf → ℕ → (I.Gf → ℂ) → Prop)
namespace Formalism.MainNotions.S.CountE
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {Cres : ℝ} {n₀ : ℕ} {A Cb C c cb : ℝ} (i0 : FamilyFormulaStatement Fm)
    (i5 : DeterminantValueFamily Fm n₀ A Cb) (i6 : CountFamilyClassStatement P Fm Cres n₀ A Cb C c cb) : ShareFamilyAtConstant P Fm Cres n₀ A Cb C c cb := by
  intro hA
  have a1 : admF1 Fm := fun x i => (hA x i).1
  have a2 : admF2 Fm := fun x i => (hA x i).2.1
  have a3 : admF3 Fm := fun x i => (hA x i).2.2.1
  have a4 : admF4 Fm := fun x i => (hA x i).2.2.2.1
  have a5 : admF5 Fm := fun x i => (hA x i).2.2.2.2.1
  have a6 : admF6 Fm := fun x i => (hA x i).2.2.2.2.2.1
  have a7 : admF7 Fm Cres := fun x i => (hA x i).2.2.2.2.2.2.1
  have a8 : admF8 Fm := fun x i => (hA x i).2.2.2.2.2.2.2
  have p0 := i0 ⟨a2, a3⟩
  have p1 := BridgeLemma.family_decay_of_formula Fm p0
  have p2 := BridgeLemma.family_spherical_L1_statement Fm a2 p1
  have p3 := BridgeLemma.family_abstract_projector_statement Fm
  have p4 := BridgeLemma.family_projector_section_local Fm a1 p2 p3
  have p5 := i5 ⟨a1, a6, a8⟩ p1 p4
  exact ⟨p0, p1, p2, p3, p4, p5, i6 ⟨a4, a5, a6, a7, a8⟩ p1 p5⟩
end Formalism.MainNotions.S.CountE
