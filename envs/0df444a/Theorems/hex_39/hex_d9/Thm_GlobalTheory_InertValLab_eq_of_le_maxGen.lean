-- Prove2me | Theorems.hex_39.hex_d9.Thm_GlobalTheory_InertValLab_eq_of_le_maxGen
-- name    : GlobalTheory.InertValLab.eq_of_le_maxGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:11.320208+00:00
-- url     : https://prove2.me/theorems/39d9f464-576e-52be-a8f5-08d60c1e7de3
-- title:
--   Inert Val Lab: eq of le max Gen
-- statement:
--   The Inert Val Lab construction uses the eq of le max Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertValuesIffInertLabelsCarriedEigensystems.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertValuesIffInertLabelsCarriedEigensystems.lean#L58-L64

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_56.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatchedSphericalPairsCommuteCompositeLiftStatement
import Definitions.hex_15.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabelThetaLiftSpaceIffDualStatement
import Definitions.hex_7e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorsRowsRationalSelfAdjointLabelsStatement
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalDoubleCosetLabelIffDecreasingStatement
import Definitions.hex_62.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualAntitoneListIffInertPrimeHeckeExponents
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_58.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperatorsStatement
import Definitions.hex_76.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertValuesIffInertLabelsCarriedEigensystems
import Theorems.hex_e3.hex_df.Thm_Formalism_L2_NCov_eq_of_le_maxGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
noncomputable section
open GlobalTheory GlobalTheory.InertValLab

theorem GlobalTheory.InertValLab.eq_of_le_maxGen {K V : Type} [Field K] [AddCommGroup V] [Module K V] (f : Module.End K V) (a b : K)
    (S : Submodule K V) (hS : S ≠ ⊥) (ha : S ≤ f.maxGenEigenspace a) (hb : S ≤ f.maxGenEigenspace b) : a = b := by sorry
