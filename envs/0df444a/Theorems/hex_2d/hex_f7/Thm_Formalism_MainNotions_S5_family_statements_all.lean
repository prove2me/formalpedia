-- Prove2me | Theorems.hex_2d.hex_f7.Thm_Formalism_MainNotions_S5_family_statements_all
-- name    : Formalism.MainNotions.S5.family_statements_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:48:19.841375+00:00
-- url     : https://prove2.me/theorems/2df7cf96-4312-4f84-8b32-f73cd4bd8b41
-- title:
--   S5: family statements all
-- statement:
--   The S5 construction uses the family statements all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L827-L859
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/AbsoluteAmplitudeSecondOfSource.lean#L827-L859

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.S.TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    Formalism.MainNotions.S.LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)

theorem Formalism.MainNotions.S5.family_statements_all (c : ℝ)
    (Sa : VanishingOnXAndXPlusGlobal.KudlaFamilyStatement Fm) (S48 : VanishingOnXAndXPlusGluing.KudlaFamilyStatement Fm) (Sc : ∀ C1', VanishingOnXAndXPlusBranching.KudlaFamilyStatement Fm C1') (Sb : VanishingOnXAndXPlusMass.KudlaFamilyStatement Fm)
    (Sd : VanishingOnXAndXPlus.KudlaFamilyStatement Fm C1 X Y c) (S28 : AuxiliaryNormPrimes.KudlaFamilyStatement Fm C1 X Y c)
    (h27 : ∀ Cg cb Cu cT CT C0, LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT)
    (hPT : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelOneParameter Fm Cg cb Cu cT CT C0 C1') (hMOM : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1')
    (hJ90p : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyDegreeRatioUnitStep Fm Cg cb Cu cT CT C0 C1')
    (hM1 : AuxiliaryNormPrimes.SecondSizeStatement Fm) (hMV : AuxiliaryNormPrimes.FamilyGaugeMassVolumes Fm)
    (hM2 : AuxiliaryNormPrimes.BesselFormLine Fm) (hmult : AuxiliaryNormPrimes.UnitaryBranchingMultiplicityOne) (hhad : AuxiliaryNormPrimes.HadamardDeterminantInequality) (htr : AuxiliaryNormPrimes.BanaszczykTransferenceBound) (hmk : AuxiliaryNormPrimes.MinkowskiFiniteSubgroupOrder)
    (hWeyl : VanishingOnXAndXPlusBranching.FamilyTwelfthHypothesis Fm) (hGlue : VanishingOnXAndXPlusGlobal.admF1 Fm) (hKron : VanishingOnXAndXPlusGlobal.admF3 Fm)
    (hSW : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.LocalGenericDensity Fm Cg cb Cu cT CT C0 A) (hForm : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyFormulaUnderLoopData Fm Cg cb Cu cT CT C0 A)
    (hE : ∀ Cg cb Cu cT CT C0, EpsTF Fm Cg cb Cu cT CT C0) (hTl : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyCriticalTemperatureLower Fm Cg cb Cu cT CT C0)
    (hSum : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelFiniteSums Fm Cg cb Cu cT CT C0 C1') (hDl : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelDifferenceOperator Fm Cg cb Cu cT CT C0 C1')
    (hJ90 : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyBesselDegreeNormalization Fm Cg cb Cu cT CT C0 C1') (hSchur : ∀ Cg cb Cu cT CT C0 C1', VanishingOnXAndXPlusBranching.FamilyWeylAndVandermonde Fm Cg cb Cu cT CT C0 C1')
    (hHH : ∀ Cg cb Cu cT CT C0 A, VanishingOnXAndXPlus.FamilyTermMassEstimate Fm Cg cb Cu cT CT C0 A) (hVol : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyTermVolumeBound Fm C1 X Y Cg cb Cu cT CT C0 A)
    (hWeylU : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0) :
    VanishingOnXAndXPlusGlobal.ConclusionOnFamily Fm ∧ VanishingOnXAndXPlusGluing.OrbitValuationBound Fm ∧ (∀ C1', VanishingOnXAndXPlusBranching.OrbitValuationBound Fm C1') ∧ VanishingOnXAndXPlusMass.ConclusionOnFamily Fm ∧ VanishingOnXAndXPlus.OrbitValuationBound Fm c ∧ AuxiliaryNormPrimes.OrbitValuationBound Fm c := by sorry
