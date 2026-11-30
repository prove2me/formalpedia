-- Prove2me | Theorems.hex_03.hex_11.Thm_Formalism_MainNotions_BridgeLemma_family_theorem_S_of_pointwise
-- name    : Formalism.MainNotions.BridgeLemma.family_theorem_S_of_pointwise
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:47.394134+00:00
-- url     : https://prove2.me/theorems/03111478-181b-5308-8774-130e12c461a5
-- title:
--   Bridge Lemma: family theorem S of pointwise
-- statement:
--   The Bridge Lemma construction uses the family theorem S of pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L417-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SmoothBigCellSectionsExist.lean#L417-L437

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.BridgeLemma.family_theorem_S_of_pointwise {eps : ℝ} (Fm : FamP eps) {C0 Cg cb Cu cT CT CA CA' Ce₀ Ce : ℝ} (hCA : 0 ≤ CA)
    (hCl : 8 ≤ sCl Fm)
    (H : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
      hyp (Fm.D x i) (Fm.L x i) C0 (sC' Fm) (sCl Fm) Cg cb Cu cT CT →
      ∃ (X : TermTie (Fm.D x i)) (Cw : ℝ) (Y : ∀ u u', LoopTie (Fm.D x i) (Fm.L x i) X u u' Cw)
        (Z : TermLocs (Fm.D x i) X) (cN : (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ)
        (Vm : ValMap (Fm.D x i).R.k (Fm.D x i).R.rS),
        SpectralWeightsCM (Fm.D x i) (Fm.L x i) X Cw Y Vm ∧ admA (Fm.D x i) CA CA' 5 Vm ∧ GlobalLatticeMajorantHypothesis (Fm.D x i) Z cN ∧
        ColumnSpaceRanks (Fm.D x i) Z cN ∧ ArithmeticGlobalModelCondition (Fm.D x i) cN ∧ AmplitudeIsBesselCoefficient (Fm.D x i) (Fm.L x i) X Cw Y ∧
        DensityBound (Fm.D x i) X Z Ce₀ ∧ ColumnDominationBound (Fm.D x i) (Fm.L x i) X Cw Y Z cN Vm ∧
        ConstantBoundAlt (Fm.D x i) (Fm.L x i) X Cw Y Z cN ∧ (1 + eSum (Fm.D x i) Ce₀) * Real.exp (8 * qS (Fm.D x i)) ≤ 1 + eSum (Fm.D x i) Ce) :
    ConclusionF1 Fm C0 Cg cb Cu cT CT CA CA' Ce := by sorry
