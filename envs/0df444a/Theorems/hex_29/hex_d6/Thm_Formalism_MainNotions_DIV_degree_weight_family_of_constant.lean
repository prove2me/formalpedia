-- Prove2me | Theorems.hex_29.hex_d6.Thm_Formalism_MainNotions_DIV_degree_weight_family_of_constant
-- name    : Formalism.MainNotions.DIV.degree_weight_family_of_constant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:25:05.813662+00:00
-- url     : https://prove2.me/theorems/29d60d41-a23b-5f93-9b48-6c3485ea9101
-- title:
--   DIV: degree weight family of constant
-- statement:
--   The DIV construction uses the degree weight family of constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L281-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/AdmissibleRank/NormDecompositionCondOfJetConsequence.lean#L281-L291

import Mathlib
import Definitions.hex_dc.hex_85.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_CutKapD
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d1.hex_c2.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_PropositionATypePrimesAdmissible
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_a1.hex_3b.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_NormDecompositionCondOfJetConsequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)
  (XF : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LiftErrorLocal.Loc (Fm.D x i) (Fm.ex x hx i).nch)
include XF

theorem Formalism.MainNotions.DIV.degree_weight_family_of_constant (C1 C2 C3 : ℝ)
    (h : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, LiftErrorLocal.JetConsequence (Fm.D x i) (Fm.L x i) (Fm.ex x hx i).errX C1 C2 C3)
    (hs : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ i : Fm.Ix x, ∀ j τ, 0 ≤ wj (Fm.D x i) j τ)
    (rest : ∃ Cg CT CG Cd CI x0 : ℝ, 0 ≤ Cg ∧ ∀ x, x0 ≤ x → ∀ i : Fm.Ix x,
      WeightDegreeSizes.TypePrimeSizeBound (Fm.D x i) (Fm.L x i) Fm.cX.err (max C3 0 + 2 * max weightDegreeConstant 0) Cg ∧
      WeightDegreeSizes.LevelPrimeBudget (Fm.D x i) (Fm.L x i) CT ∧ WeightDegreeSizes.StabiliserLogBound (Fm.D x i) (Fm.L x i) CG ∧
      WeightDegreeSizes.DiscriminantOffsetBound (Fm.D x i) (Fm.L x i) Cd ∧ WeightDegreeSizes.InertPrimeLossBound (Fm.D x i) (Fm.L x i) Fm.GK Fm.cX.err CI) :
    ∃ C x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, LocalQuadraticParts.adm11 (Fm.D x i) (Fm.L x i) C := by sorry
