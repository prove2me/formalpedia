-- Prove2me | Theorems.hex_0a.hex_41.Thm_Formalism_MainNotions_InterlacingSignCuts_SP_assemble
-- name    : Formalism.MainNotions.InterlacingSignCuts.SP.assemble
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:05:47.222638+00:00
-- url     : https://prove2.me/theorems/0a41711b-9209-58f9-af87-1353c0a81fac
-- title:
--   SP: assemble
-- statement:
--   The SP construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OscillatoryIntegralBounds.lean#L1986-L2067
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OscillatoryIntegralBounds.lean#L1986-L2067

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped ContDiff Real
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.SP

theorem Formalism.MainNotions.InterlacingSignCuts.SP.assemble (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x₀ σ μ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (S : Set ℝ) (hS : IsCompact S) (p : ℝ → ℂ) (hp : ContDiff ℝ ∞ p) (hpS : Function.support p ⊆ S)
    (η : ℝ → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : η 0 = 1)
    (hsub : ∀ l : ℝ, Iph φ l p = cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) *
      ∫ v : ℝ, cexp (I * ((l : ℂ) * ((σ : ℂ) * (v : ℂ) ^ 2 / 2))) * η v)
    (hstep : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → Function.support f ⊆ S → ∃ c : ℝ → ℂ, ContDiff ℝ ∞ c ∧
      Function.support c ⊆ S ∧ ∀ x, f x = (f x₀ / (√μ : ℝ)) * p x + ((deriv φ x : ℝ) : ℂ) * c x)
    (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (haS : Function.support a ⊆ S) :
    ∃ C : ℝ, ∀ l : ℝ, 1 ≤ l →
      ‖Iph φ l a - cexp (I * ((l : ℂ) * (φ x₀ : ℂ))) *
        (((√(2 * π / l) : ℝ) : ℂ) * cexp (I * (π * σ / 4))) * (a x₀ / (√μ : ℝ))‖ ≤ C / (l * √l) := by sorry
