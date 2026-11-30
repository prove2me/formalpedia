-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Hz.int_fej_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:50:28.082267+00:00
-- url     : https://prove2.me/submissions/54219bd7-8811-4be0-9c8d-739aba57c98b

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
import Theorems.hex_ff.hex_aa.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_ch_add
import Theorems.hex_3a.hex_8d.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_ch_int
import Theorems.hex_09.hex_4a.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_int_ch
import Theorems.hex_69.hex_79.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_fw_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate BoundedContinuousFunction NNReal ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.MainNotions.InterlacingSignCuts.Hz
namespace Formalism.MainNotions.InterlacingSignCuts.Hz
theorem _root_.solution {d : ℕ} (φ : (Fin d → ℤ) → ℂ) (N : ℕ) (n : Fin d → ℤ) (hn : -n ∈ box d N) :
    ∫ x : Tor d, fej φ N x * ch n x = ((fw N n : ℝ) : ℂ) * φ n := by
  classical
  have e : ∀ x : Tor d, fej φ N x * ch n x = ∑ σ ∈ box d N, (((fw N σ : ℝ) : ℂ) * φ (-σ)) * ch (σ + n) x := by
    intro x
    rw [fej, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by rw [ch_add]; ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun σ _ => (ch_int _ _).const_mul _)]
  simp_rw [integral_const_mul, int_ch]
  have : ∀ σ : Fin d → ℤ, (σ + n = 0) ↔ (σ = -n) := fun σ => eq_neg_iff_add_eq_zero.symm
  simp_rw [this, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' , if_pos hn, fw_neg, neg_neg]
end Formalism.MainNotions.InterlacingSignCuts.Hz
