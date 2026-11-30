-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.latSum_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:41:59.515521+00:00
-- url     : https://prove2.me/submissions/d598ca0c-64e5-4cac-b246-63e7a42e4de2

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
import Theorems.hex_03.hex_38.Thm_Formalism_MainNotions_InterlacingSignCuts_f_pos
import Theorems.hex_6a.hex_22.Thm_Formalism_MainNotions_InterlacingSignCuts_latSum_eq_of_core
import Theorems.hex_d0.hex_7b.Thm_Formalism_MainNotions_InterlacingSignCuts_nrmHalf_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped nonZeroDivisors
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (aa : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E), aa ≠ 0 →
    ∀ (x : D.what₂.Tau → ℝ) (Θ : ℝ) (K : ℕ), (∀ v, 0 < x v) → 2 < Θ → 3 ≤ K →
      Θ ^ D.R.f ≤ nrmHalf D aa / ∏ v, x v →
      ∀ S : Finset D.host.E, (∀ l ∈ S, l ∈ aa ∧ l ≠ 0) →
        ∑ l ∈ S, ∏ v, minFac (x v) ‖plEmb D v l‖ K ≤ (C * Θ ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f := by
  obtain ⟨C, hC⟩ := latSum_eq_of_core
  refine ⟨|C|, abs_nonneg C, fun D aa haa x Θ K hx hΘ hK hle S hS => ?_⟩
  have hf : D.R.f ≠ 0 := (f_pos D).ne'
  set Q : ℝ := nrmHalf D aa / ∏ v, x v with hQ
  have hQ0 : 0 ≤ Q := div_nonneg (nrmHalf_pos D aa haa).le (Finset.prod_nonneg fun v _ => (hx v).le)
  set Θ' : ℝ := Q ^ ((D.R.f : ℝ)⁻¹) with hΘ'
  have hpow : Θ' ^ D.R.f = Q := Real.rpow_inv_natCast_pow hQ0 hf
  have hΘ'0 : 0 ≤ Θ' := Real.rpow_nonneg hQ0 _
  have hΘle : Θ ≤ Θ' := by
    refine (pow_le_pow_iff_left₀ (by linarith) hΘ'0 hf).1 ?_
    rw [hpow]; exact hle
  have h1 := hC D aa haa x Θ' K hx (lt_of_lt_of_le hΘ hΘle) hK hpow S hS
  refine le_trans h1 ?_
  have hK' : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hexp : -((K : ℝ) - 5 / 2) ≤ 0 := by linarith
  have h2 : Θ' ^ (-((K : ℝ) - 5 / 2)) ≤ Θ ^ (-((K : ℝ) - 5 / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hΘle hexp
  have h3 : 0 ≤ Θ' ^ (-((K : ℝ) - 5 / 2)) := Real.rpow_nonneg hΘ'0 _
  calc (C * Θ' ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f ≤ |(C * Θ' ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f| := le_abs_self _
    _ = (|C| * Θ' ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f := by rw [abs_pow, abs_mul, abs_of_nonneg h3]
    _ ≤ (|C| * Θ ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h3) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) _
end Formalism.MainNotions.InterlacingSignCuts
