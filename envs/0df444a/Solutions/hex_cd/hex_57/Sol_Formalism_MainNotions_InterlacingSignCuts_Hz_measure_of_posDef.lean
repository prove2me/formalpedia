-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Hz.measure_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:28.598329+00:00
-- url     : https://prove2.me/submissions/fd2f3856-6edd-4818-b03a-59ef5550bb3c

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
import Theorems.hex_56.hex_6e.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_posDef_zero
import Theorems.hex_62.hex_dc.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_int_fmu
import Theorems.hex_c0.hex_3c.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_fw_tendsto
import Theorems.hex_1b.hex_3f.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_eventually_mem_box
import Theorems.hex_f4.hex_f7.Thm_Formalism_MainNotions_InterlacingSignCuts_Hz_mass_fmu
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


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
theorem _root_.solution {d : ℕ} {φ : (Fin d → ℤ) → ℂ} (h : Formalism.MainNotions.S.UnitaryLevelOperators.IsPosDefZ φ) :
    ∃ μ : Measure (Tor d), IsFiniteMeasure μ ∧ ∀ n, φ n = ∫ x, ch n x ∂μ := by
  let C : ℝ≥0 := (φ 0).re.toNNReal
  let ν : ℕ → FiniteMeasure (Tor d) := fun N => ⟨fmu φ N, inferInstance⟩
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace (Tor d) C
  have hmem : ∀ N, ν N ∈ {μ : FiniteMeasure (Tor d) | μ.mass ≤ C} := by
    intro N
    show (ν N).mass ≤ C
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (posDef_zero h).1, ← mass_fmu h N]
    exact le_of_eq rfl
  obtain ⟨μ, -, hμ⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map ν)
    (by
      rw [le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' hmem))
  have ht : Tendsto ν (hyperfilter ℕ : Filter ℕ) (𝓝 μ) := hμ
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at ht
  refine ⟨μ, inferInstance, fun n => ?_⟩
  have t1 := ht (BoundedContinuousFunction.mkOfCompact ⟨ch n, ch_cont n⟩)
  have t2 : Tendsto (fun N => ∫ x, ch n x ∂(fmu φ N)) atTop (𝓝 (φ n)) := by
    have a1 : Tendsto (fun N : ℕ => ((fw N n : ℝ) : ℂ) * φ n) atTop (𝓝 (((1 : ℝ) : ℂ) * φ n)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (fw_tendsto n)).mul_const _
    rw [Complex.ofReal_one, one_mul] at a1
    refine a1.congr' ?_
    exact (eventually_mem_box n).mono fun N hN => (int_fmu h N n hN).symm
  have t3 := t2.mono_left Nat.hyperfilter_le_atTop
  exact tendsto_nhds_unique t3 t1
end Formalism.MainNotions.InterlacingSignCuts.Hz
