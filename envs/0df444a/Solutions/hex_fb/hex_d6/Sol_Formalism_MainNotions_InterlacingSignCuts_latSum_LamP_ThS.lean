-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.latSum_LamP_ThS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:43:41.850476+00:00
-- url     : https://prove2.me/submissions/7b8f264b-d747-4385-b9e1-b55a05e7f67a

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
import Theorems.hex_d0.hex_7b.Thm_Formalism_MainNotions_InterlacingSignCuts_nrmHalf_pos
import Theorems.hex_e4.hex_d9.Thm_Formalism_MainNotions_InterlacingSignCuts_latSum_of_core
import Theorems.hex_3b.hex_7e.Thm_Formalism_MainNotions_InterlacingSignCuts_prod_div_norm_le_sup
import Theorems.hex_bd.hex_1e.Thm_Formalism_MainNotions_InterlacingSignCuts_ThS_pow_le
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
theorem _root_.solution : ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : D7) (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D)
    (L : LatticeDataWithDual D) (K i : ℕ), 1 ≤ i → i ≤ D.R.rS → L.aaP i (D.R.rS + 2 - i) ≠ 0 →
    (∀ v, 0 < LamPSz D C1 C2 N (kaV D δ v) T T' (x v) i) → 4 < ThS D C1 C2 N T T' δ x L → 3 ≤ K →
    ∀ S : Finset D.host.E, (∀ l ∈ S, l ∈ L.aaP i (D.R.rS + 2 - i) ∧ l ≠ 0) →
      ∑ l ∈ S, ∏ v, minFac (2 * LamPSz D C1 C2 N (kaV D δ v) T T' (x v) i) ‖plEmb D v l‖ K ≤
        (C * (ThS D C1 C2 N T T' δ x L / 2) ^ (-((K : ℝ) - 5 / 2))) ^ D.R.f := by
  obtain ⟨C, hC0, hC⟩ := latSum_of_core
  refine ⟨C, hC0, fun D C1 C2 N T T' δ x L K i h1 h2 haP hx hΘ hK S hS => ?_⟩
  have hP : 0 < ∏ v, LamPSz D C1 C2 N (kaV D δ v) T T' (x v) i := Finset.prod_pos fun v _ => hx v
  have hnP := nrmHalf_pos D _ haP
  refine hC D _ haP _ _ K (fun v => mul_pos two_pos (hx v)) (by linarith) hK ?_ S hS
  have h4 := ThS_pow_le D C1 C2 N T T' δ x L hP hnP (prod_div_norm_le_sup D C1 C2 N T T' δ x L i h1 h2)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, D.what₂.card_Tau, div_pow, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right h4 (by positivity)
end Formalism.MainNotions.InterlacingSignCuts
