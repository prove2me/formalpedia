-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__szPos_of_ThmAHyp_9aca09f68684
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:49.397271+00:00
-- url     : https://prove2.me/submissions/b078c8b0-2864-4e15-9087-44cecc17ce73

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_49.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormBallVolumes
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarScaling
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e7.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaBOfComponents
import Definitions.hex_61.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChangeOfVariablesXy
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
import Definitions.hex_cf.hex_bf.Def_Formalism_HermitianCurvature_StatementTC
import Definitions.hex_cd.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RecursionWithDensities
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Theorems.hex_69.hex_ad.Thm_P2M_Formalism_MainNotions_BridgeLemma__ta_q_ne_b55c7378da9e
import Theorems.hex_3e.hex_8b.Thm_P2M_Formalism_MainNotions_BridgeLemma__ta_supBe_pos_fe111fd41ba7
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₅
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.FourierDecayAlt.TA Formalism.MainNotions.InterlacingSignCuts
attribute [local instance] Classical.propDecidable
namespace Formalism.MainNotions.BridgeLemma₅
theorem _root_.solution {D : D7} {C : ℝ} {Kst : ℕ} {δ : D.host.E} {T T' : ℝ} {x : D.what₂.Tau → LocalDataRealPlace D} {L : LatticeDataWithDual D}
    {Kd : KernelData D} {B : D.what₂.Tau → LocBessel D.R.k D.R.rS}
    {f : ∀ v, Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → ((B v).Wq →L[ℂ] (B v).Wp)}
    {μsec : D.what₂.Tau → ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ} (hC : 0 < C)
    (h : ThmAHyp D C Kst δ T T' x L Kd B f μsec) : SzPos C C (Nlet D Kst) T T' δ x := by
  obtain ⟨h1, _, h3, _, _, _, h7, h8, _, _, h11, h12, h13⟩ := h
  have hK0 : (0 : ℝ) < (Kst : ℝ) := by exact_mod_cast (by omega : 0 < Kst)
  have hN : 0 < Nlet D Kst := by unfold Nlet; positivity
  have hT : ∀ v : D.what₂.Tau, 0 < T := fun v => (h7 v).1.2.2.2.1 ▸ (B v).hz.2
  have hT' : ∀ v : D.what₂.Tau, 0 < T' := fun v => (h7 v).1.2.2.2.2.1 ▸ (B v).hz'.2
  have hka : ∀ v, 0 < kaV D δ v := fun v =>
    div_pos (by positivity) (norm_pos_iff.2 ((map_ne_zero (plEmb D v)).2 h3.1))
  have hba : ∀ v, 0 < (x v).b - (x v).a := fun v => lt_of_lt_of_le (by positivity) (h13 v)
  have hq : ∀ v, ∀ Y ∈ Set.Icc (x v).a (x v).b, qPoly T T' (x v).u (x v).u' (Y : ℂ) ≠ 0 := fun v Y hY =>
    ta_q_ne (k_le_nS D) (x v).u (x v).u' (x v).lam T T' (hT v) (hT' v) _ (h11 v) (h8 v).1 (h8 v).2 Y hY
  have hs : ∀ v, 0 < supBe D (kaV D δ v) T T' (x v) (Set.Icc (x v).a (x v).b) := fun v =>
    ta_supBe_pos D _ T T' (x v) (hka v) _ _ (by linarith [hba v]) (hq v)
  have hs1 : ∀ v, 0 < supBe D (kaV D δ v) T T' (x v) (Set.Icc (x v).a1 (x v).b1) := fun v => by
    obtain ⟨e1, _, e3, e4⟩ := h12 v
    have e5 : 0 < Nlet D Kst ^ 3 / 2 := by positivity
    refine ta_supBe_pos D _ T T' (x v) (hka v) _ _ (by linarith) fun Y hY => hq v Y ⟨le_trans e1 hY.1, le_trans hY.2 e3⟩
  refine ⟨fun i v => ?_, fun b s v => ?_, fun b v => ?_⟩
  · unfold szX xSz
    refine mul_pos (mul_pos hC ?_) (pow_pos (div_pos (mul_pos (mul_pos hC (hka v)) hN) (hba v)) _)
    split_ifs
    · exact hs1 v
    · exact hs v
  · unfold szL LamSz
    exact mul_pos (mul_pos hC (hs v)) (pow_pos (div_pos (mul_pos (mul_pos hC (hka v)) hN) (hba v)) _)
  · unfold szP LamPSz
    exact Real.sqrt_pos.2 (mul_pos (mul_pos (mul_pos (mul_pos hC (hs v)) (pow_pos (hka v) _))
      (Real.rpow_pos_of_pos (mul_pos (hT v) (hT' v)) _)) (pow_pos (div_pos (mul_pos hC hN) (hba v)) _))
end Formalism.MainNotions.BridgeLemma₅
