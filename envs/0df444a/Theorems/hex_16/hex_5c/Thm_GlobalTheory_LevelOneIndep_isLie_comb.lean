-- Prove2me | Theorems.hex_16.hex_5c.Thm_GlobalTheory_LevelOneIndep_isLie_comb
-- name    : GlobalTheory.LevelOneIndep.isLie_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:32:01.314185+00:00
-- url     : https://prove2.me/theorems/165cf06e-cabd-5784-880b-2987e60fecdb
-- title:
--   Level One Indep: is Lie comb
-- statement:
--   The Level One Indep construction uses the is Lie comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelOneDefectsIndependentModMaximal.lean#L133-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelOneDefectsIndependentModMaximal.lean#L133-L181

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAway
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpPull2Cob1
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstFormalGroupLawNatMultipleEqCoboundarySumStatement
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNatStatement
import Definitions.hex_b7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfForallConstantCoeffZeroStatement
import Definitions.hex_2f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualBasisCoordMemMaximalIdealOfForallApplyStatement
import Definitions.hex_b4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmBasisReductionThickeningStatement
import Definitions.hex_f8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmTangentVectorsBasisDualLieStatement
import Definitions.hex_ca.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelOneDefectsIndependentModMaximal
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_QLogBasis_isLie_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelOneIndep

theorem GlobalTheory.LevelOneIndep.isLie_comb (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] (hv : v.Integers O) (G : PDivGroup p O)
    (d : ℕ) (c : QLog.Chart G d) (E : Type) [CommRing E] [Algebra O E] (hF : IsFrame p E (RingHom.id O))
    (k : ℕ) (e : Fin d ⊕ Fin k → MvPowerSeries (Fin d) E) (lb : Fin k → G.dual.Lie)
    (hQL : ∀ i, QL c.μ ⊤ (e i)) (hLie : ∀ j, c.IsLie (e (Sum.inr j)) (lb j)) (b : Fin k → O) :
    c.IsLie (comb (Sum.elim 0 b) e) (∑ j, b j • lb j) := by sorry
