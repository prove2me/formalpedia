-- Prove2me | Theorems.hex_3e.hex_6e.Thm_GlobalTheory_LieBasisChange_lie_basis
-- name    : GlobalTheory.LieBasisChange.lie_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:10:46.752468+00:00
-- url     : https://prove2.me/theorems/3e6e0d78-25fa-58f2-a919-c714d61e2e5b
-- title:
--   Lie Basis Change: lie basis
-- statement:
--   The Lie Basis Change construction uses the lie basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmTangentVectorsBasisDualLie.lean#L103-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmTangentVectorsBasisDualLie.lean#L103-L142

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedQuasiLogBasisPDivGroupLieDualStatement
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmTangentVectorsBasisDualLie
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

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
open GlobalTheory GlobalTheory.LieBasisChange
open GlobalTheory.QLog
variable {d : ℕ} {O E : Type} [CommRing O] [CommRing E] [Algebra O E]

theorem GlobalTheory.LieBasisChange.lie_basis : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ (E : Type) [CommRing E] [Algebra O E], IsFrame p E (RingHom.id O) → ∀ (k : ℕ) (e : Fin d ⊕ Fin k → MvPowerSeries (Fin d) E), IsBasis c.μ e → (∀ i, cob1 (up E c.μ) (e (Sum.inl i)) = 0) → ∃ lb : Module.Basis (Fin k) O G.dual.Lie, ∀ j, c.IsLie (e (Sum.inr j)) (lb j) := by sorry
