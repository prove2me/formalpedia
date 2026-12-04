-- Prove2me | Theorems.hex_41.hex_d0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_deriv_02c77df694dd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_deriv_02c77df694dd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:11.222931+00:00
-- url     : https://prove2.me/theorems/41d0b282-c128-5032-bbfc-64cc9d6c497c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA smooth deriv 02c77df694dd: P2 M Global Theory Companion Theory Hypotheses  HCA smooth deriv 02c77df694dd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA smooth deriv 02c77df694dd construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA smooth deriv 02c77df694dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdmissibleOfIwasawaDecomposition.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdmissibleOfIwasawaDecomposition.lean#L51-L52

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_c2.hex_de.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Jets__IsPermissibleOfCentre_4e7783df260ef758
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExp
import Definitions.hex_fa.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFinite
import Definitions.hex_5c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviSubmoduleDense
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_56.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsIsotypicSum
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Definitions.hex_0e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RpowNegLeOfDichotomy
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Definitions.hex_49.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitaryIwasawaLeviOne
import Definitions.hex_9c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SecondCountableGrp
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Definitions.hex_5b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsBasisLieOfOrthogonal
import Definitions.hex_91.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SumSquaresComm
import Definitions.hex_1c.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WordBoundOfDelta
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
import Definitions.hex_67.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IterateRealSmul
import Definitions.hex_6b.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdmissibleOfIwasawaDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_deriv_02c77df694dd : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hv : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G), HasDerivAt (fun t : ℝ => π (NormedSpace.exp (t • X)) v) (dRep π X v) 0 ∧ IsSmoothVec G π (dRep π X v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«smooth_deriv» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_smooth_deriv_02c77df694dd
