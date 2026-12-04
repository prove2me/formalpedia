-- Prove2me | Theorems.hex_04.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_continuous_toMat_b5e243714d70
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_continuous_toMat_b5e243714d70
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:03.250505+00:00
-- url     : https://prove2.me/theorems/04bb59f8-2c0e-5c70-943d-994f54f7f1c3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA admitted continuous to Mat b5e243714d70: P2 M Global Theory Companion Theory Hypotheses  HCA admitted continuous to Mat b5e243714d70
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA admitted continuous to Mat b5e243714d70 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA admitted continuous to Mat b5e243714d70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L28-L30

import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_9c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SecondCountableGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open MeasureTheory CompanionTheory.D.gk.admitted
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.admitted
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_continuous_toMat_b5e243714d70 {G : Set (Matrix (Fin n) (Fin n) ℂ)} {hG : IsLinRed G} :
    Continuous (toMat : grp hG → Matrix (Fin n) (Fin n) ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«admitted».«continuous_toMat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_continuous_toMat_b5e243714d70
