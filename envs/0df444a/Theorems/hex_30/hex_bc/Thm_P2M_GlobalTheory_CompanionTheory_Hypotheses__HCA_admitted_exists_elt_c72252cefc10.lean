-- Prove2me | Theorems.hex_30.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_elt_c72252cefc10
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_elt_c72252cefc10
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:05:09.856486+00:00
-- url     : https://prove2.me/theorems/30bc775f-a1f1-505d-9af4-e43060ddf658
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists elt c72252cefc10: P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists elt c72252cefc10
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists elt c72252cefc10 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA admitted exists elt c72252cefc10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SecondCountableGrp.lean#L36-L38

import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_9c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SecondCountableGrp
import Theorems.hex_4b.hex_36.Thm_CompanionTheory_D_gk_admitted_exists_elt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_elt_c72252cefc10 {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hG : IsLinRed G) {m : Matrix (Fin n) (Fin n) ℂ} (hm : m ∈ G) :
    ∃ g : grp hG, toMat g = m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«admitted».«exists_elt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_admitted_exists_elt_c72252cefc10
