-- Prove2me | Theorems.hex_10.hex_43.Thm_GlobalTheory_PlaneSU_det_qm
-- name    : GlobalTheory.PlaneSU.det_qm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:33:36.24848+00:00
-- url     : https://prove2.me/theorems/10432422-8ad8-56f5-a320-e47e3155796c
-- title:
--   Plane SU: det qm
-- statement:
--   The Plane SU construction uses the det qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbUnitary.lean#L108-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbUnitary.lean#L108-L113

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Quaternion
open GlobalTheory GlobalTheory.PlaneSU
open Formalism.UG
variable {S T : Type} [CommRing S] [CommRing T]
variable (ι : S →+* T) (θ : T) {a b : S}

theorem GlobalTheory.PlaneSU.det_qm (hθ : θ * θ = ι a) (x : ℍ[S, a, b]) : (qm ι θ x).det = ι (GlobalTheory.QSA.nrm x) := by sorry
