-- Prove2me | Theorems.hex_1f.hex_76.Thm_GlobalTheory_PlaneSU_qm_sub
-- name    : GlobalTheory.PlaneSU.qm_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:22.418889+00:00
-- url     : https://prove2.me/theorems/1f76e427-c784-5126-98f5-a3a15b8c5837
-- title:
--   Plane SU: qm sub
-- statement:
--   The Plane SU construction uses the qm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbUnitary.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbUnitary.lean#L97-L98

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

theorem GlobalTheory.PlaneSU.qm_sub (x y : ℍ[S, a, b]) : qm ι θ (x - y) = qm ι θ x - qm ι θ y := by sorry
