-- Prove2me | Theorems.hex_12.hex_a3.Thm_GlobalTheory_PlaceComponents_vecOf_smul
-- name    : GlobalTheory.PlaceComponents.vecOf_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:34.659173+00:00
-- url     : https://prove2.me/theorems/12a39d57-694f-522a-8b74-435b1bfd1029
-- title:
--   Place Components: vec Of smul
-- statement:
--   The Place Components construction uses the vec Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceNorm.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsTraceNorm.lean#L85-L91

import Mathlib
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceComponents
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ}

theorem GlobalTheory.PlaceComponents.vecOf_smul (c : D.host.K) (A : Matrix (Fin N') (Fin N) D.host.E) :
    vecOf D cc δ ((c : D.host.E) • A) = D.host.φ₀ (c : D.host.E) • vecOf D cc δ A := by sorry
