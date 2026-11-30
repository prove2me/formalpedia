-- Prove2me | Theorems.hex_22.hex_f2.Thm_GlobalTheory_PlaceApprox_approx
-- name    : GlobalTheory.PlaceApprox.approx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:10.810434+00:00
-- url     : https://prove2.me/theorems/22f221cb-f377-5d59-97f3-df6caa3916a5
-- title:
--   Place Approx: approx
-- statement:
--   The Place Approx construction uses the approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRatNear.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsRatNear.lean#L59-L73

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceApprox
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem GlobalTheory.PlaceApprox.approx : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]),
    (∀ m : ℕ, ∃ ε : 𝓞 D.host.K, IsIdem D lam m ε) → ∀ c : D.host.K,
      (‖atP D lam c‖ ≤ 1 → ∀ n : ℕ, ∃ k : ℕ, k < p ^ n ∧ ‖atP D lam c - (k : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ∧
      (‖atPbar D lam c‖ ≤ 1 → ∃ z : ℤ_[p], zc z = atPbar D lam c) := by sorry
