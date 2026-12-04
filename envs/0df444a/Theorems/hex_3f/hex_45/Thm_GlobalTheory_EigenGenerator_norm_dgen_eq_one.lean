-- Prove2me | Theorems.hex_3f.hex_45.Thm_GlobalTheory_EigenGenerator_norm_dgen_eq_one
-- name    : GlobalTheory.EigenGenerator.norm_dgen_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:40:35.601134+00:00
-- url     : https://prove2.me/theorems/3f4588f0-5f99-5a86-ac25-6eac58928cb9
-- title:
--   Eigen Generator: norm dgen eq one
-- statement:
--   The Eigen Generator construction uses the norm dgen eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormDgenEqOne.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormDgenEqOne.lean#L9-L18

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormDgenEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Classical
open GlobalTheory GlobalTheory.EigenGenerator

theorem GlobalTheory.EigenGenerator.norm_dgen_eq_one : ∀ (D : D7) (cD : D.what₂.Tau → ℂ), Formalism.L2.Ker.IsDgen D cD → ∀ (p : ℕ) [Fact p.Prime] (lm : Qbar →+* ℂ_[p]), p = D.host.d → ∀ τ, ‖lamC lm (cD τ)‖ = 1 := by sorry
