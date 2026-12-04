-- Prove2me | Theorems.hex_30.hex_84.Thm_GlobalTheory_IntTate_move_le
-- name    : GlobalTheory.IntTate.move_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:37:58.169474+00:00
-- url     : https://prove2.me/theorems/30846a87-6531-5f2f-a6de-3bf827ff7404
-- title:
--   Int Tate: move le
-- statement:
--   The Int Tate construction uses the move le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTateInertiaCyclotomicTwistTorsion.lean#L361-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTateInertiaCyclotomicTwistTorsion.lean#L361-L370

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.IntTate.move_le (j n : ℕ) (z : PadicAlgCl l) (hz : IsPrimitiveRoot z (l ^ (n + 1))) (x : PadicAlgCl l) (ε : ℝ)
    (σ : PadicAlgCl l ≃ₐ[W] PadicAlgCl l) (h : σ z = z) (H : ‖σ x - emb l (chi W σ ^ j) * x‖ ≤ ε) :
    ‖σ x - x‖ ≤ ε + ((l : ℝ)⁻¹) ^ (n + 1) * ‖x‖ := by sorry
