-- Prove2me | Theorems.hex_3d.hex_b8.Thm_GlobalTheory_IntTerm_ptMat_injective
-- name    : GlobalTheory.IntTerm.ptMat_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:04:17.30046+00:00
-- url     : https://prove2.me/theorems/3db8243e-bb32-509d-a0b0-c014d12a355a
-- title:
--   Int Term: pt Mat injective
-- statement:
--   The Int Term construction uses the pt Mat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PtMatInjective.lean#L70-L74

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_fc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtMatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]

theorem GlobalTheory.IntTerm.ptMat_injective {m : ℕ} : Function.Injective (ptMat : Point E m → Matrix (Fin m) (Fin m) E) := by sorry
