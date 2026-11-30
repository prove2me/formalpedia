-- Prove2me | Theorems.hex_19.hex_41.Thm_UpperTheory_GalC_Alg_length_le_of_span
-- name    : UpperTheory.GalC.Alg.length_le_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:42.402647+00:00
-- url     : https://prove2.me/theorems/19414ede-09c4-4bcf-bb03-0dc846ea771f
-- title:
--   Alg: length le of span
-- statement:
--   The Alg construction uses the length le of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/LengthLeOfSpan.lean#L9-L29

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_d9.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_LengthLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct

theorem UpperTheory.GalC.Alg.length_le_of_span {O Q C : Type} [CommRing O] [AddCommGroup Q] [Module O Q] [AddCommGroup C] [Module O C] {m : ℕ}
    (b : Fin m → Q) (hb : Submodule.span O (Set.range b) = ⊤) (π : Q →ₗ[O] C) (hπ : Function.Surjective π) (A : O)
    (hA : ∀ q, A • π q = 0) : Module.length O C ≤ m * Module.length O (O ⧸ Ideal.span {A}) := by sorry
