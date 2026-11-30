-- Prove2me | Theorems.hex_1a.hex_3c.Thm_GlobalTheory_Shin_shLift_isometry
-- name    : GlobalTheory.Shin.shLift_isometry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:40.36921+00:00
-- url     : https://prove2.me/theorems/1a3c2cd8-ecf2-5fab-84c3-25f746038568
-- title:
--   Shin: sh Lift isometry
-- statement:
--   The Shin construction uses the sh Lift isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftClassFunctionIsometry.lean#L15-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftClassFunctionIsometry.lean#L15-L81

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIsGaloisTwistedNormGLMulCardGLStatement
import Definitions.hex_16.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLiftClassFunction
import Definitions.hex_eb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjOfIsConjGlFieldExtensionInclusionStatement
import Definitions.hex_1c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftClassFunctionIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.shLift_isometry : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'),
    (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (f f' : GL (Fin n) F → ℂ), IsCl f → IsCl f' →
    (Nat.card (GL (Fin n) F) : ℂ) * ∑ᶠ δ, shLift s f δ * star (shLift s f' δ) =
      (Nat.card (GL (Fin n) F') : ℂ) * ∑ᶠ γ, f γ * star (f' γ) := by sorry
