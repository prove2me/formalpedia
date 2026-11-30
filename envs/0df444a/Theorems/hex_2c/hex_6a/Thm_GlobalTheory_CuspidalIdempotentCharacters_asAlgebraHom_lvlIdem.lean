-- Prove2me | Theorems.hex_2c.hex_6a.Thm_GlobalTheory_CuspidalIdempotentCharacters_asAlgebraHom_lvlIdem
-- name    : GlobalTheory.CuspidalIdempotentCharacters.asAlgebraHom_lvlIdem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:03.549593+00:00
-- url     : https://prove2.me/theorems/2c6a12ec-d9c7-54ca-a5f4-b5691efc41ae
-- title:
--   Cuspidal Idempotent Characters: as Algebra Hom lvl Idem
-- statement:
--   The Cuspidal Idempotent Characters construction uses the as Algebra Hom lvl Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalIdempotentCharacters.lean#L54-L59

import Mathlib
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspidalIdempotentCharacters
open Formalism.L2.DIV GlobalTheory.FinGL NumberField
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
variable {W : Type} [AddCommGroup W] [Module K W]

theorem GlobalTheory.CuspidalIdempotentCharacters.asAlgebraHom_lvlIdem (τ : Representation K G W) (H : Subgroup G) (ψ : H →* Kˣ) [Fintype H] :
    τ.asAlgebraHom (lvlIdem H ψ) = (Nat.card H : K)⁻¹ • ∑ h : H, (((ψ h)⁻¹ : Kˣ) : K) • τ (h : G) := by sorry
