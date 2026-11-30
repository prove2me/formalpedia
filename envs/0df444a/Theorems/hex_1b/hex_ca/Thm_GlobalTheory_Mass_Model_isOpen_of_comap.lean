-- Prove2me | Theorems.hex_1b.hex_ca.Thm_GlobalTheory_Mass_Model_isOpen_of_comap
-- name    : GlobalTheory.Mass.Model.isOpen_of_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:42:28.569675+00:00
-- url     : https://prove2.me/theorems/1bcaa9c4-fdde-5d69-8ec0-12554bf8577e
-- title:
--   Model: is Open of comap
-- statement:
--   The Model construction uses the is Open of comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L203-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L203-L209

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}

theorem GlobalTheory.Mass.Model.isOpen_of_comap {π : HA (AF F) σ J →* HA (Af F) σ J} (h : IsFinProj σ J π)
    {L : Subgroup (HA (Af F) σ J)} (ho : IsOpen (L.comap π : Set (HA (AF F) σ J))) :
    IsOpen (L : Set (HA (Af F) σ J)) := by sorry
