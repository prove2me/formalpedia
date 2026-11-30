-- Prove2me | Theorems.hex_31.hex_84.Thm_UpperTheory_V_Hi_uOpLevel
-- name    : UpperTheory.V.Hi.uOpLevel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:29.736587+00:00
-- url     : https://prove2.me/theorems/318448b4-6166-4d7d-8286-9e026e52e911
-- title:
--   Hi: u Op Level
-- statement:
--   The Hi construction uses the u Op Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/UOpLevel.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/UOpLevel.lean#L70-L93

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_62.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpSum
import Definitions.hex_f8.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpMul
import Definitions.hex_d7.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IwMemMul
import Definitions.hex_aa.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.uOpLevel :
    ∀ (G : Type) [Group G] (I : Iwa G) (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (π : Representation A G M) (c : ℕ), (∀ a ∈ I.P, ∀ v ∈ fixd π (I.I1 c), I.uOp π a v ∈ fixd π (I.I1 c)) ∧ (∀ v, v ∈ fixd π I.N → v ∈ fixd π (I.Tc c) → v ∈ fixd π (I.Nm (c + 1)) → I.uOp π I.z v ∈ fixd π (I.I1 c)) ∧ ∀ φ : I.T →* Aˣ, (∀ t : I.T, (t : G) ∈ I.Tc c → φ t = 1) → (∀ a ∈ I.P, ∀ v ∈ I.eig π c φ, I.uOp π a v ∈ I.eig π c φ) ∧ ∀ v ∈ I.eig π (c + 1) φ, I.uOp π I.z v ∈ I.eig π c φ := by sorry
