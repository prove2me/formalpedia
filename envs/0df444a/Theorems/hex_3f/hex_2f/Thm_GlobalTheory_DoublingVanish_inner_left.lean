-- Prove2me | Theorems.hex_3f.hex_2f.Thm_GlobalTheory_DoublingVanish_inner_left
-- name    : GlobalTheory.DoublingVanish.inner_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:06:31.638739+00:00
-- url     : https://prove2.me/theorems/3f2f5a56-616f-5155-b62d-3a33aa94503e
-- title:
--   Doubling Vanish: inner left
-- statement:
--   The Doubling Vanish construction uses the inner left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoublingCoefficientsVanishOfOneVanishes.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoublingCoefficientsVanishOfOneVanishes.lean#L71-L73

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
open GlobalTheory GlobalTheory.DoublingVanish
variable {p q : ℕ} {T : GrpData p q}

theorem GlobalTheory.DoublingVanish.inner_left (σ : URep T) (k g : T.G) (a b : σ.H) :
    inner ℂ (σ.π k a) (σ.π g b) = inner ℂ a (σ.π (k⁻¹ * g) b) := by sorry
