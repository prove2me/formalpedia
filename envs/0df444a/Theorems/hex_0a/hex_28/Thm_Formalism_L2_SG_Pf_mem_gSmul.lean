-- Prove2me | Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_mem_gSmul
-- name    : Formalism.L2.SG.Pf.mem_gSmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:00:39.859098+00:00
-- url     : https://prove2.me/theorems/0a286289-013e-411a-a6ab-3ca2d6db9712
-- title:
--   Pf: mem g Smul
-- statement:
--   The Pf construction uses the mem g Smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L514-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L514-L516

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}

theorem Formalism.L2.SG.Pf.mem_gSmul (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (v : S.V) :
    v ∈ Ideal.span {(g : 𝓞 E)} • Λ ↔ ∃ w ∈ Λ, (g : 𝓞 E) • w = v := by sorry
