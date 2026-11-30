-- Prove2me | Theorems.hex_3c.hex_0d.Thm_Formalism_L2_SG_Pf_IsFixedConv_mapL
-- name    : Formalism.L2.SG.Pf.IsFixedConv_mapL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:12:24.224674+00:00
-- url     : https://prove2.me/theorems/3c0ddbb9-4bd5-5c1b-bc9d-96e4cf47ed59
-- title:
--   Pf: Is Fixed Conv map L
-- statement:
--   The Pf construction uses the Is Fixed Conv map L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L416-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L416-L419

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
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T : E}

theorem Formalism.L2.SG.Pf.IsFixedConv_mapL (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) :
    IsFixedConv (Formalism.HermitianLatticesTheory.gmap β Λ) g (mapL β hβ F) ↔ IsFixedConv Λ g F := by sorry
