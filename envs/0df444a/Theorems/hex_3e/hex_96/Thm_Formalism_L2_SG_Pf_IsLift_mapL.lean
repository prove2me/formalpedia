-- Prove2me | Theorems.hex_3e.hex_96.Thm_Formalism_L2_SG_Pf_IsLift_mapL
-- name    : Formalism.L2.SG.Pf.IsLift_mapL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:56:34.146506+00:00
-- url     : https://prove2.me/theorems/3e968fc2-a486-483e-a4e4-a7864cc6d270
-- title:
--   Pf: Is Lift map L
-- statement:
--   The Pf construction uses the Is Lift map L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L405-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L405-L407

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

theorem Formalism.L2.SG.Pf.IsLift_mapL (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) :
    IsLift (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) ↔ IsLift Λ F := by sorry
