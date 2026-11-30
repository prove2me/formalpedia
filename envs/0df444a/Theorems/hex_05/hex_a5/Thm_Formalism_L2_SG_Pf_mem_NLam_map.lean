-- Prove2me | Theorems.hex_05.hex_a5.Thm_Formalism_L2_SG_Pf_mem_NLam_map
-- name    : Formalism.L2.SG.Pf.mem_NLam_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:58:57.992945+00:00
-- url     : https://prove2.me/theorems/05a5fcd3-4e5a-4c42-abaa-eb85876dd7cf
-- title:
--   Pf: mem NLam map
-- statement:
--   The Pf construction uses the mem NLam map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L238-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L238-L241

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
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
variable {T : E}
include hβ

theorem Formalism.L2.SG.Pf.mem_NLam_map (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (n : S.V ≃ₗ[E] S.V) :
    n ∈ NLam (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) ↔ β⁻¹ * n * β ∈ NLam Λ F := by sorry
