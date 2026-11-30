-- Prove2me | Theorems.hex_09.hex_e9.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_cond_conj
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.cond_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:52:20.887951+00:00
-- url     : https://prove2.me/theorems/09e9b737-df8e-5623-a383-a7109ef03541
-- title:
--   Relative Index Flags: cond conj
-- statement:
--   The Relative Index Flags construction uses the cond conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/XflagEqMap.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/XflagEqMap.lean#L17-L28

import Mathlib
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ}

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.cond_conj (g s : S.V ≃ₗ[E] S.V) {A₁ B₁ A₂ B₂ : Submodule E S.V}
    (hA : ∀ x, x ∈ A₂ ↔ g.symm x ∈ A₁) (hB : ∀ x, x ∈ B₂ ↔ g.symm x ∈ B₁) :
    (∀ y ∈ B₂, s y - y ∈ A₂) ↔ (∀ x ∈ B₁, g.symm (s (g x)) - x ∈ A₁) := by sorry
