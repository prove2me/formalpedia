-- Prove2me | Theorems.hex_0b.hex_60.Thm_Formalism_L2_SG_Pf_conj_mem_NLam
-- name    : Formalism.L2.SG.Pf.conj_mem_NLam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:59:43.953961+00:00
-- url     : https://prove2.me/theorems/0b6019b4-ec8c-48af-b820-0afccec47776
-- title:
--   Pf: conj mem NLam
-- statement:
--   The Pf construction uses the conj mem NLam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L232-L235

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

theorem Formalism.L2.SG.Pf.conj_mem_NLam (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (n : S.V ≃ₗ[E] S.V) :
    β * n * β⁻¹ ∈ NLam (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) ↔ n ∈ NLam Λ F := by sorry
