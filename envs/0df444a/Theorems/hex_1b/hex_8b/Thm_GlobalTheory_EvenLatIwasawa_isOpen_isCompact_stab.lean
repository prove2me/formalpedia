-- Prove2me | Theorems.hex_1b.hex_8b.Thm_GlobalTheory_EvenLatIwasawa_isOpen_isCompact_stab
-- name    : GlobalTheory.EvenLatIwasawa.isOpen_isCompact_stab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:57:49.555602+00:00
-- url     : https://prove2.me/theorems/1b8b77fa-801a-48aa-9b8f-46e92b9eb507
-- title:
--   Even Lat Iwasawa: is Open is Compact stab
-- statement:
--   The Even Lat Iwasawa construction uses the is Open is Compact stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L230-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L230-L270

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}

theorem GlobalTheory.EvenLatIwasawa.isOpen_isCompact_stab [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (hσ : Continuous σ)
    (hfg : L.FG) (hfull : ∀ v, ∃ c : Aˣ, c.1 • v ∈ L) (ho : IsOpen (L : Set (Fin n → A)))
    (hc : IsCompact (L : Set (Fin n → A))) :
    IsOpen ((stabGL L).subgroupOf (UJ σ J) : Set (UJ σ J)) ∧ IsCompact ((stabGL L).subgroupOf (UJ σ J) : Set (UJ σ J)) := by sorry
