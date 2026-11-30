-- Prove2me | Theorems.hex_07.hex_e5.Thm_UpperTheory_V_AlgebraTools_irrOn_iff_comp
-- name    : UpperTheory.V.AlgebraTools.irrOn_iff_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:28.04005+00:00
-- url     : https://prove2.me/theorems/07e5b07d-cba6-5d31-844b-af03627eb663
-- title:
--   Algebra Tools: irr On iff comp
-- statement:
--   The Algebra Tools construction uses the irr On iff comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L20-L22

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem UpperTheory.V.AlgebraTools.irrOn_iff_comp (ρ : Representation k G V) (H : Subgroup G) :
    IrrOn ρ H ↔ IrrOn (ρ.comp H.subtype : Representation k H V) ⊤ := by sorry
