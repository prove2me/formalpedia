-- Prove2me | Theorems.hex_36.hex_c2.Thm_UpperTheory_V_AlgebraTools_IrrOn_mono
-- name    : UpperTheory.V.AlgebraTools.IrrOn.mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:16.98749+00:00
-- url     : https://prove2.me/theorems/36c207e4-35fd-42a0-a2b3-8ec975139d99
-- title:
--   Irr On: mono
-- statement:
--   The Irr On construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean#L17-L18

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

theorem UpperTheory.V.AlgebraTools.IrrOn.mono {ρ : Representation k G V} {H H' : Subgroup G} (h : IrrOn ρ H) (hle : H ≤ H') : IrrOn ρ H' := by sorry
