-- Prove2me | Theorems.hex_2d.hex_b7.Thm_UpperTheory_V_AlgebraTools_Det_gramIff
-- name    : UpperTheory.V.AlgebraTools.Det.gramIff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:13:37.300056+00:00
-- url     : https://prove2.me/theorems/2db7eb6a-3761-44c2-856f-365cc7a2e65f
-- title:
--   Det: gram Iff
-- statement:
--   The Det construction uses the gram Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/GramIff.lean#L47-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/DeterminantRepresentations/GramIff.lean#L47-L74

import Mathlib
import Definitions.hex_96.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_GramIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.Det.gramIff :
    ∀ {K G ι : Type} [Field K] [Monoid G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι K),
    Submodule.span K (Set.range ρ) = ⊤ ↔ ∃ g : ι × ι → G, (Matrix.of fun a b => (ρ (g a * g b)).trace).det ≠ 0 := by sorry
