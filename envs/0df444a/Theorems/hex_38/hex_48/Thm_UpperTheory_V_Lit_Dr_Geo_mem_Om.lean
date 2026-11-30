-- Prove2me | Theorems.hex_38.hex_48.Thm_UpperTheory_V_Lit_Dr_Geo_mem_Om
-- name    : UpperTheory.V.Lit.Dr.Geo.mem_Om
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:57.000531+00:00
-- url     : https://prove2.me/theorems/384880c0-79d6-5a11-8bda-0b7ec4de2dfc
-- title:
--   Geo: mem Om
-- statement:
--   The Geo construction uses the mem Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L81-L82

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)

theorem UpperTheory.V.Lit.Dr.Geo.mem_Om {q : ℕ} {w : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)} :
    w ∈ G.Om q ↔ ∀ s, ContDiffOn ℝ ∞ (w s) G.Y ∧ ∀ p ∉ G.Y, w s p = 0 := by sorry
