-- Prove2me | Theorems.hex_24.hex_5a.Thm_UpperTheory_V_Lit_Dr_Geo_dOm_apply
-- name    : UpperTheory.V.Lit.Dr.Geo.dOm_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:31.760321+00:00
-- url     : https://prove2.me/theorems/245ac75b-0a96-4114-a11c-daf2ed014994
-- title:
--   Geo: d Om apply
-- statement:
--   The Geo construction uses the d Om apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/DifferentiableAtOm.lean#L131-L132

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

theorem UpperTheory.V.Lit.Dr.Geo.dOm_apply {q : ℕ} (w : G.Om q) (s : S) {p : V} (hp : p ∈ G.Y) : (G.dOm q w).1 s p = extDeriv (w.1 s) p := by sorry
