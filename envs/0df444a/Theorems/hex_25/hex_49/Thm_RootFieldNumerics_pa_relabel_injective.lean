-- Prove2me | Theorems.hex_25.hex_49.Thm_RootFieldNumerics_pa_relabel_injective
-- name    : RootFieldNumerics.pa_relabel_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:25:41.623831+00:00
-- url     : https://prove2.me/theorems/25493d38-cd05-4864-9e72-fb49ab479bad
-- title:
--   Root Field Numerics: pa relabel injective
-- statement:
--   The Root Field Numerics construction uses the pa relabel injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DegFlSymmetryInvariance.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/DegFlSymmetryInvariance.lean#L8-L12

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_85.hex_30.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlSymmetryInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics

theorem RootFieldNumerics.pa_relabel_injective {Ψ : Type} {N : ℕ} (σ : Equiv.Perm Ψ) :
    Function.Injective (fun x : Ψ × Fin N => (σ x.1, x.2)) := by sorry
