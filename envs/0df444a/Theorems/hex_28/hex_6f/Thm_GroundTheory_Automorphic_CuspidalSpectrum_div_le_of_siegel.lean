-- Prove2me | Theorems.hex_28.hex_6f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_div_le_of_siegel
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.div_le_of_siegel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:00:56.871395+00:00
-- url     : https://prove2.me/theorems/286f2196-88c7-577d-aac9-eeaf68f29207
-- title:
--   Cuspidal Spectrum: div le of siegel
-- statement:
--   The Cuspidal Spectrum construction uses the div le of siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L140-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L140-L167

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.div_le_of_siegel {ρ : Fin n → ℝ} {t : ℝ} (ht : 0 < t) (hρ : ∀ i, 0 < ρ i)
    (hsieg : ∀ i j : Fin n, (j : ℕ) = i + 1 → t * ρ j ≤ ρ i) {r : ℕ} (hr : 0 < r) (hrn : r < n)
    {i j : Fin n} (hij : (i : ℕ) < r ∧ r ≤ (j : ℕ)) :
    ρ j / ρ i ≤ (max 1 t⁻¹) ^ (2 * n) * (ρ ⟨r, hrn⟩ / ρ ⟨r - 1, by omega⟩) := by sorry
