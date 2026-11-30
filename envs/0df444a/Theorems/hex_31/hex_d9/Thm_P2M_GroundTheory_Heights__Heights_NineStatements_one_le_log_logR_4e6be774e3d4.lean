-- Prove2me | Theorems.hex_31.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_one_le_log_logR_4e6be774e3d4
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_one_le_log_logR_4e6be774e3d4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:43:06.720543+00:00
-- url     : https://prove2.me/theorems/31d9030f-eda1-4786-804a-bc12966db092
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements one le log log R 4e6be774e3d4: P2 M Ground Theory Heights  Heights Nine Statements one le log log R 4e6be774e3d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements one le log log R 4e6be774e3d4 construction uses the P2 M Ground Theory Heights  Heights Nine Statements one le log log R 4e6be774e3d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ULogBound.lean#L69-L73

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_one_le_log_logR_4e6be774e3d4 {P : Ideal (MRing ι)} {n : ℕ} {Bd : Set ((Σ k, ι k) → ℂ)}
    (χ : SncChart P n Bd) {t : Fin n → ℂ} (ht : ‖t‖ ≤ 1 / 2) : 1 ≤ Real.log (χ.logR t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«one_le_log_logR» := P2M_GroundTheory_Heights__Heights_NineStatements_one_le_log_logR_4e6be774e3d4
