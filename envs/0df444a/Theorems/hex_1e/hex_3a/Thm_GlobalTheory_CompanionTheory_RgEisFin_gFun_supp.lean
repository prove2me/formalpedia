-- Prove2me | Theorems.hex_1e.hex_3a.Thm_GlobalTheory_CompanionTheory_RgEisFin_gFun_supp
-- name    : GlobalTheory.CompanionTheory.RgEisFin.gFun_supp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:45:39.719483+00:00
-- url     : https://prove2.me/theorems/1e3aa290-13a4-4151-ab1d-43035e2db0dd
-- title:
--   Rg Eis Fin: g Fun supp
-- statement:
--   The Rg Eis Fin construction uses the g Fun supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L212-L218

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEisFin.gFun_supp {ι : Type} {ω : HeckeCharacter k} {M : ℕ} {i₀ : ι}
    {x : ι → FiniteAdeleRing (𝓞 k) k} (h : gFun ω M i₀ x ≠ 0) :
    (∀ j, x j ∈ OH k) ∧ (∀ j, j ≠ i₀ → InM M (x j)) ∧ chi ω M (x i₀) ≠ 0 := by sorry
