-- Prove2me | Theorems.hex_28.hex_b0.Thm_GlobalTheory_CompanionTheory_RgEisFin_chi_add
-- name    : GlobalTheory.CompanionTheory.RgEisFin.chi_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:47.563142+00:00
-- url     : https://prove2.me/theorems/28b09ea1-8f2a-5b4d-9795-272f5e521bbb
-- title:
--   Rg Eis Fin: chi add
-- statement:
--   The Rg Eis Fin construction uses the chi add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L125-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L125-L138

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

theorem GlobalTheory.CompanionTheory.RgEisFin.chi_add {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M)
    (a : FiniteAdeleRing (𝓞 k) k) {h : FiniteAdeleRing (𝓞 k) k} (hh : InM M h) :
    chi ω M (a + h) = chi ω M a := by sorry
