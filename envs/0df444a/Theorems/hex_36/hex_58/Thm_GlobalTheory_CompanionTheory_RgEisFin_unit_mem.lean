-- Prove2me | Theorems.hex_36.hex_58.Thm_GlobalTheory_CompanionTheory_RgEisFin_unit_mem
-- name    : GlobalTheory.CompanionTheory.RgEisFin.unit_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:42:04.987409+00:00
-- url     : https://prove2.me/theorems/36587fe4-d269-52f7-a603-698d7f1f6cb6
-- title:
--   Rg Eis Fin: unit mem
-- statement:
--   The Rg Eis Fin construction uses the unit mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L52-L54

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

theorem GlobalTheory.CompanionTheory.RgEisFin.unit_mem {u : (FiniteAdeleRing (𝓞 k) k)ˣ} (hu : u ∈ finiteIntegralUnits k) :
    (u : FiniteAdeleRing (𝓞 k) k) ∈ OH k := by sorry
