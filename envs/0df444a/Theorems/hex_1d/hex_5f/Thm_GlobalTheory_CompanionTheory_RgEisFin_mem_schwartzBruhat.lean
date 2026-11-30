-- Prove2me | Theorems.hex_1d.hex_5f.Thm_GlobalTheory_CompanionTheory_RgEisFin_mem_schwartzBruhat
-- name    : GlobalTheory.CompanionTheory.RgEisFin.mem_schwartzBruhat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:34.156148+00:00
-- url     : https://prove2.me/theorems/1d5f2fe7-d860-523d-853c-3564f29f4a0d
-- title:
--   Rg Eis Fin: mem schwartz Bruhat
-- statement:
--   The Rg Eis Fin construction uses the mem schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L171-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L171-L189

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

theorem GlobalTheory.CompanionTheory.RgEisFin.mem_schwartzBruhat {ι : Type} [Fintype ι] {M : ℕ}
    (hO : IsOpen {x : FiniteAdeleRing (𝓞 k) k | InM M x}) {f : (ι → FiniteAdeleRing (𝓞 k) k) → ℂ}
    (hinv : ∀ x h, (∀ j, InM M (h j)) → f (x + h) = f x)
    (hs : ∀ x, f x ≠ 0 → ∀ j, x j ∈ OH k) : f ∈ GJMatrix.finiteSchwartzBruhatPi k := by sorry
