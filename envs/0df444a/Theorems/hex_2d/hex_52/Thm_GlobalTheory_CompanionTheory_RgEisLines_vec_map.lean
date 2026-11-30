-- Prove2me | Theorems.hex_2d.hex_52.Thm_GlobalTheory_CompanionTheory_RgEisLines_vec_map
-- name    : GlobalTheory.CompanionTheory.RgEisLines.vec_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:02:00.302849+00:00
-- url     : https://prove2.me/theorems/2d52ed93-14bc-5658-afd4-727cb3f90c1b
-- title:
--   Rg Eis Lines: vec map
-- statement:
--   The Rg Eis Lines construction uses the vec map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L183-L189

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLines
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisLines.vec_map (B : GL ι k) (i : ι) :
    MG.vec (Matrix.GeneralLinearGroup.map (n := ι) (algebraMap k 𝔸[k]) B) i =
      ratV (((B⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1) := by sorry
