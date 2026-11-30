-- Prove2me | Theorems.hex_0f.hex_55.Thm_GlobalTheory_CompanionTheory_RgEisLines_inv_mulVec_of_mulVec
-- name    : GlobalTheory.CompanionTheory.RgEisLines.inv_mulVec_of_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:27.378674+00:00
-- url     : https://prove2.me/theorems/0f55df6f-95f4-5f60-bc1c-ad07874a4cee
-- title:
--   Rg Eis Lines: inv mul Vec of mul Vec
-- statement:
--   The Rg Eis Lines construction uses the inv mul Vec of mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L16-L22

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
variable {k R : Type} [Field k] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisLines.inv_mulVec_of_mulVec (A : GL ι k) (b : kˣ) (u w : ι → k)
    (h : (A : Matrix ι ι k) *ᵥ u = (b : k) • w) :
    ((A⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ w = ((b⁻¹ : kˣ) : k) • u := by sorry
