-- Prove2me | Theorems.hex_26.hex_3d.Thm_GlobalTheory_CompanionTheory_RgEisLines_map_mul_inv_mem_stab_iff
-- name    : GlobalTheory.CompanionTheory.RgEisLines.map_mul_inv_mem_stab_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:09:25.688456+00:00
-- url     : https://prove2.me/theorems/263dea03-c7ec-5992-b69e-e8627ced7ca8
-- title:
--   Rg Eis Lines: map mul inv mem stab iff
-- statement:
--   The Rg Eis Lines construction uses the map mul inv mem stab iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L89-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L89-L110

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

theorem GlobalTheory.CompanionTheory.RgEisLines.map_mul_inv_mem_stab_iff (φ : k →+* R) (hφ : Function.Injective φ) (B C : GL ι k) (i : ι) :
    Matrix.GeneralLinearGroup.map (n := ι) φ (C * B⁻¹) ∈ stab R ({i} : Set ι) ↔
      ∃ b : kˣ, (b : k) • (((C⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1) =
        ((B⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ Pi.single i 1 := by sorry
