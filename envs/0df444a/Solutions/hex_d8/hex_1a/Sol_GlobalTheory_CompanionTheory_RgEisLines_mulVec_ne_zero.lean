-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisLines.mulVec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:49:02.827145+00:00
-- url     : https://prove2.me/submissions/a660e050-2a3d-45f8-a637-c1408c43c617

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
namespace GlobalTheory.CompanionTheory.RgEisLines
theorem _root_.solution (A : GL ι k) {u : ι → k} (hu : u ≠ 0) : (A : Matrix ι ι k) *ᵥ u ≠ 0 := by
  intro h0
  apply hu
  have h1 : ((A⁻¹ : GL ι k) : Matrix ι ι k) *ᵥ ((A : Matrix ι ι k) *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [← h1, h0, Matrix.mulVec_zero]
end GlobalTheory.CompanionTheory.RgEisLines
