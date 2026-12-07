-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.lt_pow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:01.207746+00:00
-- url     : https://prove2.me/submissions/ecb9a443-9fb0-4cfe-b595-7ceb7b2feb78

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {R A : Type} [CommRing R] [CommRing A]
namespace GlobalTheory.CompanionTheory.LTPer.LogGal
theorem _root_.solution {y c : A} {q D : ℕ} (hq : 2 ≤ q) (hy : y ^ D = 0) : (c * y + y ^ q) ^ D = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, q = e + 1 := ⟨q - 1, by omega⟩
  have : c * y + y ^ (e + 1) = y * (c + y ^ e) := by ring
  rw [this, mul_pow, hy, zero_mul]
end GlobalTheory.CompanionTheory.LTPer.LogGal
