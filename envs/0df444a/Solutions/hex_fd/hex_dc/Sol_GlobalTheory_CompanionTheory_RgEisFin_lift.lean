-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:47.992649+00:00
-- url     : https://prove2.me/submissions/0a530b24-f7d0-4687-8048-1cc604340f28

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_CompanionTheory_RgEisFin_val_ne_zero
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_CompanionTheory_RgEisFin_chi_eq
import Theorems.hex_72.hex_d8.Thm_GlobalTheory_CompanionTheory_RgEisFin_exists_of_chi_ne_zero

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
namespace GlobalTheory.CompanionTheory.RgEisFin
theorem _root_.solution {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M) (hM : M ≠ 0) (hU : LiftUnit)
    {a b : FiniteAdeleRing (𝓞 k) k} (ha : a ∈ OH k) (hb : b ∈ OH k) (h : chi ω M (a * b) ≠ 0) :
    chi ω M a ≠ 0 := by
  obtain ⟨u, hu, hu'⟩ := exists_of_chi_ne_zero h
  obtain ⟨u₁, h1, h2⟩ := hU k M hM a ha b hb u hu hu'
  rw [chi_eq hL h1 h2]
  exact val_ne_zero ω u₁
end GlobalTheory.CompanionTheory.RgEisFin
