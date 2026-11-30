-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.inM_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:50:57.775219+00:00
-- url     : https://prove2.me/submissions/71865576-b182-4abf-8591-9b990aa41743

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_54.hex_ce.Thm_GlobalTheory_CompanionTheory_RgEisFin_natC_mem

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
theorem _root_.solution {M₀ M : ℕ} (h : M₀ ∣ M) {x : FiniteAdeleRing (𝓞 k) k} (hx : InM M x) :
    InM M₀ x := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨(c : FiniteAdeleRing (𝓞 k) k) * b, mul_mem (natC_mem c) hb, by push_cast; ring⟩
end GlobalTheory.CompanionTheory.RgEisFin
