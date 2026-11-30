-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:56.578082+00:00
-- url     : https://prove2.me/submissions/7ca978eb-20bd-4497-8f61-ba7eb06e7763

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
import Theorems.hex_5e.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_eq_zero_of_ev
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chartVal_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {g : rees o x} (hu : IsUnit (ev g)) {d : ℕ} (hg : g ∈ grading o x d) :
    Function.Injective (chartVal g hu) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading o x) hg z
  have h1 := chartVal_mk hu hg n a ha
  rw [hz, zero_mul] at h1
  have h2 : a = 0 := eq_zero_of_ev ha h1.symm
  subst h2
  ext
  simp [Away.val_mk, Localization.mk_zero]
end GlobalTheory.CompanionTheory.Ar.ClSch
