-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_awayMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:00:34.153818+00:00
-- url     : https://prove2.me/submissions/6ebd5f7e-37f9-43f4-8e43-a0e81da44b0a

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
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
theorem _root_.solution {f g y : rees o x} {d e : ℕ} (hf : f ∈ grading o x d)
    (hg : g ∈ grading o x e) (hy : y = f * g) (hu : IsUnit (ev f)) (hv : IsUnit (ev y))
    (z : Away (grading o x) f) :
    chartVal y hv (awayMap (grading o x) hg hy z) = chartVal f hu z := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (grading o x) hf z
  rw [awayMap_mk]
  have h1 := chartVal_mk hu hf n a ha
  have h2 := chartVal_mk hv (hy ▸ SetLike.mul_mem_graded hf hg) n (a * g ^ n)
    (by rw [smul_add]; exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hg))
  have hgu : IsUnit (ev g) := by
    have : IsUnit (ev f * ev g) := by rw [← map_mul, ← hy]; exact hv
    exact isUnit_of_mul_isUnit_right this
  have hfu := (hu.mul hgu).pow n
  have hy' : ev y = ev f * ev g := by rw [hy, map_mul]
  rw [hy', mul_pow, map_mul, map_pow, ← h1] at h2
  rw [mul_pow] at hfu
  refine hfu.mul_right_cancel ?_
  rw [h2]
  ring
end GlobalTheory.CompanionTheory.Ar.ClSch
