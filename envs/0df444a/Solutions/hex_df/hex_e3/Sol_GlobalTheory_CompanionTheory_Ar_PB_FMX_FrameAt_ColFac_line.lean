-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.ColFac.line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:45:21.887878+00:00
-- url     : https://prove2.me/submissions/076872ad-6837-4a5f-99ff-598b99c4b10e

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace ColFac
theorem _root_.solution {Ω : Type} [Field Ω] {R : Subring Ω} {a r : ℕ} (hr : r = 1) (M : Matrix (Fin a) (Fin r) Ω)
    (T : Matrix (Fin r) (Fin r) Ω) (i₀ : Fin r) (j₀ : Fin a) (hz : M j₀ i₀ ≠ 0) (hrat : ∀ j, M j i₀ / M j₀ i₀ ∈ R)
    {X v : Ω} (hv : v ≠ 0) (hvR : v ∈ R) (hvi : v⁻¹ ∈ R) (h : T i₀ i₀ * M j₀ i₀ = X * v) :
    ColFac R (M * T) X := by
  subst hr
  have hi : ∀ i : Fin 1, i = i₀ := fun i => Subsingleton.elim _ _
  refine ⟨Matrix.of fun j _ => M j i₀ / M j₀ i₀ * v, Matrix.of fun _ j => if j = j₀ then v⁻¹ else 0,
    fun j _ => R.mul_mem (hrat j) hvR, fun _ j => ?_, ?_, ?_⟩
  · show (if j = j₀ then v⁻¹ else 0) ∈ R
    split_ifs
    · exact hvi
    · exact R.zero_mem
  · ext b b'
    rw [Matrix.mul_apply, Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
    rw [hi b, hi b']
    simp [hz, hv]
  · ext j b
    have hT : T i₀ i₀ = X * v / M j₀ i₀ := eq_div_of_mul_eq hz h
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, hi default, hi b, smul_eq_mul, hT]
    show _ = X * (M j i₀ / M j₀ i₀ * v)
    field_simp
end ColFac
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
