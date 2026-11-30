-- Prove2me | solution 1 for BookProof.ChapterNote68AllModes.helmholtz_sbessel_solidHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T15:01:37.378432+00:00
-- url     : https://prove2.me/submissions/68bc7805-a192-49de-9513-26c7aaa41e85

-- Generated from ChapterNote68AllModes.lean — solution of BookProof.ChapterNote68AllModes.helmholtz_sbessel_solidHarmonic
import Mathlib
import Definitions.hex_e5.hex_d6.Def_ChapterNote68AllModes
import Theorems.hex_c5.hex_22.Thm_BookProof_ChapterBesselHarmonic_helmholtz_sbessel_harmonic
import Theorems.hex_8c.hex_42.Thm_BookProof_ChapterSolidHarmonic_contDiff_solidHarmonic
import Theorems.hex_d3.hex_c7.Thm_BookProof_ChapterSolidHarmonic_solidHarmonic_euler
import Theorems.hex_4a.hex_43.Thm_BookProof_ChapterSolidHarmonic_solidHarmonic_harmonic
import Definitions.hex_e6.hex_0d.Def_ChapterBesselHarmonic
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
open BookProof.ChapterNote68AllModes




open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterSphericalBessel BookProof.ChapterBesselHarmonic
open BookProof.ChapterSolidHarmonic
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 1000000 in
theorem solution {u v e : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hue : ⟪u, e⟫_ℝ = 0) (hve : ⟪v, e⟫_ℝ = 0)
    (h3 : Module.finrank ℝ E = 3) {l μ : ℕ} (hμ : μ ≤ l) {x : E} {p : ℝ}
    (hp : p ≠ 0) (hx : x ≠ 0) :
    -(Δ fun y : E => (sbessel l (p * ‖y‖) / ‖y‖ ^ l) * solidHarmonic u v e l μ y) x
      = p ^ 2 * ((sbessel l (p * ‖x‖) / ‖x‖ ^ l) * solidHarmonic u v e l μ x) :=
  helmholtz_sbessel_harmonic h3 hp hx (contDiff_solidHarmonic u v e l μ).contDiffAt
      (solidHarmonic_harmonic hu hv he huv hue hve h3 hμ x) (solidHarmonic_euler u v e hμ x)
