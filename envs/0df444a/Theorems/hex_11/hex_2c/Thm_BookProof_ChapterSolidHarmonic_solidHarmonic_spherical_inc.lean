-- Prove2me | Theorems.hex_11.hex_2c.Thm_BookProof_ChapterSolidHarmonic_solidHarmonic_spherical_inc
-- name    : BookProof.ChapterSolidHarmonic.solidHarmonic_spherical_inc
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T14:26:28.246947+00:00
-- url     : https://prove2.me/theorems/112c3db1-8625-453c-ab66-6944b93517bb
-- title:
--   `BookProof.ChapterSolidHarmonic.solidHarmonic_spherical_inc` {l μ : ℕ} (hμ : μ ≤ l) {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) (φ : ℝ) : solidHarmonic u v e l μ...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSolidHarmonic`.
--
--   `BookProof.ChapterSolidHarmonic.solidHarmonic_spherical_inc` {l μ : ℕ} (hμ : μ ≤ l) {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) (φ : ℝ) : solidHarmonic u v e l μ (spherePt u v e r θ φ) = r ^ l * assocLegendre l μ (Real.cos θ) * Real.cos (μ * φ)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSolidHarmonic.solidHarmonic_spherical_inc`.
--
--   Replaces the retired node `BookProof.ChapterSolidHarmonic.solidHarmonic_spherical`, whose stored statement omitted the `he`, `hu`, `hue`, `huv`, `hv`, `hve` hypothesis binder (dropped `include`).

-- Generated from ChapterSolidHarmonic.lean — theorem BookProof.ChapterSolidHarmonic.solidHarmonic_spherical_inc
import Definitions.hex_ac.hex_20.Def_ChapterRadialLaplacian
import Definitions.hex_25.hex_b8.Def_ChapterLaplacianProduct
import Definitions.hex_99.hex_1d.Def_ChapterSolidHarmonicTools
import Mathlib
import Definitions.hex_71.hex_b7.Def_ChapterSolidHarmonic
import Definitions.hex_43.hex_db.Def_ChapterLegendrePolynomial
open BookProof.ChapterLegendrePolynomial
open BookProof.ChapterSolidHarmonic



open Laplacian InnerProductSpace Polynomial
open BookProof.ChapterRadialLaplacian BookProof.ChapterLaplacianProduct
open BookProof.ChapterSolidHarmonicTools BookProof.ChapterLegendrePolynomial
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {u v e : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
  (huv : ⟪u, v⟫_ℝ = 0) (hue : ⟪u, e⟫_ℝ = 0) (hve : ⟪v, e⟫_ℝ = 0)

include he hu hue huv hv hve in

theorem BookProof.ChapterSolidHarmonic.solidHarmonic_spherical_inc {l μ : ℕ} (hμ : μ ≤ l) {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : 0 ≤ Real.sin θ) (φ : ℝ) :
    solidHarmonic u v e l μ (spherePt u v e r θ φ)
      = r ^ l * assocLegendre l μ (Real.cos θ) * Real.cos (μ * φ) := by sorry
