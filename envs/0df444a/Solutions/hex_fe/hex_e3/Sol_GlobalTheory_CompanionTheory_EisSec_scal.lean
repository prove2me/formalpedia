-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisSec.scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:26:22.492203+00:00
-- url     : https://prove2.me/submissions/5fcd60af-a3e2-43ff-b17f-69843b78c3ce

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {K : Type} [CommRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisSec
theorem _root_.solution {σ : K →+* K} (hσ : ∀ x, σ (σ x) = x) {e t b t' q q' d d' : K} (he : e * e = 1) (h1 : t * q = 1)
    (h2 : t' * q' = 1) (h3 : t * σ t' = 1) (h4 : e * t' * σ b + b * σ t' = 0) (h5 : d * d' = 1)
    (h6 : σ d = -(e * d)) :
    σ (t * q') = t * q' ∧ σ (t' * q) = t' * q ∧ σ (b * q' * d') = b * q' * d' := by
  have a1 : q = σ t' := by linear_combination (σ t') * h1 - q * h3
  have a2 : σ t * t' = 1 := by
    have := congrArg σ h3
    rwa [map_mul, hσ, map_one] at this
  have a3 : q' = σ t := by linear_combination (σ t) * h2 - q' * a2
  have a4 : σ q' = t := by rw [a3, hσ]
  have a5 : σ q = t' := by rw [a1, hσ]
  have h7 : -(e * d) * σ d' = 1 := by
    rw [← h6, ← map_mul, h5, map_one]
  have a6 : σ d' = -(e * d') := by
    linear_combination (-(e * d')) * h7 - (σ d') * he - (σ d') * e * e * h5
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul, a4, a3]; ring
  · rw [map_mul, a5, a1]; ring
  · rw [map_mul, map_mul, a4, a6]
    linear_combination (-d') * (q' * t * h4 - e * σ b * t * h2 - b * q' * h3)
end GlobalTheory.CompanionTheory.EisSec
