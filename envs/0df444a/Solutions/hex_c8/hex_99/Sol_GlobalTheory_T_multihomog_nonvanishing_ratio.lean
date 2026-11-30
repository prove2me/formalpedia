-- Prove2me | solution 1 for GlobalTheory.T.multihomog_nonvanishing_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:04:22.041651+00:00
-- url     : https://prove2.me/submissions/1a8253ff-8ea4-4411-8c4a-d99adb58e21d

import Mathlib
import Definitions.hex_cd.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogNonvanishingRatio
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_1d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogNonvanishingRatioStatement
import Theorems.hex_f7.hex_7b.Thm_GlobalTheory_CompanionTheory_Ggeo_TwistLine_forms_off_vanishing_locus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MvPolynomial (Σ k, ι k) ℤ)) (bf bg : K → ℕ) (z : ((Σ k, ι k) → ℂ)) (q : MvPolynomial (Σ k, ι k) ℤ), GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomogIdeal P → (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → q ∈ P → eval z (MvPolynomial.map (Int.castRingHom ℂ) q) ≠ 0 → ∃ (a b : K → ℕ) (u v : MvPolynomial (Σ k, ι k) ℤ), GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog u a ∧ GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog v b ∧ a + bf = b + bg ∧ u ∈ P ∧ v ∈ P ∧ eval z (MvPolynomial.map (Int.castRingHom ℂ) u) ≠ 0 ∧ eval z (MvPolynomial.map (Int.castRingHom ℂ) v) ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.TwistLine.forms_off_vanishing_locus | exact GlobalTheory.CompanionTheory.Ggeo.TwistLine.forms_off_vanishing_locus | (intros; apply GlobalTheory.CompanionTheory.Ggeo.TwistLine.forms_off_vanishing_locus <;> assumption)
end _root_.GlobalTheory.T
