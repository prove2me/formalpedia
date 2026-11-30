-- Prove2me | solution 1 for MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor.sum_gtAxisCompressedSignedProjectorCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:36:44.831113+00:00
-- url     : https://prove2.me/submissions/9afaa338-9b24-43d6-b821-7ade592a4f63

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
import Theorems.hex_b3.hex_fc.Thm_MetricCodes_Spherical_HigherChannel_signedNode_injective
import Theorems.hex_99.hex_70.Thm_MetricCodes_Spherical_HigherHarmonicYoung_AllRankGTCompressedResolvent_sum_signedCharacteristicProjector

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option autoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHarmonicYoung
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 700000
open scoped BigOperators InnerProductSpace TensorProduct
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
open MetricCodes.Spherical.HigherChannel
open MetricCodes.Spherical.HigherHarmonicYoung
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGelfandTsetlinCanonicalFibre
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTCompressedResolvent
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTRelativeCasimirProjector
open MetricCodes.Spherical.HigherHarmonicYoung.AllRankCartanCharacteristicInterpolation
open MetricCodes.Spherical.HigherRepresentationGraph (Interlaces)
open MetricCodes.Spherical.HigherYoungAllRankGTCharacteristicResidue
namespace MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
theorem _root_.solution
    {r n : ℕ} (lam : Fin (r + 2) → ℕ)
    (mu : Fin (r + 1) → ℕ) (h : Interlaces lam mu)
    (hgram : PositiveGelfandTsetlinFischerGram (n := n) lam mu h)
    (hfinite : FiniteInterlacing (n + 1) lam mu)
    (p q : HarmonicYoungSpace (n := n) mu) :
    (∑ channel : Fin (r + 2) × Bool,
      gtAxisCompressedSignedProjectorCoefficient
        lam mu h hgram p q channel) = ⟪p, q⟫_ℝ := by
  classical
  unfold gtAxisCompressedSignedProjectorCoefficient
  calc
    (∑ channel : Fin (r + 2) × Bool,
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        signedCharacteristicProjector
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) channel
            (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ) =
      ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
        (∑ channel : Fin (r + 2) × Bool,
          signedCharacteristicProjector
            (ambientShift (n + 1) lam)
            (gtRelativeCasimir (n := n + 1) lam) channel
              (canonicalGelfandTsetlinAxisTensor lam mu h hgram q))⟫_ℝ := by
        exact (map_sum
          (innerₛₗ ℝ (canonicalGelfandTsetlinAxisTensor lam mu h hgram p))
          (fun channel : Fin (r + 2) × Bool =>
            signedCharacteristicProjector
              (ambientShift (n + 1) lam)
              (gtRelativeCasimir (n := n + 1) lam) channel
                (canonicalGelfandTsetlinAxisTensor lam mu h hgram q))
          Finset.univ).symm
    _ = ⟪canonicalGelfandTsetlinAxisTensor lam mu h hgram p,
      (∑ channel : Fin (r + 2) × Bool,
        signedCharacteristicProjector
          (ambientShift (n + 1) lam)
          (gtRelativeCasimir (n := n + 1) lam) channel)
        (canonicalGelfandTsetlinAxisTensor lam mu h hgram q)⟫_ℝ := by
          rw [LinearMap.sum_apply]
    _ = ⟪p, q⟫_ℝ := by
      rw [sum_signedCharacteristicProjector
        (ambientShift (n + 1) lam)
        (signedNode_injective hfinite.ambientShift_pos
          hfinite.ambientShift_strictAnti.injective), LinearMap.id_apply,
        canonicalGelfandTsetlinAxisTensor_inner]
end MetricCodes.Spherical.HigherHarmonicYoung.AllRankGTAxisCompressedCharacteristicMinor
