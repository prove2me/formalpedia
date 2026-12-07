-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealWeil.Pw0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:23.205592+00:00
-- url     : https://prove2.me/submissions/b8dd4d2d-afd0-4b8e-a44b-92497c0f323b

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f2.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierTransformMatrixSpaceInvolution
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Theorems.hex_50.hex_5c.Thm_GlobalTheory_CompanionTheory_RealWeil_ee_add
import Theorems.hex_3c.hex_e0.Thm_GlobalTheory_CompanionTheory_RealWeil_integral_volC_smul
import Theorems.hex_ee.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_zero__c5de27c58a08
import Theorems.hex_36.hex_78.Thm_P2M_GlobalTheory_CompanionTheory_RealWeil_rWR_ne__d7951193786d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Ad3.K Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealWeil
open Filter Topology
open scoped FourierTransform
namespace GlobalTheory.CompanionTheory.RealWeil
theorem _root_.solution {a b d : ℝ} (had : a * d = 1) (Φ : ℂ → ℂ) (z : ℂ) :
    rWR 0 d (-a) (-b) Φ z = rWR 0 1 (-1) 0 (rWR a b 0 d Φ) z := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had
  have ha' : -a ≠ 0 := neg_ne_zero.2 ha
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [rWR_ne' _ _ _ ha', rWR_ne' 0 1 0 (by norm_num : (-1 : ℝ) ≠ 0)]
  set f : ℂ → ℂ := fun u => ee ((0 * Complex.normSq z + -b * Complex.normSq u - 2 * (conj z * u).re) / (-a)) * Φ u with hf
  have h := integral_volC_smul f ha
  have h1 : ∫ u, ee ((0 * Complex.normSq z + 0 * Complex.normSq u - 2 * (conj z * u).re) / (-1)) * rWR a b 0 d Φ u ∂volC =
      (a : ℂ) * ∫ u, f ((a : ℂ) * u) ∂volC := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show _ * _ = (a : ℂ) * (ee _ * Φ _)
    rw [rWR_zero' ha]
    have e2 : (conj z * ((a : ℂ) * u)).re = a * (conj z * u).re := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    have e : (0 * Complex.normSq z + -b * Complex.normSq ((a : ℂ) * u) - 2 * (conj z * ((a : ℂ) * u)).re) / (-a) =
        (0 * Complex.normSq z + 0 * Complex.normSq u - 2 * (conj z * u).re) / (-1) + a * b * Complex.normSq u := by
      rw [e2, Complex.normSq_mul, Complex.normSq_ofReal]
      field_simp
      ring
    rw [e, ee_add]
    ring
  show Complex.I * _ * ∫ u, f u ∂volC = _
  rw [h1, h]
  push_cast
  field_simp
end GlobalTheory.CompanionTheory.RealWeil
