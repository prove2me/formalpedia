-- Prove2me | solution 1 for GlobalTheory.GLq.LabelUniqueAll.esymm_eq_of_psum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:28.642364+00:00
-- url     : https://prove2.me/submissions/c9d44c6b-d3b0-43b6-9d91-0966b500ab95

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_c0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharacterLabelUniqueGLn
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EsymmEqOfPsumEq
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspidalLabelPolynomialUniqueAllPrimes
import Theorems.hex_86.hex_c9.Thm_GlobalTheory_EsymmOfPowerSums_esymm_eq_of_psum_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelUniqueAll
open Finset
namespace GlobalTheory.GLq.LabelUniqueAll
theorem _root_.solution {d : ℕ} (a b : Fin d → ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ d → ∑ i, a i ^ k = ∑ i, b i ^ k) :
    ∀ k, k ≤ d → MvPolynomial.aeval a (MvPolynomial.esymm (Fin d) ℂ k) =
      MvPolynomial.aeval b (MvPolynomial.esymm (Fin d) ℂ k) := by
  first
  | exact @_root_.GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq
  | exact _root_.GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq
  | (apply _root_.GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq <;> assumption)
  | (intros; apply _root_.GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq <;> assumption)
  | (intros; apply @_root_.GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.EsymmOfPowerSums.esymm_eq_of_psum_eq ..)
end GlobalTheory.GLq.LabelUniqueAll
