-- Prove2me | solution 1 for GlobalTheory.Cyc.FirstLevel.coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:09:07.043939+00:00
-- url     : https://prove2.me/submissions/ad2f9e63-69cf-4762-bc14-03a8e1f0b61a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_f0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPow
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_a8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersLevelOneEqSumZetaPow
import Theorems.hex_24.hex_36.Thm_GlobalTheory_Cyc_FirstLevel_norm_term
import Theorems.hex_29.hex_96.Thm_GlobalTheory_Cyc_IntBasis_norm_term
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.ExpImage
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.FirstLevel
open Polynomial GlobalTheory.Cyc.IntBasis
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.FirstLevel
theorem _root_.solution (K : FinExt l) (ζ : Om l) (hζ : IsPrimitiveRoot ζ l)
    (z : Om l) (hz : z ∈ K0 K) (a : ℕ) (ha : a < l - 1) (h : ‖z * (ζ - 1) ^ a‖ ≤ 1) :
    ‖z‖ ≤ 1 := by
  by_cases h0 : z = 0
  · rw [h0, norm_zero]
    exact zero_le_one
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (by omega : 1 < l)
  have hm : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  obtain ⟨n, hn, hna⟩ := GlobalTheory.Cyc.FirstLevel.norm_term K ζ hζ z hz h0
  rw [hna a] at h
  have h' := (Real.rpow_le_rpow_left_iff hl1).1 (h.trans_eq (Real.rpow_zero (l : ℝ)).symm)
  rw [div_le_iff₀ hm, zero_mul] at h'
  have key : n * ((l : ℤ) - 1) - a ≤ 0 := by exact_mod_cast h'
  have ha' : (a : ℤ) < (l : ℤ) - 1 := by omega
  have hn0 : n ≤ 0 := by
    by_contra hc
    have hm' : (0 : ℤ) ≤ (l : ℤ) - 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ n by omega) hm']
  rw [hn]
  exact zpow_le_one_of_nonpos₀ hl1.le hn0
end GlobalTheory.Cyc.FirstLevel
