-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.ValRing.unitBall_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:04.75234+00:00
-- url     : https://prove2.me/submissions/e9391369-ec1f-44cc-bc62-56246dee4585

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
import Theorems.hex_47.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ValRing_mem_unitBall
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ValRing_norm_le_one_of_valuation_le_one
import Theorems.hex_a1.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ValRing_norm_lt_one_of_valuation_lt_one
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])
namespace GlobalTheory.CompanionTheory.Ar.Fl.ValRing
theorem _root_.solution : unitBall j = ((place j).valuation K).valuationSubring := by
  ext y
  rw [Valuation.mem_valuationSubring_iff, mem_unitBall]
  refine ⟨fun h => ?_, norm_le_one_of_valuation_le_one j⟩
  by_contra hc
  have hc' := not_le.1 hc
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hc'
  have h1 : (place j).valuation K y⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hc'
  have h2 := norm_lt_one_of_valuation_lt_one j h1
  rw [map_inv₀, norm_inv] at h2
  have h3 : 0 < ‖j y‖ := norm_pos_iff.2 ((map_ne_zero j).2 hy)
  exact absurd ((one_le_inv₀ h3).2 h) (not_le.2 h2)
end GlobalTheory.CompanionTheory.Ar.Fl.ValRing
