-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.sum_lies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:15.071965+00:00
-- url     : https://prove2.me/submissions/c4102980-7bf9-4c08-aa8b-e2c651513e56

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_1c.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_natCast_mem_placeOf
import Theorems.hex_09.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_val_algebraMap
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_lies_placeOf
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_ne_zero_of_unif
import Theorems.hex_39.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_Lies_norm_unif_eq
import Theorems.hex_c5.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_exists_sep
import Theorems.hex_82.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_norm_sep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_50.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Fl_sum_log_norm_embeddings_eq_log_norm
import Theorems.hex_02.hex_ab.Thm_PositivityTheory_Xgf_NI_norm_int_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
open Classical
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
theorem _root_.solution (la : HeightOneSpectrum (𝓞 K)) (hp : ((p : ℕ) : 𝓞 K) ∈ la.asIdeal) {π : K}
    (hπ : la.valuation K π = WithZero.exp (-1 : ℤ)) :
    ∑ κ : K →+* ℂ_[p], (if placeOf κ = la then Real.log ‖κ π‖ else 0) =
      -Real.log (Ideal.absNorm la.asIdeal : ℝ) := by
  obtain ⟨y, hy1, hy2⟩ := exists_sep la hp
  have hyv : la.valuation K (algebraMap (𝓞 K) K y) = WithZero.exp (-1 : ℤ) := (val_algebraMap _ _).trans hy1
  have h1 := GlobalTheory.CompanionTheory.Ar.Fl.sum_log_norm_embeddings_eq_log_norm K ℂ_[p] _ (ne_zero_of_unif hyv)
  rw [norm_sep la hp y hy1 hy2, Real.log_inv] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs with h
  · subst h; exact congrArg Real.log ((lies_placeOf κ).norm_unif_eq hπ hyv)
  · have : y ∉ (placeOf κ).asIdeal := hy2 _ (natCast_mem_placeOf κ) h
    rw [le_antisymm (norm_int_le κ y) (not_lt.1 this), Real.log_one]
end GlobalTheory.CompanionTheory.Ar.Br.Dd
