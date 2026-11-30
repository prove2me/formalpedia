-- Prove2me | solution 1 for PositivityTheory.Xgf.logIdeal_support_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:57:07.463909+00:00
-- url     : https://prove2.me/submissions/0e68a7a0-dc48-46f3-afdc-91912793308b

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_0e.hex_a6.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdeal
import Theorems.hex_02.hex_ab.Thm_PositivityTheory_Xgf_NI_norm_int_le
import Theorems.hex_37.hex_bd.Thm_PositivityTheory_Xgf_NI_logIdeal_eq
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
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (I : Ideal (𝓞 E)), I ≠ ⊥ → {p : Nat.Primes | ∃ j : 𝓞 E →+* ℂ_[p], logIdeal j I ≠ 0}.Finite := by
  intro E _ _ I hI
  set n := Ideal.absNorm I with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  have hnI : (n : 𝓞 E) ∈ I := Ideal.absNorm_mem I
  refine ((Nat.primeFactors n).finite_toSet.preimage (Set.injOn_of_injective Subtype.val_injective)).subset ?_
  intro p hp
  obtain ⟨j, hj⟩ := hp
  simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_primeFactors]
  refine ⟨p.2, ?_, hn0⟩
  by_contra hdvd
  apply hj
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have h1 : ‖j (n : 𝓞 E)‖ = 1 := by
    rw [map_natCast]
    have : ((n : ℚ_[p]) : ℂ_[p]) = (n : ℂ_[p]) := by simp
    rw [← this, PadicComplex.norm_extends', Padic.norm_natCast_eq_one_iff]
    first
    | exact hdvd
    | exact (Nat.Prime.coprime_iff_not_dvd p.2).2 hdvd
    | exact ((Nat.Prime.coprime_iff_not_dvd p.2).2 hdvd).symm
    | simpa using hdvd
  rw [NI.logIdeal_eq j I hnI (fun b _ => h1 ▸ NI.norm_int_le j b), h1, Real.log_one]
end PositivityTheory.Xgf
