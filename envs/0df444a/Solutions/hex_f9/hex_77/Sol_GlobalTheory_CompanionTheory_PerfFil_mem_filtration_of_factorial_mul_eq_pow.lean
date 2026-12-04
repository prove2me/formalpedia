-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.mem_filtration_of_factorial_mul_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:12.866076+00:00
-- url     : https://prove2.me/submissions/7f4bba3a-7f63-4e43-910d-4473230cc005

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_c0.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSaturatedStatement
import Definitions.hex_20.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerIdealTorsionFree
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationDividedPowerStructures
import Theorems.hex_3a.hex_19.Thm_GlobalTheory_CompanionTheory_PerfFil_exists_natCast_mul_eq_l_pow
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_CompanionTheory_PerfFil_pow_mem_filtration_of_mem_one
import Theorems.hex_76.hex_8e.Thm_GlobalTheory_CompanionTheory_PerfFil_mem_filtration_of_prime_pow_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution {x : A.Acr0} (hx : x ∈ A.Fil0 1) (k : ℕ) (y : A.Acr0)
    (e : (k.factorial : A.Acr0) * y = x ^ k) : y ∈ A.Fil0 k := by
  obtain ⟨w, hw⟩ := exists_natCast_mul_eq_l_pow A k.factorial_ne_zero le_rfl
  refine mem_filtration_of_prime_pow_mul_mem A k (k.factorial.factorization l) y ?_
  rw [← hw, mul_right_comm, e, mul_comm]
  exact Ideal.mul_mem_left _ _ (pow_mem_filtration_of_mem_one A hx k)
end GlobalTheory.CompanionTheory.PerfFil
