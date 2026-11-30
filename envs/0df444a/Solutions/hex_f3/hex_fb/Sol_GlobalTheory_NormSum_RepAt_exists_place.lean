-- Prove2me | solution 1 for GlobalTheory.NormSum.RepAt.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:01.781048+00:00
-- url     : https://prove2.me/submissions/04379ea2-454c-4cda-b1f1-d96e5feab4c4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimes
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.RepAt
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
namespace GlobalTheory.NormSum.RepAt
theorem _root_.solution (p : ℕ) (hp : p.Prime) : ∃ v : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ v.asIdeal ∧
    ∀ w : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ w.asIdeal → w = v := by
  have h1 : Prime (p : 𝓞 ℚ) := by
    rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
    exact Nat.prime_iff_prime_int.1 hp
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨Ideal.span {(p : 𝓞 ℚ)}, (Ideal.span_singleton_prime h1.ne_zero).2 h1,
    by rw [Ne, Ideal.span_singleton_eq_bot]; exact h1.ne_zero⟩
  refine ⟨v, Ideal.mem_span_singleton_self _, fun w hw => HeightOneSpectrum.ext ?_⟩
  exact (v.isMaximal.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hw)).symm
end GlobalTheory.NormSum.RepAt
