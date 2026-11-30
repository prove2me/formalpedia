-- Prove2me | solution 1 for GlobalTheory.UnramDiscr.not_valuation_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:43.944566+00:00
-- url     : https://prove2.me/submissions/b40061cf-c88a-4104-b3a6-44fb4009eab9

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr
namespace GlobalTheory.UnramDiscr
theorem _root_.solution {Ω : Type*} [Field Ω] (A : ValuationSubring Ω) {q : ℕ}
    (hq : q.Prime) (hA : A.valuation (q : Ω) < 1) {d : ℤ} (hd : ¬ (q : ℤ) ∣ d) :
    ¬ A.valuation (d : Ω) < 1 := by
  intro h
  have hc : IsCoprime (q : ℤ) d :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq)).mpr hd
  obtain ⟨a, c, hac⟩ := hc
  have e : (a : Ω) * q + c * d = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hac
  have ha : A.valuation (a : Ω) ≤ 1 := (A.valuation_le_one_iff _).mpr (intCast_mem A a)
  have hc : A.valuation (c : Ω) ≤ 1 := (A.valuation_le_one_iff _).mpr (intCast_mem A c)
  have h1 : A.valuation ((a : Ω) * q) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hA
  have h2 : A.valuation ((c : Ω) * d) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) h
  have := Valuation.map_add_lt _ h1 h2
  rw [e, map_one] at this
  exact lt_irrefl _ this
end GlobalTheory.UnramDiscr
