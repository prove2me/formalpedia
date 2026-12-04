-- Prove2me | solution 1 for Formalism.L2.Col.vP_eq_zero_of_isUnit_redP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:59.61818+00:00
-- url     : https://prove2.me/submissions/896422e2-fb81-44fb-b534-003536928d4a

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Theorems.hex_33.hex_26.Thm_Formalism_L2_Col_ocbA_pow_red
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_1e.hex_fe.Thm_Formalism_L2_Col_reduction_eq_zero_of_not_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {u : E} (hI : IntAt P u)
    (hU : IsUnit (redP P u)) : LocE.vP P q u = 0 := by
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  have hex : ∃ z : ℤ, IsUnit (redP P (u / (q : E) ^ z)) := ⟨0, by rwa [zpow_zero, div_one]⟩
  have hspec : IsUnit (redP P (u / (q : E) ^ LocE.vP P q u)) := by
    unfold LocE.vP
    exact Classical.epsilon_spec hex
  by_contra hne
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (LocE.vP P q u)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk, zpow_natCast] at hspec
    by_cases hI' : IntAt P (u / (q : E) ^ (k' + 1))
    · have e : u = (q : E) ^ (k' + 1) * (u / (q : E) ^ (k' + 1)) := by field_simp
      have h0 : redP P u = 0 := by
        rw [e, reduction_mul (ocbA_pow_red hq k').1 hI', (ocbA_pow_red hq k').2, zero_mul]
      rw [h0] at hU
      exact not_isUnit_zero hU
    · rw [reduction_eq_zero_of_not_integral P hI'] at hspec
      exact not_isUnit_zero hspec
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk, zpow_neg, zpow_natCast, div_inv_eq_mul, reduction_mul hI (ocbA_pow_red hq k').1, (ocbA_pow_red hq k').2,
      mul_zero] at hspec
    exact not_isUnit_zero hspec
end Formalism.L2.Col
