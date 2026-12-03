-- Prove2me | solution 1 for Formalism.HC.D7.iod_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:22:29.500796+00:00
-- url     : https://prove2.me/submissions/d6996e3b-3abf-42ca-a797-676afa769b49

import Definitions.hex_55.hex_05.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ArtinMapSecondEqJacobiSym
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_7f.hex_71.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_EqOfPowEqOne
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_95.hex_fe.Thm_Formalism_HC_D7_eq_of_pow_eq_one
import Theorems.hex_a1.hex_31.Thm_Formalism_HC_D7_no_root_d
import Theorems.hex_6b.hex_d1.Thm_Formalism_FrobeniusOrbits_hostInertia
import Theorems.hex_5c.hex_af.Thm_Formalism_Q3_hostInertia
import Theorems.hex_02.hex_04.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_intCast_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.HC Formalism.HC.D7
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable {e q d : ℕ} (hH : HostHyp q d) {L : Type} [Field L] [NumberField L] {ζ a b : L}
  (h : IsLayer (e + 2) q d ζ a b)
include hH h
namespace Formalism.HC.D7
theorem _root_.solution (σ : hostE ζ a b ≃ₐ[ℚ] hostE ζ a b) (hσ : galE e ζ a b σ = ((1, -1), 1)) (x : hostE ζ a b)
    (hx : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) : σ x = x := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hxn⟩
  have hmpos : 0 < orderOf x := orderOf_pos_iff.2 hfin
  have hprim : IsPrimitiveRoot x (orderOf x) := IsPrimitiveRoot.orderOf x
  have hd : ¬ d ∣ orderOf x := by
    rintro ⟨k, hk⟩
    have hη : IsPrimitiveRoot (x ^ k) d := hprim.pow hmpos (by rw [hk, mul_comm])
    exact no_root_d hH h _ (hη.map_of_injective (algebraMap (hostE ζ a b) L).injective)
  have : Fact d.Prime := ⟨hH.2.1⟩
  obtain ⟨P, hPp, hPl, -⟩ := exists_prime_mem (hostE ζ a b) d hH.2.1
  have hin := ((hostInertia e q d hH L ζ a b h σ).2.2 P).mpr (Or.inr hσ)
  have hint : IsIntegral ℤ x := hprim.isIntegral hmpos
  let X : 𝓞 (hostE ζ a b) := ⟨x, hint⟩
  have hX : X ^ orderOf x = 1 := by
    apply RingOfIntegers.ext
    have : ((X ^ orderOf x : 𝓞 (hostE ζ a b)) : hostE ζ a b) = (X : hostE ζ a b) ^ orderOf x := by push_cast; rfl
    rw [this]
    exact hprim.pow_eq_one
  have hX' : (σ • X) ^ orderOf x = 1 := by rw [← smul_pow', hX, smul_one]
  have hm : ((orderOf x : ℕ) : 𝓞 (hostE ζ a b)) ∉ P := by
    intro h0
    have h1 := (odd_intCast_mem_iff d P ((orderOf x : ℕ) : ℤ)).mp (by exact_mod_cast h0)
    exact hd (by exact_mod_cast h1)
  have := eq_of_pow_eq_one P hm hX' hX (hin X)
  exact congrArg (fun y : 𝓞 (hostE ζ a b) => (y : hostE ζ a b)) this
end Formalism.HC.D7
