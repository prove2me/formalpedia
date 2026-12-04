-- Prove2me | solution 1 for Formalism.IndefR.Eqv.AdelDual.eq_zero_of_mem_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:29.57951+00:00
-- url     : https://prove2.me/submissions/0f22a01e-78a2-4ace-9e17-c61383d25fd8

import Mathlib
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
import Theorems.hex_7c.hex_e8.Thm_Formalism_IndefR_Eqv_AdelDual_exists_pow_lt
import Theorems.hex_7b.hex_fd.Thm_Formalism_IndefR_Eqv_AdelDual_val_factorial_le
import Theorems.hex_33.hex_17.Thm_Formalism_IndefR_Eqv_AdelDual_exists_nat_val_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.AdelDual
open Filter Topology
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Eqv.AdelDual
theorem _root_.solution (x : FiniteAdeleRing (𝓞 F) F)
    (h : ∀ n : ℕ, ∃ y ∈ Formalism.IndefR.PHeisFC.Ohat F, x = n.factorial • y) : x = 0 := by
  refine RestrictedProduct.ext _ _ fun v => ?_
  by_contra hne
  have hne' : x v ≠ 0 := fun h0 => hne (by exact h0)
  have hx0 : Valued.v (x v) ≠ 0 := (Valuation.ne_zero_iff _).mpr hne'
  obtain ⟨N, hN1, hN⟩ := exists_nat_val_lt_one v
  obtain ⟨k, hk⟩ := exists_pow_lt hx0 hN
  obtain ⟨y, hy, rfl⟩ := h (N * k)
  have hyv : Valued.v (y v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mp (hy v)
  have e : ((N * k).factorial • y) v = (((N * k).factorial : ℕ) : v.adicCompletion F) * y v := by
    rw [nsmul_eq_mul]; rfl
  have : Valued.v (((N * k).factorial • y) v) ≤ Valued.v ((N : ℕ) : v.adicCompletion F) ^ k := by
    rw [e, map_mul]
    calc _ ≤ Valued.v (((N * k).factorial : ℕ) : v.adicCompletion F) * 1 := mul_le_mul' le_rfl hyv
      _ = _ := mul_one _
      _ ≤ _ := val_factorial_le v N hN1 k
  exact absurd (lt_of_le_of_lt this hk) (lt_irrefl _)
end Formalism.IndefR.Eqv.AdelDual
