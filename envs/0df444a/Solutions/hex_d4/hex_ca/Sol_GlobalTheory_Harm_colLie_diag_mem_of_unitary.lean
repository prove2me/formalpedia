-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_diag_mem_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:33:36.441757+00:00
-- url     : https://prove2.me/submissions/a436b335-42be-4a09-9bad-218dd61e7646

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
import Theorems.hex_9c.hex_b8.Thm_GlobalTheory_Harm_sum_smul_mem_of_sum_zpow_smul_mem_on
import Theorems.hex_a9.hex_6c.Thm_GlobalTheory_Harm_infinite_unit_circle
import Theorems.hex_d7.hex_49.Thm_GlobalTheory_Harm_colActHom_diagInvAt_monomial
import Theorems.hex_15.hex_06.Thm_GlobalTheory_Harm_mulSingle_mem_unitaryGroup
import Theorems.hex_1b.hex_77.Thm_GlobalTheory_Harm_diagInvAt_mem_unitaryGroup
import Theorems.hex_76.hex_8d.Thm_GlobalTheory_Harm_colLie_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (W : Submodule ℂ (Poly ℂ T p q κ))
    (hW : ∀ g : T → GL κ ℂ, (∀ t, (g t : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ) →
      ∀ w ∈ W, colActHom g w ∈ W) (t : T) (k : κ) {w : Poly ℂ T p q κ} (hw : w ∈ W) :
    colLie ℂ p q t k k w ∈ W := by
  have := sum_smul_mem_of_sum_zpow_smul_mem_on W infinite_unit_circle
    (fun u (hu : u * star u = 1) h0 => by rw [h0, zero_mul] at hu; exact zero_ne_one hu)
    w.support (fun m => colWeight m t k) (fun m => monomial m (coeff m w)) (fun u hu => by
      have hu0 : u ≠ 0 := fun h0 => by
        rw [Set.mem_setOf_eq, h0, zero_mul] at hu; exact zero_ne_one hu
      have := hW (Pi.mulSingle t (diagInvAt k (Units.mk0 u hu0)))
        (mulSingle_mem_unitaryGroup t _ (diagInvAt_mem_unitaryGroup k _ hu)) w hw
      rw [w.as_sum, map_sum] at this
      simpa only [colActHom_diagInvAt_monomial, Units.val_zpow_eq_zpow_val, Units.val_mk0] using this)
    Int.cast
  rw [w.as_sum, map_sum]
  simpa only [colLie_monomial] using this
end GlobalTheory.Harm
