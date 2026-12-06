-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.comp_inclQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:48:15.707375+00:00
-- url     : https://prove2.me/submissions/f777c423-6328-47f9-a317-15645373809b

import Mathlib
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_5b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycFieldA
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Theorems.hex_b6.hex_79.Thm_GlobalTheory_LKRes_ResSplit_comp_tmul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution {f : ℕ} (hq : qK p K = p ^ f) (r i : ℕ) (b : Qr p r) :
    ((comp p K hq r i (inclQ p K r b) : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) =
      (frobK p (Q0 p) ^ i) (b : PadicAlgCl p) := by
  have h : inclQ p K r b = ((1 : K) ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) := rfl
  rw [h, comp_tmul, IntermediateField.coe_one, one_mul]
end GlobalTheory.LKRes.ResSplit
