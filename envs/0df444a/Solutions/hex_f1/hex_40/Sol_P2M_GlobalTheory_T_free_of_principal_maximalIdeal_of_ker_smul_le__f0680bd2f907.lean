-- Prove2me | solution 1 for P2M_GlobalTheory_T_free_of_principal_maximalIdeal_of_ker_smul_le__f0680bd2f907
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:19:23.888849+00:00
-- url     : https://prove2.me/submissions/78dd9f8a-d231-4642-9c60-ae2506e4d325

import Mathlib
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLe
import Mathlib
import Definitions.hex_46.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfPrincipalMaximalIdealOfKerSmulLeStatement
import Theorems.hex_94.hex_e9.Thm_GlobalTheory_free_of_principal_maximalIdeal_of_ker_smul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : R), IsLocalRing.maximalIdeal R = Ideal.span {x} → ∀ (N : Type 1) [AddCommGroup N] [Module R N], Module.Finite R N → (∀ n : N, x • n = 0 → n ∈ Ideal.span {a : R | x * a = 0} • (⊤ : Submodule R N)) → Module.Free R N := by
  first | exact @GlobalTheory.free_of_principal_maximalIdeal_of_ker_smul_le | exact GlobalTheory.free_of_principal_maximalIdeal_of_ker_smul_le | (intros; apply GlobalTheory.free_of_principal_maximalIdeal_of_ker_smul_le <;> assumption)
end _root_.GlobalTheory.T
