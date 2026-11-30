-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TopExtSplit.wedgeSum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:36.725743+00:00
-- url     : https://prove2.me/submissions/c9970f07-4c1e-4d85-862c-6b32f9ce5bcd

import Mathlib
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsDetEquivOfSubsingleton
import Definitions.hex_a6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorPowerSplit
import Theorems.hex_56.hex_15.Thm_GlobalTheory_SymAlg_baseChangeEquiv_tmul
import Theorems.hex_92.hex_73.Thm_GlobalTheory_TopExt_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SymAlg.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.TopExt.dualEquiv_apply



set_option autoImplicit false
open TensorProduct Module Function
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopExtSplit
open GlobalTheory.TopExt
variable {R F H L : Type*} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup H] [Module R H]
  [AddCommGroup L] [Module R L]
namespace GlobalTheory.CompanionTheory.TopExtSplit
theorem _root_.solution (i : F →ₗ[R] H) (s : L →ₗ[R] H) (c : ℕ) (a : Fin (c + 1))
    (t : (⋀[R]^(a : ℕ) F) ⊗[R] (⋀[R]^(c - a) L)) :
    wedgeSum i s c (Pi.single a t) = wedgePiece i s c a t := by
  rw [wedgeSum, LinearMap.lsum_apply, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp
end GlobalTheory.CompanionTheory.TopExtSplit
