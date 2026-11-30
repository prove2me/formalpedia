-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeRes.res_derivation_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:35:13.289874+00:00
-- url     : https://prove2.me/submissions/aa5a7680-b763-43b1-8b03-7b0f93a88c5b

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
import Theorems.hex_23.hex_80.Thm_GlobalTheory_CompanionTheory_ConeRes_derivation_single
import Theorems.hex_06.hex_36.Thm_GlobalTheory_CompanionTheory_ConeRes_res_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeRes
theorem _root_.solution (k : Fin d)
    (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ)) (AddMonoidAlgebra K (Fin d →₀ ℤ)))
    (hD : ∀ j : Fin d, D (single (Finsupp.single j 1) 1) = if j = k then 1 else 0)
    (a : AddMonoidAlgebra K (Fin d →₀ ℤ)) : res K d (D a) = 0 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m c =>
    have hc : (single m c : AddMonoidAlgebra K (Fin d →₀ ℤ)) = c • single m (1 : K) := by
      rw [smul_single, smul_eq_mul, mul_one]
    have hres : res K d (single (m - Finsupp.single k 1) (1 : K)) * ((m k : ℤ) : K) = 0 := by
      rw [res_single]
      split_ifs with h
      · have hmk : m k = 0 := by
          have h' := DFunLike.congr_fun h k
          simp [Finsupp.finset_sum_apply, Finsupp.single_apply] at h'
          omega
        simp [hmk]
      · simp
    rw [hc, D.map_smul, derivation_single k D hD m, map_smul, ← Int.cast_smul_eq_zsmul K, map_smul,
      smul_eq_mul, smul_eq_mul, mul_comm ((m k : ℤ) : K), hres, mul_zero]
end GlobalTheory.CompanionTheory.ConeRes
