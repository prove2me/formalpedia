-- Prove2me | solution 1 for GlobalTheory.JointHarm.Minor.derivation_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:05:07.093751+00:00
-- url     : https://prove2.me/submissions/a6308b10-3ca0-4f21-a6a0-1a03ba9739f1

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_JointHarm_Minor_derivation_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
namespace GlobalTheory.JointHarm.Minor
theorem _root_.solution {A n : Type*} [CommRing A] [Algebra ℂ A] [DecidableEq n] [Fintype n]
    (D : Derivation ℂ A A) (M : Matrix n n A) :
    D M.det = ∑ i, (M.updateRow i fun j => D (M i j)).det := by
  have key : ∀ N : Matrix n n A,
      N.det = ∑ π : Equiv.Perm n, (Equiv.Perm.sign π : ℤ) • ∏ i, N i (π i) := by
    intro N
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Units.smul_def]
    rfl
  rw [key M, map_sum]
  simp_rw [key, map_zsmul, derivation_prod D Finset.univ, Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.updateRow_apply]
  split_ifs with h
  · subst h
    rfl
  · rfl
end GlobalTheory.JointHarm.Minor
