-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.polProj_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:17:53.313139+00:00
-- url     : https://prove2.me/submissions/c46d940a-d006-42cf-8702-eef962e7e1cb

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (d : ι → ℕ) (m : ι × Fin r →₀ ℕ) (c : K) :
    polProj K d (monomial m c) = if (∀ i, multideg m i = d i) then monomial m c else 0 := by
  have h1 : (monomial m c : MvPolynomial (ι × Fin r) K) = c • basisMonomials (ι × Fin r) K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul]
  unfold polProj
  rw [Module.Basis.constr_basis]
  split_ifs
  · rw [coe_basisMonomials]
  · rw [smul_zero]
end Formalism.MainNotions.G.Joints
