-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.polProj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:00:09.935493+00:00
-- url     : https://prove2.me/submissions/311edea9-0cda-4b58-ba43-fd37f77a2dc8

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_cc.hex_d0.Thm_Formalism_MainNotions_G_Joints_polProj_monomial
import Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_Joints_monomial_mem_Pol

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
theorem _root_.solution (d : ι → ℕ) (F : MvPolynomial (ι × Fin r) K) : polProj K d F ∈ Pol K r d := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [polProj_monomial]
    split_ifs with h
    · exact monomial_mem_Pol d m c h
    · exact Submodule.zero_mem _
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
end Formalism.MainNotions.G.Joints
