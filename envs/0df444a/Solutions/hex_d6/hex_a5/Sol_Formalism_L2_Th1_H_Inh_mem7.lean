-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.mem7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:28.754251+00:00
-- url     : https://prove2.me/submissions/64533583-d9e6-4fde-b551-94d04f78e604

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution (z : ℂ) : z ∈ L7.lattice ↔ z ∈ (cmPair 1 1 7 one_pos (by norm_num)).lattice := by
  rw [show L7 = Formalism.L2.Th1.F.scalePair (cmPair 1 1 7 one_pos (by norm_num)) 1 one_ne_zero from rfl,
    (Formalism.L2.Th1.F.homogeneity _ 1 one_ne_zero).1 z, inv_one, one_mul]
end Formalism.L2.Th1.H.Inh
