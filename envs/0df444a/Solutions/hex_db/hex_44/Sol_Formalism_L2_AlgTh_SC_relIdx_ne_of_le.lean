-- Prove2me | solution 1 for Formalism.L2.AlgTh.SC.relIdx_ne_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:48:47.570655+00:00
-- url     : https://prove2.me/submissions/32344638-a0c2-4add-8d54-11fc3de11e82

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst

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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open Formalism.L2.AlgTh.SC
variable {n : Type} [Fintype n]
namespace Formalism.L2.AlgTh.SC
theorem _root_.solution {V : Type*} [AddCommGroup V] {A B L : AddSubgroup V} (h : A ≤ B)
    (hA : relIdx A L ≠ 0) : relIdx B L ≠ 0 := by
  intro h0
  apply hA
  unfold relIdx at *
  exact AddSubgroup.relIndex_eq_zero_of_le_left h h0
end Formalism.L2.AlgTh.SC
