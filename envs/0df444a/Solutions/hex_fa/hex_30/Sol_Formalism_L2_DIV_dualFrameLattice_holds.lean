-- Prove2me | solution 1 for Formalism.L2.DIV.dualFrameLattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:29:12.641762+00:00
-- url     : https://prove2.me/submissions/2ebeed97-e13f-44a5-a052-141cc80c1237

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_01.hex_0c.Thm_GlobalTheory_dualFrLattice_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
theorem solution : DualFrLattice := by
  first
  | exact GlobalTheory.dualFrLattice_holds
  | (intros; exact GlobalTheory.dualFrLattice_holds)
  | (apply GlobalTheory.dualFrLattice_holds <;> first | assumption | infer_instance)
