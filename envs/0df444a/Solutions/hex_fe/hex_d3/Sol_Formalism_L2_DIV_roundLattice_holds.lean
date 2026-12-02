-- Prove2me | solution 1 for Formalism.L2.DIV.roundLattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T02:31:09.722918+00:00
-- url     : https://prove2.me/submissions/7de82934-0972-4894-a3ed-9e9e341377e7

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_df.hex_72.Thm_Formalism_L2_DIV_roundLat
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
theorem solution : RoundLat := by
  first
  | exact Formalism.L2.DIV.roundLat
  | (intros; exact Formalism.L2.DIV.roundLat)
  | (apply Formalism.L2.DIV.roundLat <;> first | assumption | infer_instance)
