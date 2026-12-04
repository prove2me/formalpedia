-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TBBx5.isExt_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T23:25:30.11202+00:00
-- url     : https://prove2.me/submissions/1485e3c7-4db5-4dc0-9937-565ae0de5752

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_c9.hex_e7.Thm_Formalism_FourierDecayAlt_P_TBBx1_isExt_self
import Theorems.hex_c9.hex_e7.Thm_Formalism_FourierDecayAlt_P_TBBx1_isExt_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
theorem _root_.solution (P : M.Par) (l0 : ℕ) (Y : Finset ℝ) (N m : ℕ) (w : List C.Letter) (hw : TBB.AdmW P l0 Y w)
    (hN : w.length ≤ N) : TBB.IsExt P l0 Y N m w w := by
  first
  | exact (Formalism.FourierDecayAlt.P.TBBx1.isExt_self hw (by first | assumption | omega | positivity | norm_num | simp_all | linarith))
  | (intros; exact (Formalism.FourierDecayAlt.P.TBBx1.isExt_self hw (by first | assumption | omega | positivity | norm_num | simp_all | linarith)))
  | (apply Formalism.FourierDecayAlt.P.TBBx1.isExt_self <;> first | assumption | infer_instance)
