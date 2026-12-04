-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.inner_product_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:51:48.274927+00:00
-- url     : https://prove2.me/submissions/a080dfd2-b020-4424-af1a-0bcbd39d908a

import Definitions.hex_b5.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOp2
import Definitions.hex_f0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAStarOpFundQ
import Theorems.hex_71.hex_05.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_add_right_alt
import Theorems.hex_a6.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_conj_symm_alt
import Theorems.hex_f8.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_neg_right_alt
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.MAx2.Adj
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
theorem _root_.solution {f g V : SmQ r TT} (hV : V ∈ Test r TT) : ip0 (f - g) V = ip0 f V - ip0 g V := by
  rw [inner_conj_symm_alt, sub_eq_add_neg, inner_add_right_alt hV, inner_neg_right_alt, map_add, map_neg, ← inner_conj_symm_alt, ← inner_conj_symm_alt,
    ← sub_eq_add_neg]
end Formalism.FourierDecayAlt.P.CutMP.JA.SA
