-- Prove2me | solution 1 for WlocSk.HM.emb_conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:46.947477+00:00
-- url     : https://prove2.me/submissions/d76033ad-8661-44bb-b52e-15834047ecf1

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_2f.hex_fc.Thm_WlocSk_HM_Em_conjT
import Theorems.hex_92.hex_2f.Thm_WlocSk_HM_EmT_conjT
import Theorems.hex_52.hex_69.Thm_WlocSk_HM_emb_eq
import Theorems.hex_df.hex_b0.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_conjT
import Theorems.hex_d8.hex_bc.Thm_Formalism_FourierDecayAlt_P_B2x3_Em_conjT
import Theorems.hex_82.hex_3b.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (a : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : (embWb k r a)ᴴ = embWb k r aᴴ := by
  rw [emb_eq, emb_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_one, EmT_conjT, Em_conjT, Matrix.mul_assoc]
end WlocSk.HM
