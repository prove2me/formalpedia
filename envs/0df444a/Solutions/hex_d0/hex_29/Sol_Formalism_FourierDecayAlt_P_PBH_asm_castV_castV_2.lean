-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBH.asm_castV_castV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:55:25.00082+00:00
-- url     : https://prove2.me/submissions/b3dc9cfb-207a-4742-9aab-0886406d3ae0

import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
theorem solution {k a b d : ℕ} (h1 : a = b) (h2 : b = d) (v : Fin (2 * a + k + 1) → ℂ) :
    D.castV h2 (D.castV h1 v) = D.castV (h1.trans h2) v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
