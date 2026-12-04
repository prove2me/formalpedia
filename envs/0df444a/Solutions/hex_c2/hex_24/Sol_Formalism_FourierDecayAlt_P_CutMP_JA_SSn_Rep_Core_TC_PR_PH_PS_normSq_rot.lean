-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.PS.normSq_rot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:04:22.511347+00:00
-- url     : https://prove2.me/submissions/9d5e5642-5852-434a-b117-140efb0df289

import Definitions.hex_7e.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPhaseCut
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
import Theorems.hex_82.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_rot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.PS
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.PS
theorem _root_.solution (θ : ℝ) (ζ : ℂ) : Complex.normSq (rot θ ζ) = Complex.normSq ζ := by
  unfold rot
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.PS
