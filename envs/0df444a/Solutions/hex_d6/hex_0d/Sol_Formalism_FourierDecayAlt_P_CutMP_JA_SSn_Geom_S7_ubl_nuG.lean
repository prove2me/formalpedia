-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.ubl_nuG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:14:33.763038+00:00
-- url     : https://prove2.me/submissions/50326733-38dc-48f0-8f79-cd349e91cb21

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_omW_pd
import Theorems.hex_31.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_omW_sq
import Theorems.hex_a7.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_geG_sub
import Theorems.hex_0e.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_ubl_unitH
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
theorem _root_.solution (h6 : UBLInvSqrt) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) : UBL (nuG z z') (geG k r z z' ε) n (r + 1) (2 * (r + 1)) := by
  have hT : 0 < Tz k r z := hz.2
  refine ubl_unitH h6 (geG_sub z z' ε) (fun g => PI.UnitaryGroupMassFormula.GsFr.omW k r z z' g) (fun i => omW_pd z z' i)
    (c := ε / Tz k r z) (div_pos hε hT) (fun g hg => ?_) n
  show ε / Tz k r z ≤ (herm (Hpk k r) (PI.UnitaryGroupMassFormula.GsFr.omW k r z z' g) (PI.UnitaryGroupMassFormula.GsFr.omW k r z z' g)).re
  rw [omW_sq hz hz' hg.1, Complex.ofReal_re]
  have hT0 : 0 ≤ Tz k r z := hT.le
  have hG : ε ≤ Gf k r z z' g := hg.2
  gcongr
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
