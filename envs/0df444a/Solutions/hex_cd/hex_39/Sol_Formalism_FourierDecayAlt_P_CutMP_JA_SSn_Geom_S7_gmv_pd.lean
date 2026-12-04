-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.gmv_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:49.529849+00:00
-- url     : https://prove2.me/submissions/f3d521c2-cf6f-45db-884c-0c8597abe8b0

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_9c.hex_ca.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_entry
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_7f.hex_fd.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_sum
import Theorems.hex_64.hex_f4.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_const
import Theorems.hex_f8.hex_c6.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mono
import Theorems.hex_ab.hex_fd.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_mul
import Theorems.hex_f0.hex_cc.Thm_PI_UnitaryCorollaryDerivatives_PolynomialDegreeClosure_pd_sum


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
theorem _root_.solution (u : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    U.IsPolyDeg 1 (fun g : Mat k r => (g *ᵥ u) i) := by
  have hfun : (fun g : Mat k r => (g *ᵥ u) i) = fun g => ∑ j ∈ Finset.univ, g i j * u j := by
    funext g; rfl
  rw [hfun]
  exact pd_sum _ fun j _ => pd_mono (by omega) (pd_mul (pd_entry i j) (pd_const (u j) 0))
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
