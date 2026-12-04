-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_at_level_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:53:47.660486+00:00
-- url     : https://prove2.me/submissions/16bb5648-2515-4563-b485-591ca33f7c47

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_68.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG_gq
import Theorems.hex_31.hex_59.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b
import Theorems.hex_5b.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_ioG_gq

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
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution : GeomAtGq := by
  intro k r z z' μsec _ hz hz' hsec c ζ hc hζ
  have h := (hsec.2 ζ hζ).1
  exact ⟨nuG_gq hz.1 hz'.1 c μsec ζ, nuG'_gq hz.1 hz'.1 hc μsec ζ h, ioG_gq hz hz' hc μsec ζ h⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
