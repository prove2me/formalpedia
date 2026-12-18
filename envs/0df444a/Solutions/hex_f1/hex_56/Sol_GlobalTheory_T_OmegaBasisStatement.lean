-- Prove2me | solution 1 for GlobalTheory.T.OmegaBasisStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:12:48.497484+00:00
-- url     : https://prove2.me/submissions/ff09c09a-d72c-4312-a394-c647542c484f

import Mathlib
import Definitions.hex_bc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBasisStatementStatement
import Theorems.hex_e3.hex_eb.Thm_GlobalTheory_OmegaHT_RankForms_basisSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.OmegaHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.OmegaHT.BasisSt := by
  first | exact @GlobalTheory.OmegaHT.RankForms.basisSt | exact GlobalTheory.OmegaHT.RankForms.basisSt | (intros; apply GlobalTheory.OmegaHT.RankForms.basisSt <;> assumption)
end _root_.GlobalTheory.T
