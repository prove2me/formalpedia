-- Prove2me | solution 1 for GlobalTheory.T.OmegaLink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:23:08.704998+00:00
-- url     : https://prove2.me/submissions/6accec76-a049-43d2-867a-8ab5e14b72a8

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatement
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_00.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatementStatement
import Theorems.hex_b2.hex_1a.Thm_GlobalTheory_OmegaHT_Link_linkSt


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
theorem _root_.solution : GlobalTheory.OmegaHT.LinkSt := by
  first | exact @GlobalTheory.OmegaHT.Link.linkSt | exact GlobalTheory.OmegaHT.Link.linkSt | (intros; apply GlobalTheory.OmegaHT.Link.linkSt <;> assumption)
end _root_.GlobalTheory.T
