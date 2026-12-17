-- Prove2me | solution 1 for GlobalTheory.T.exists_elliptic_curve_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:00.688926+00:00
-- url     : https://prove2.me/submissions/b3a20ad1-b20a-457c-bc24-a81c6f60896c

import Mathlib
import Definitions.hex_95.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticCurveTheta
import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_82.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticCurveThetaStatement
import Theorems.hex_fd.hex_90.Thm_GlobalTheory_exists_ppas_g_one_hasTheta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (E : PPAS (Sp (𝓞 K))), E.g = 1 ∧ E.HasTheta := by
  first | exact @GlobalTheory.exists_ppas_g_one_hasTheta | exact GlobalTheory.exists_ppas_g_one_hasTheta | (intros; apply GlobalTheory.exists_ppas_g_one_hasTheta <;> assumption)
end _root_.GlobalTheory.T
