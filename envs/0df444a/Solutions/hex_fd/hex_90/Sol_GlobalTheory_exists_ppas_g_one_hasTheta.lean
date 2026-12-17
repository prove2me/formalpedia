-- Prove2me | solution 1 for GlobalTheory.exists_ppas_g_one_hasTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:56:14.593971+00:00
-- url     : https://prove2.me/submissions/ec5a697e-efd6-46cf-8899-d75a6039ce19

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_95.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticCurveTheta
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_PPAS_hasTheta_ofPolAV
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
set_option autoImplicit false
noncomputable section
open GlobalTheory.TateCurve
namespace GlobalTheory
theorem _root_.solution :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (E : PPAS (Sp (𝓞 K))), E.g = 1 ∧ E.HasTheta :=
  ⟨realQuadraticSqrtTwentynine, inferInstance, inferInstance, PPAS.ofPolAV (GlobalTheory.WeierstrassCurve.ellPolAV tateW),
    GlobalTheory.WeierstrassCurve.ellPolAV_g tateW, PPAS.hasTheta_ofPolAV _⟩
end GlobalTheory
