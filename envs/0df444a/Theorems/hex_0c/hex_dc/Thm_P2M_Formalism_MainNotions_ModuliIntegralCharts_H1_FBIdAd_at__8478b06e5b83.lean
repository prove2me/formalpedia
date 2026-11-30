-- Prove2me | Theorems.hex_0c.hex_dc.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_at__8478b06e5b83
-- name    : P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_at__8478b06e5b83
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:04:16.036548+00:00
-- url     : https://prove2.me/theorems/0cdc07af-bd0b-5a75-8088-90e54f09ce14
-- title:
--   P2 M Formalism Main Notions Moduli Integral Charts H1 FBId Ad at  8478b06e5b83: P2 M Formalism Main Notions Moduli Integral Charts H1 FBId Ad at  8478b06e5b83
-- statement:
--   The P2 M Formalism Main Notions Moduli Integral Charts H1 FBId Ad at  8478b06e5b83 construction uses the P2 M Formalism Main Notions Moduli Integral Charts H1 FBId Ad at  8478b06e5b83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FBIdAd.lean#L271-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/FBIdAd.lean#L271-L271

import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_ec.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ChartSer
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
variable {S : Type} [CommRing S] {d n n' k : ℕ} (m : ℕ)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0} {x0 : Sp S ⟶ X0}
  (x : ∀ m, jOG x0 d m 1 ⟶ t.G)
variable {m} {y : (jOG x0 d m n).left} {J : ((jOG x0 d m n).left ⟶ t.G.left) → t.PP.L.ι} (hJ : Good t.PP.L y J)
variable {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G}

theorem P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_at__8478b06e5b83 {p q : Q S d 2} (h : p.1 = q.1) (u v : Q S d n) : sq ![u, v] p = sq ![u, v] q := by sorry

alias «Formalism».«MainNotions».«ModuliIntegralCharts».«H1».«FBIdAd».«at₂» := P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_at__8478b06e5b83
