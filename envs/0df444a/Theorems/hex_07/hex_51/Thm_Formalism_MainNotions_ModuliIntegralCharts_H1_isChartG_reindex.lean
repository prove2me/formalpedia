-- Prove2me | Theorems.hex_07.hex_51.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_isChartG_reindex
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.isChartG_reindex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:33.765625+00:00
-- url     : https://prove2.me/theorems/07511001-0e42-5855-95c1-ce3bdea51d4a
-- title:
--   H1: is Chart G reindex
-- statement:
--   The H1 construction uses the is Chart G reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExistsTruncatedIntegralChart.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/ExistsTruncatedIntegralChart.lean#L21-L41

import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_07.hex_16.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartSt
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Theorems.hex_8d.hex_84.Thm_Formalism_L2_Pj_SaturatedCharts_chartTan_of
import Theorems.hex_a4.hex_fe.Thm_Formalism_L2_Pj_SaturatedCharts_combAt_of_prodPts
import Theorems.hex_2d.hex_03.Thm_Formalism_L2_Pj_SaturatedCharts_fst_comp_jetTan
import Theorems.hex_5a.hex_59.Thm_Formalism_L2_Pj_SaturatedCharts_prodPts_of_combAt
import Theorems.hex_bf.hex_ec.Thm_Formalism_L2_Pj_SaturatedCharts_tanAt_of
import Theorems.hex_24.hex_8b.Thm_P2M_Formalism_L2_Pj_SaturatedCharts_isTan_iff__d04a1e6c1c1d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.L2.Pj.SaturatedCharts (toT prodPts_of_combAt combAt_of_prodPts chartTan_of tanAt_of isTan_iff' fst_comp_jetTan)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.isChartG_reindex (t : SAB H X0) {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (d : ℕ) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (F : Fin d → MvPowerSeries (Fin 2 × Fin d) S)
    (act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S) (tg : κ → (Sp (DualNumber S) ⟶ t.G.left))
    (uvec : κ → Fin d → S) (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (h : IsChartG t x0 d F act tg uvec x) (e : κ' ≃ κ) :
    IsChartG t x0 d F act (fun ℓ => tg (e ℓ)) (fun ℓ => uvec (e ℓ)) x := by sorry
