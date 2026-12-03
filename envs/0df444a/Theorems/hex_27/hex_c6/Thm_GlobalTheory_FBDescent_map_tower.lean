-- Prove2me | Theorems.hex_27.hex_c6.Thm_GlobalTheory_FBDescent_map_tower
-- name    : GlobalTheory.FBDescent.map_tower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:48.635711+00:00
-- url     : https://prove2.me/theorems/27c632d1-a35c-54d5-86d5-a51e16b01bdf
-- title:
--   FBDescent: map tower
-- statement:
--   The FBDescent construction uses the map tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L268-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IntegralChartFormalBiext.lean#L268-L274

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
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
open GlobalTheory GlobalTheory.FBDescent
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FBMap
variable {R k : Type} [CommRing R] [CommRing k] {f : R →+* k} {d : ℕ}
variable {O : Type} [CommRing O]

theorem GlobalTheory.FBDescent.map_tower {F : Type} [CommRing F] [Algebra R k] [Algebra k F] [Algebra R F] [IsScalarTower R k F]
    {σ : Type} (g : MvPowerSeries σ R) :
    MvPowerSeries.map (algebraMap R F) g =
      MvPowerSeries.map (algebraMap k F) (MvPowerSeries.map (algebraMap R k) g) := by sorry
