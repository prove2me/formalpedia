-- Prove2me | Theorems.hex_28.hex_a5.Thm_AnalyticReference_unif_of
-- name    : AnalyticReference.unif_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:18:27.630111+00:00
-- url     : https://prove2.me/theorems/28a5fa4f-5873-57ee-b733-0988c23ce064
-- title:
--   Analytic Reference: unif of
-- statement:
--   The Analytic Reference construction uses the unif of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/FlagImmersion.lean#L81-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/FlagImmersion.lean#L81-L106

import Definitions.hex_c7.hex_b5.Def_Development_WeilBound_CoreStatements_CentralCharts_TopLeIffCentre
import Definitions.hex_62.hex_32.Def_Development_WeilBound_CoreStatements_CentralCharts_FlagImmersion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference
open AlgebraicGeometry CategoryTheory NumberField Filter Topology Matrix
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB RootFieldNumerics
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}

theorem AnalyticReference.unif_of (hLP : LocPer) (hT : Transport) (hFV : FrameVals) (hPM : PerMat) (hFI : FlagImm) (hC : CountGen)
    (hG : Top.Given) (hN : 1 ≤ D.p + D.q) (Gr : RefGeo Y) (An : Gr.An) :
    IsUniformised An.Sys.A An.Sys.open' D.p fun p => An.Sys.potH (some p) := by sorry
