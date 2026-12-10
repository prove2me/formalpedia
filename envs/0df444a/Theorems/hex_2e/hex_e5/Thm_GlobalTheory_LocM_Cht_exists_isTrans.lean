-- Prove2me | Theorems.hex_2e.hex_e5.Thm_GlobalTheory_LocM_Cht_exists_isTrans
-- name    : GlobalTheory.LocM.Cht.exists_isTrans
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:03:27.346853+00:00
-- url     : https://prove2.me/theorems/2ee5921f-0e45-58bd-ac83-f0a6b3ada64f
-- title:
--   Cht: exists is Trans
-- statement:
--   The Cht construction uses the exists is Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankEqZeroIff.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankEqZeroIff.lean#L143-L149

import Mathlib
import Definitions.hex_ff.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemMaximalIdealBall
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.Cht.exists_isTrans (hN : N2 Y) (i i' : Idx H p) (hl : i.l.Dvd i'.l) (hc : i.c.F ≤ i'.c.F) :
    ∃ mu, IsTrans i i' (hN.2.choose i i' hl hc) mu := by sorry
