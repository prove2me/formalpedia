-- Prove2me | Theorems.hex_2c.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_TL_limJ_tt_subst
-- name    : ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_tt_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:11.927964+00:00
-- url     : https://prove2.me/theorems/2cfb7ce1-6e88-546b-b76e-faf87835eaba
-- title:
--   TL: lim J tt subst
-- statement:
--   The TL construction uses the lim J tt subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L136-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/TopLimitModules/LimJMemSmulTop.lean#L136-L169

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop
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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {T : Type} [CommRing T]

theorem ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_tt_subst {σ τ : Type} [Finite σ] [Finite τ] (k : ℕ) (a : σ → MvPowerSeries τ T)
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ T) :
    truncTotalAlgHom τ T (k + 1) (MvPowerSeries.subst (R := T) (S := T) a f) =
      MvPolynomial.aeval (fun i => truncTotalAlgHom τ T (k + 1) (a i)) (truncTotal (k + 1) f) := by sorry
