-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.TendsS.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:44:17.384469+00:00
-- url     : https://prove2.me/submissions/626220e1-2baa-4978-8ff8-3893fcadbed5

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_2a.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
namespace TendsS
theorem _root_.solution {f : ℕ → MvPowerSeries σ C} {F G : MvPowerSeries σ C} (hF : TendsS V f F)
    (hG : TendsS V f G) : F = G := by
  exact MvPowerSeries.ext fun μ => (hF μ).unique (hG μ)
end TendsS
end Formalism.L2.FormalSeriesBounds.RowTiePE0
