-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.char_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:20:29.71386+00:00
-- url     : https://prove2.me/submissions/0edcdf97-77a6-481f-a1ac-8501186f1ff0

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf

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
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
variable {Y : FBChart C V O dd} {d : ℕ} {I0 : Type} [Fintype I0]
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution (p : SelfData Y d I0) (g : Fin 2) (α : O) (c : I0) :
    p.em (p.ty0 c) (if g = 0 then α else star α) = p.em ((Y.rawSelf p).ty g c) α := by
  fin_cases g
  · simp [FBChart.rawSelf]
  · simp [FBChart.rawSelf, p.em_conj]
end Formalism.L2.FormalSeriesBounds.OActSelf
