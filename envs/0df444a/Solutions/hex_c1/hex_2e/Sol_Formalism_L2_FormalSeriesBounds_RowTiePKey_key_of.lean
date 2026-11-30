-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.key_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:12:08.96653+00:00
-- url     : https://prove2.me/submissions/9d2b0955-0568-42a3-9104-5b255f91156e

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_9f.hex_61.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyGlue
import Theorems.hex_59.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKey_keyLA_of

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
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open PartialDerivEval RowTiePE0 RowTiePProj RowTiePLSmall RowTiePLie
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution (hE : KeyEigSt) (hR : KeyResSt) (hD : KeyDeltaSt) : KeySt := by
  intro C _ _ V O _ _ dd Y d _ I _ p g ε hε hε1 hεx e he x
  let K : KeyData C V O dd d :=
    { ρ := linHom Y
      ρ_int := fun x i j => Y.intAct x i _
      P := linM e
      em := fun a => p.em g a
      em_int := fun a x => p.em_int g a x
      em_frob := fun a x => p.em_frob g a x
      ε := ε
      ε_idem := hε
      ε_one := hε1
      ε_ann := hεx
      P_lim := fun N i j => he N i _ }
  exact keyLA_of hE hR hD C V Y.algClosed Y.cpl O dd d K x
end Formalism.L2.FormalSeriesBounds.RowTiePKey
