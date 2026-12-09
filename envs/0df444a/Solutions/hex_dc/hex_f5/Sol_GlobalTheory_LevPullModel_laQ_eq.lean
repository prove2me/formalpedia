-- Prove2me | solution 1 for GlobalTheory.LevPullModel.laQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:03:36.087124+00:00
-- url     : https://prove2.me/submissions/b1c337db-77a5-4452-8267-ca45adf7ac13

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9f.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPullOfMoveInv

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
open GlobalTheory GlobalTheory.LevPullModel
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LevPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.LevPullModel
theorem _root_.solution : LaQ Dw l = LevQ Dw l := rfl
end GlobalTheory.LevPullModel
