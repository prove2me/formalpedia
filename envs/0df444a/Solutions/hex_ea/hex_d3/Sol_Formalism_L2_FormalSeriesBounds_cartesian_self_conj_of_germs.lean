-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.cartesian_self_conj_of_germs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T04:51:44.020396+00:00
-- url     : https://prove2.me/submissions/64d078d5-f895-4af9-a41b-4578816a6a5a

import Definitions.hex_f6.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCartSelfSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Theorems.hex_3a.hex_19.Thm_Formalism_L2_FormalSeriesBounds_addCvSelf_of
import Theorems.hex_5b.hex_17.Thm_Formalism_L2_FormalSeriesBounds_cartSelf_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd)
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hPT : PTSelfSt) (hG : GermIAllSt) (hStab : HStabSelfSt) : CartSelfSt := cartSelf_of hPT (addCvSelf_of hG) hStab
end Formalism.L2.FormalSeriesBounds
