-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.chSt_of_upChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:02.126051+00:00
-- url     : https://prove2.me/submissions/e706c6cb-f4f4-4c40-9573-1646cb5cabca

import Definitions.hex_78.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_ChartHypothesisOfCharacters
import Definitions.hex_77.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpF
import Theorems.hex_45.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_CharacteristicFromRanks_CH_of_UP
import Theorems.hex_b3.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_PairData_yOf_int
import Theorems.hex_bc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_charGerm_holds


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ CharacteristicFromRanks
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {I : Fin 2 → Type} [∀ g, Fintype (I g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : PairData Y d I) (hr : (Y.raw p).RankHyp)
    (Hc : ∀ g, (Y.raw p).CartHyp V g) (h : UPCharSt Y p Hc) : RawChart.CHSt Hc := by
  obtain ⟨hh, χ, hχ, hUP⟩ := h
  exact CH_of_UP (fun g => RawChart.cart (Hc g)) p.n p.j p.j' p.big hr.big_compl hh
    (fun g i x => p.yOf g (χ g i) x) (fun g i x => p.yOf_int g (hχ g i) x) hUP
    (fun g i S t ht => charGerm_holds C V O dd Y d I p Hc (χ g i) (hχ g i) g S t ht)
end Formalism.L2.FormalSeriesBounds
