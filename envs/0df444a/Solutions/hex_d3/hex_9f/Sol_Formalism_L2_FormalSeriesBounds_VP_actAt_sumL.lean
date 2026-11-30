-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.actAt_sumL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:35:12.232051+00:00
-- url     : https://prove2.me/submissions/64d554d5-c39b-45e0-85c8-d34a1efca1bd

import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Theorems.hex_2d.hex_a7.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_addAt
import Theorems.hex_c7.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_zero
import Theorems.hex_ce.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_VP_good_sumL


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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (x : O) : ∀ l : List (Fin dd → MvPowerSeries τ C), (∀ a ∈ l, GoodPt V a) →
    actAt Y x (sumL Y l) = sumL Y (l.map (actAt Y x))
  | [], _ => actAt_zero Y x
  | a :: l, h => by
      show actAt Y x (addAt Y a (sumL Y l)) = addAt Y (actAt Y x a) (sumL Y (l.map (actAt Y x)))
      rw [actAt_addAt Y x (h a List.mem_cons_self).1
        (good_sumL Y l fun b hb => h b (List.mem_cons_of_mem _ hb)).1,
        solution x l fun b hb => h b (List.mem_cons_of_mem _ hb)]
end Formalism.L2.FormalSeriesBounds.VP
