-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.sumL_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:36:09.209239+00:00
-- url     : https://prove2.me/submissions/4fa15adf-6146-401e-b481-c6ab77dd3570

import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
import Theorems.hex_a3.hex_54.Thm_Formalism_L2_FormalSeriesBounds_VP_addAt_subst
import Theorems.hex_ce.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_VP_good_sumL
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_db.hex_e5.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_subst_zero__0bce5ca5ae89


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ τ' : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution [Finite τ] {A : τ → MvPowerSeries τ' C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0) :
    ∀ L : List (Fin dd → MvPowerSeries τ C), (∀ a ∈ L, GoodPt V a) → ∀ i,
      MvPowerSeries.subst A (sumL Y L i) = sumL Y (L.map fun a j => MvPowerSeries.subst A (a j)) i
  | [], _, _ => subst_zero' hA
  | a :: L, h, i => by
      show MvPowerSeries.subst A (addAt Y a (sumL Y L) i) = addAt Y _ (sumL Y _) i
      rw [addAt_subst Y hA (h a List.mem_cons_self).1 (good_sumL Y L fun b hb => h b (List.mem_cons_of_mem _ hb)).1]
      congr 1
      funext j
      exact solution hA L (fun b hb => h b (List.mem_cons_of_mem _ hb)) j
end Formalism.L2.FormalSeriesBounds.VP
