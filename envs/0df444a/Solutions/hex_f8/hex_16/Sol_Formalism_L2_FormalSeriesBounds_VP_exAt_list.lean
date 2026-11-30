-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.exAt_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:27:40.051995+00:00
-- url     : https://prove2.me/submissions/2e672a76-dfa3-4075-8faa-8fe5e4f99971

import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Definitions.hex_dc.hex_7c.Def_Formalism_LocalToGlobal_CharacterGerms_ValueEquationOfProjectors
import Theorems.hex_0d.hex_c1.Thm_Formalism_L2_FormalSeriesBounds_VP_ex_add
import Theorems.hex_63.hex_36.Thm_Formalism_L2_FormalSeriesBounds_VP_exAt_zero
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add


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
theorem _root_.solution : ∀ L : List (Fin dd → MvPowerSeries τ C),
    (∀ a ∈ L, ∀ i, MvPowerSeries.constantCoeff (a i) = 0) →
    exAt Y (fun m => (L.map fun a => a m).sum) = sumL Y (L.map (exAt Y))
  | [], _ => exAt_zero Y
  | a :: L, h => by
      have hL : ∀ m, MvPowerSeries.constantCoeff ((L.map fun a => a m).sum) = 0 := by
        intro m
        rw [map_list_sum, List.map_map]
        refine List.sum_eq_zero ?_
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact h b (List.mem_cons_of_mem _ hb) m
      show exAt Y (fun m => ((a :: L).map fun a => a m).sum) = addAt Y (exAt Y a) (sumL Y (L.map (exAt Y)))
      rw [← solution L fun b hb => h b (List.mem_cons_of_mem _ hb), ← ex_add Y (h a List.mem_cons_self) hL]
      rfl
end Formalism.L2.FormalSeriesBounds.VP
