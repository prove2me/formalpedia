-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.biadd_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:59:11.573443+00:00
-- url     : https://prove2.me/submissions/7ff67267-c6ea-44fa-b94e-80004c4cf771

import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Theorems.hex_d3.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_sumL
import Theorems.hex_ac.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_biadd_right_list
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_1b.hex_11.Thm_Formalism_L2_FormalSeriesBounds_IsIU_mul
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IsIU_prod
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_a8.hex_27.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_act
import Theorems.hex_9f.hex_05.Thm_Formalism_L2_FormalSeriesBounds_VP_biadd_left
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
theorem _root_.solution (x : O) (l : List (Fin dd → MvPowerSeries τ C)) (h : ∀ a ∈ l, GoodPt V a) :
    ∃ U : MvPowerSeries τ C, IsIU V U ∧ mvExp (hAt Y (sumL Y l) (actAt Y x (sumL Y l))) * U =
      (l.map fun a => (l.map fun b => mvExp (hAt Y a (actAt Y x b))).prod).prod := by
  have hx : ∀ a ∈ l.map (actAt Y x), GoodPt V a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact (h b hb).act Y x
  obtain ⟨U, hU, e⟩ := biadd_left Y (good_sumL Y _ hx) l h
  obtain ⟨U', hU', e'⟩ := biadd_right_list Y (l.map (actAt Y x)) hx l h
  refine ⟨U * U', hU.mul hU', ?_⟩
  rw [actAt_sumL Y x l h, ← mul_assoc, e, e']
  simp only [List.map_map]
  rfl
end Formalism.L2.FormalSeriesBounds.VP
