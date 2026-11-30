-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_sumL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:54.877659+00:00
-- url     : https://prove2.me/submissions/cbe6dfe5-0e03-4bc8-9cc5-b80b522ad52b

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_70.hex_21.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_zeroL
import Theorems.hex_68.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_VS_HK_addL
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_ff.hex_a4.Thm_Formalism_BaseCaseIdentities_HasWt_zero
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_3d.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_EqOn_refl
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add
import Theorems.hex_99.hex_6e.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_zero
import Theorems.hex_94.hex_83.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_add
import Theorems.hex_ba.hex_2a.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_refl
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans
import Theorems.hex_da.hex_f5.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_add
import Theorems.hex_33.hex_63.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_zero
import Theorems.hex_85.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_add
import Theorems.hex_d3.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_zero
import Theorems.hex_3b.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_add
import Theorems.hex_d5.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VS_GK_zero
import Theorems.hex_9f.hex_82.Thm_Formalism_L2_FormalSeriesBounds_VS_cc_HK
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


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
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution {ι : Type} (s : Finset ι) {κ : ι → WVO (IS I0) → C} (h : ∀ i ∈ s, GK Y p (κ i))
    {κ' : WVO (IS I0) → C} (h' : GK Y p κ') :
    Cg V (AA Y p) (HK Y p (∑ i ∈ s, κ i) κ') (∑ i ∈ s, HK Y p (κ i) κ') := by
  classical
  have hG : ∀ t : Finset ι, (∀ i ∈ t, GK Y p (κ i)) → GK Y p (∑ i ∈ t, κ i) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · intro _
      show GImg V (AA Y p) (EK Y p (∑ i ∈ (∅ : Finset ι), κ i))
      rw [Finset.sum_empty, EK_zero]
      exact GImg.zero (cc_AA Y p)
    · intro a t ha ih ht
      show GImg V (AA Y p) (EK Y p (∑ i ∈ insert a t, κ i))
      rw [Finset.sum_insert ha, ← EK_add]
      exact GImg.add (Y := Y) (cc_AA Y p) (ht a (Finset.mem_insert_self a t))
        (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    rw [HK_zeroL]
    exact Cg.refl (cc_AA Y p) (map_zero _)
  · intro a t ha ih h
    have ht : ∀ i ∈ t, GK Y p (κ i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Cg.trans (cc_AA Y p) (HK_addL Y p (h a (Finset.mem_insert_self a t)) (hG t ht) h')
      (Cg.add (cc_AA Y p) (Cg.refl (cc_AA Y p) (cc_HK Y p _ _)) (ih ht))
end Formalism.L2.FormalSeriesBounds.VS
