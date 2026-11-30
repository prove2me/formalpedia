-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.inv_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:51:54.385902+00:00
-- url     : https://prove2.me/submissions/d76ef830-55a4-4157-8e90-8b142f9e79cc

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_aa.hex_4f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mo_mono
import Theorems.hex_fe.hex_e3.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sub_Mo
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_6b.hex_d5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mv_mem
import Theorems.hex_55.hex_86.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_mv
import Theorems.hex_e4.hex_47.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_id
import Theorems.hex_2f.hex_78.Thm_Formalism_L2_SG_Pf_unitaryCongruence_lt_sub
import Theorems.hex_14.hex_1c.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset)
    (hc1 : ∀ a : Fin r, (I.fmat x - 1) *ᵥ e0 a ∈ Mo I g (e0 '' {b | b.1 < a.1}))
    (hc3 : ∀ i : Fin k, (I.fmat x - 1) *ᵥ bw i ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1})) :
    ∀ i : Fin k, (I.fmat x⁻¹ - 1) *ᵥ bw i ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < i.1}) := by
  have hxi : x⁻¹ ∈ I.Kset := K_inv I hx
  have he := inv_e I g e0 hx hc1
  have key : ∀ m : ℕ, ∀ v ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < m}),
      I.fmat x⁻¹ *ᵥ v ∈ Mo I g (Set.range e0 ∪ bw '' {j | j.1 < m}) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      refine mv_mem I _ g _ _ ?_ (mL_mv I (fun y hy => K_mv I hxi hy) g (mL_Mo I))
      have hsplit : ∀ w : VA I, I.fmat x⁻¹ *ᵥ w = w + (I.fmat x⁻¹ - 1) *ᵥ w := by
        intro w
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      rintro _ (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
      · rw [hsplit]
        exact add_mem (sub_Mo I (Or.inl ⟨a, rfl⟩))
          (Mo_mono I ((Set.image_subset_range _ _).trans Set.subset_union_left) (he a))
      · rw [hsplit, inv_id]
        refine add_mem (sub_Mo I (Or.inr ⟨j, hj, rfl⟩)) (neg_mem ?_)
        exact Mo_mono I (Set.union_subset_union_right _ (Set.image_mono (lt_sub hj.le)))
          (ih j.1 hj _ (hc3 j))
  intro i
  rw [inv_id]
  exact neg_mem (key i.1 _ (hc3 i))
end Formalism.L2.SG.Pf.unitaryCongruence
