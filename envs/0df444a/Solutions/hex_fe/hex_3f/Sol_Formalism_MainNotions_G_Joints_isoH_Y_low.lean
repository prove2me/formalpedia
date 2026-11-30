-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoH_Y_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:57:04.621685+00:00
-- url     : https://prove2.me/submissions/533b7c5a-8e75-4e02-8e5c-9d14200fab1a

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_56.hex_29.Thm_Formalism_MainNotions_G_Joints_E_weight
import Theorems.hex_7f.hex_25.Thm_Formalism_MainNotions_G_Joints_htW_root_gt
import Theorems.hex_26.hex_dd.Thm_Formalism_MainNotions_G_Joints_isoH_wt_apply
import Theorems.hex_61.hex_98.Thm_Formalism_MainNotions_G_Joints_isoH_low_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v)
    (c d : Fin n) (hcd : d ≤ c) : ∀ y ∈ isoH_Y E lam v, E c d y ∈ isoH_Y E lam v := by
  intro y hy
  unfold isoH_Y at hy ⊢
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases hcd.lt_or_eq with hlt | heq
    · refine Submodule.mem_sup_right ?_
      exact Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (htW_root_gt lam c d hlt) (E_weight E h c d lam v hv.2.1))
    · subst heq
      refine Submodule.mem_sup_left ?_
      rw [isoH_wt_apply E lam v hv.2.1 d]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · refine Submodule.mem_sup_right ?_
    have hle : (⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu) ≤
        Submodule.comap (E c d) (⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu) :=
      iSup_le fun mu => iSup_le fun hmu => fun x hx => isoH_low_wt E h lam c d hcd mu hmu x hx
    exact hle hy2
end Formalism.MainNotions.G.Joints
