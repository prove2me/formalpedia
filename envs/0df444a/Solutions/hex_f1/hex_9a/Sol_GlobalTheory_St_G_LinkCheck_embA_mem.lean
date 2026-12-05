-- Prove2me | solution 1 for GlobalTheory.St.G.LinkCheck.embA_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:19:20.397169+00:00
-- url     : https://prove2.me/submissions/e17ad7c6-95bd-4927-936b-d4cc27e4349e

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
import Theorems.hex_0c.hex_ad.Thm_GlobalTheory_St_G_LinkCheck_embA_rat
import Theorems.hex_21.hex_e3.Thm_GlobalTheory_St_G_LinkCheck_mem_Mq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.UG NumberField IsDedekindDomain Matrix Formalism.L2.SG.HidaSetting Formalism.L2.SG.ColDict
open Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.LinkCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
  (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] Ad D.host.F)
theorem solution (hι : GlobalTheory.St.IsAdeleIso X ιA) (x : Fin (D.R.N 0) → D.host.E) (hx : x ∈ Mq wt) :
    embA X wt ιA (fun j => inclE (F := D.host.F) (Ad D.host.F) (x j)) ∈ X.B.I.Lf := by
  rw [embA_rat X wt ιA hι]
  have hL : X.crd (∑ j, x j • qFr wt j) ∈ X.B.I.L := by
    rw [X.L_eq]
    simp only [HidaSetting.crd, crdOf, RingEquiv.apply_symm_apply, Module.Basis.sum_repr]
    exact (mem_Mq wt x).1 hx
  exact Submodule.subset_span ⟨⟨_, hL⟩, rfl⟩
