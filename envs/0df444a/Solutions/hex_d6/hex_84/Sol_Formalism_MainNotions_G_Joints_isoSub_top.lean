-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoSub_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:22:48.993534+00:00
-- url     : https://prove2.me/submissions/ce27d6f3-637d-4468-9951-72160c1e61f3

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_e3.hex_a8.Thm_Formalism_MainNotions_G_Joints_exists_hwv
import Theorems.hex_bf.hex_c5.Thm_Formalism_MainNotions_G_Joints_mem_genSub_self
import Theorems.hex_07.hex_61.Thm_Formalism_MainNotions_G_Joints_isoSub_stab
import Theorems.hex_1d.hex_14.Thm_Formalism_MainNotions_G_Joints_genSub_le_isoSub
import Theorems.hex_c0.hex_e2.Thm_Formalism_MainNotions_G_Joints_Stab_iSup
import Theorems.hex_a4.hex_79.Thm_Formalism_MainNotions_G_Joints_Stab_inf
import Theorems.hex_64.hex_a5.Thm_Formalism_MainNotions_G_Joints_cr_of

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
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) (hE : IsGLRep E) : (⨆ mu, isoSub E mu) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨P, hfd, hxP, hP⟩ := hE.2.1 x
  have := hfd
  have hWst : Stab E (P ⊓ ⨆ mu, isoSub E mu) := Stab_inf E _ _ hP (Stab_iSup E _ fun mu => isoSub_stab E mu)
  obtain ⟨W', hW'P, hW', hdis, hsup⟩ := cr_of E D h2 hE P hP _ inf_le_left hWst
  by_cases hbot : W' = ⊥
  · rw [hbot, sup_bot_eq] at hsup
    rw [← hsup] at hxP
    exact hxP.2
  · exfalso
    have : FiniteDimensional K W' := Submodule.finiteDimensional_of_le hW'P
    obtain ⟨mu, v, hvW, hv⟩ := exists_hwv E hE.1 hE.2.2 W' hW' hbot
    have h1 : v ∈ (P ⊓ ⨆ mu, isoSub E mu) ⊓ W' :=
      ⟨⟨hW'P hvW, Submodule.mem_iSup_of_mem mu (genSub_le_isoSub E mu v hv (mem_genSub_self E v))⟩, hvW⟩
    rw [hdis] at h1
    exact hv.1 ((Submodule.mem_bot K).1 h1)
end Formalism.MainNotions.G.Joints
