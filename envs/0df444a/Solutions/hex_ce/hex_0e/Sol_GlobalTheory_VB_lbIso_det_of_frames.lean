-- Prove2me | solution 1 for GlobalTheory.VB.lbIso_det_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:22:16.869751+00:00
-- url     : https://prove2.me/submissions/0ce41399-3177-4aa2-9cf2-73e28a85ed0d

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
variable {r : ℕ}
namespace GlobalTheory.VB
theorem _root_.solution {L : LB X} (hL : L.IsLB) (e : ∀ i, Fin r → Γ(F, L.U i))
    (he : ∀ i, IsFrame (e i))
    (hg : ∀ i j, L.g i j = (he i).detUnit (he j) inf_le_left inf_le_right) :
    IsVB F r ∧ LBIso L (det F r) := by
  have hVB : IsVB F r := fun x => by
    have hx : x ∈ (⨆ i, L.U i) := by rw [hL.1]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨L.U i, e i, hi, he i⟩
  refine ⟨hVB, CechPic.iso_of_chart hVB.isLB_det ⟨fun i => ⟨L.U i, e i, he i⟩, ?_, ?_⟩⟩
  · intro i
    exact fun x hx => hx
  · intro y i j _ _
    rw [hg i j]
    rfl
end GlobalTheory.VB
