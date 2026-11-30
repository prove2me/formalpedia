-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.kernel_sum_of_class_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:00:38.501945+00:00
-- url     : https://prove2.me/submissions/0f641326-ad8a-45da-942e-c431643520b1

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Theorems.hex_1e.hex_50.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ksum_entry
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}
variable (X)
variable {X}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Y : Pend X) (h4 : ArchimedeanSignatureMatching D X Y) {j : ℕ} (hj : j < X.mm) :
    ∃ cK : Y.Kc, cK ∈ Y.Oc ∧ ∃ (Cl Yb : Type) (_ : Fintype Cl) (_ : Fintype Yb) (wt : Cl → ℕ) (La : Cl → Yb → X.Lt j),
      KSum Y j cK Cl Yb wt La := by
  rcases Nat.lt_or_ge (j + 1) X.mm with h | h
  · obtain ⟨cK, hcK, _, h4'⟩ := h4.1 j h
    exact ⟨cK, hcK, _, _, inferInstance, inferInstance, _, _, ksum_entry Y hj.le h4'⟩
  · obtain ⟨cK, hcK, _, Cl, Yb, iC, iY, wt, La, h1, h2, h3, _⟩ := h4.2 j (by omega)
    exact ⟨cK, hcK, Cl, Yb, iC, iY, wt, La, h1, h2, h3⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
