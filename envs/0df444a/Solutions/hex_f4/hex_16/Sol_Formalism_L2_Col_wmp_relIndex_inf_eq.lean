-- Prove2me | solution 1 for Formalism.L2.Col.wmp_relIndex_inf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:35:43.832157+00:00
-- url     : https://prove2.me/submissions/e5c5b0c1-0620-467e-989e-153598981b7f

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Theorems.hex_6e.hex_3f.Thm_Formalism_L2_Col_wmp_relIndex_dual
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N N₁ : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (hN₁ : Submodule.IsLattice E N₁) (hu : IsUnimodular (hStd E n) N) (hu₁ : IsUnimodular (hStd E n) N₁)
    (hB : Submodule.IsLattice E (N ⊓ N₁)) :
    (N ⊓ N₁).toAddSubgroup.relIndex N.toAddSubgroup = (N ⊓ N₁).toAddSubgroup.relIndex N₁.toAddSubgroup := by
  have key : ∀ M : Submodule (𝓞 E) (Sp E n), Submodule.IsLattice E M → IsUnimodular (hStd E n) M → N ⊓ N₁ ≤ M →
      (N ⊓ N₁).toAddSubgroup.relIndex (dual (hStd E n) (N ⊓ N₁)).toAddSubgroup =
        ((N ⊓ N₁).toAddSubgroup.relIndex M.toAddSubgroup) ^ 2 := by
    intro M hM huM hBM
    have hMD : M ≤ dual (hStd E n) (N ⊓ N₁) := by
      have := dual_anti hBM
      rwa [huM] at this
    rw [← AddSubgroup.relIndex_mul_relIndex _ M.toAddSubgroup _ hBM hMD, sq]
    congr 1
    have e := wmp_relIndex_dual hBM hM.fg hB.span_eq_top
    rw [huM] at e
    exact e
  have e1 := key N hN hu inf_le_left
  have e2 := key N₁ hN₁ hu₁ inf_le_right
  rw [e1] at e2
  exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) e2
end Formalism.L2.Col
