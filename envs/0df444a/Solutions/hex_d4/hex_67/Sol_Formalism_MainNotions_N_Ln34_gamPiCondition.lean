-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.gamPiCondition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:30:24.282815+00:00
-- url     : https://prove2.me/submissions/e1fe277f-5539-44fe-9b86-668e4afa50d8

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_4e.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GamPiPf
import Theorems.hex_68.hex_f7.Thm_Formalism_MainNotions_N_Ln34_gampi_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution : GamPiStep := by
  intro D HW F Cm CA CB CK hA l _ hl K LL hG π' E hp9 T hcrys
  have hT1 := hA.1 l K 1 LL hG
  have hP9 := hT1.2.2.2.2.2.2.2.2.1
  have hs1 : ((HW l).W K 1 LL hG).s = 1 := (HW l).W_s K 1 LL hG
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hp2 : ((D.loc l).PD K).p ≠ 2 := by rw [hp]; exact hl
  obtain ⟨-, ⟨π₁, E₁, hr₁, hm₁⟩, -⟩ := hP9 T hcrys hs1 hp2
  obtain ⟨w₁, hw₁⟩ := hr₁.2.2.1
  obtain ⟨w, hw⟩ := hp9.2.2.1
  have hgam : ((HW l).W K 1 LL hG).gamK = ((HW l).W K 1 LL hG).gam :=
    ((HW l).W K 1 LL hG).gamK_eq_one hs1 hp2
  refine gampi_local _ T π' π₁ ((w₁ * w⁻¹ : (LetA _ _)ˣ) : LetA _ _) ?_ ?_
  · rw [hw₁, hw, hp, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  · intro x hx
    obtain ⟨x', hx', h⟩ := hm₁.2 x hx
    exact ⟨x', hx', by rw [hgam]; exact h⟩
end Formalism.MainNotions.N.Ln34
