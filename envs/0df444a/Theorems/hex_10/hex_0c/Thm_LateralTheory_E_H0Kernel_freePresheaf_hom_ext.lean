-- Prove2me | Theorems.hex_10.hex_0c.Thm_LateralTheory_E_H0Kernel_freePresheaf_hom_ext
-- name    : LateralTheory.E.H0Kernel.freePresheaf_hom_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:19:39.749036+00:00
-- url     : https://prove2.me/theorems/100c6eb0-0423-5a8c-b21c-488fb0a2f969
-- title:
--   H0 Kernel: free Presheaf hom ext
-- statement:
--   The H0 Kernel construction uses the free Presheaf hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L79-L86

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
variable {R}

theorem LateralTheory.E.H0Kernel.freePresheaf_hom_ext {U : S} {F : Sᵒᵖ ⥤ ModuleCat.{1} R} (f g : (FP R).obj U ⟶ F)
    (h : f.app (op U) (gen (𝟙 U)) = g.app (op U) (gen (𝟙 U))) : f = g := by sorry
