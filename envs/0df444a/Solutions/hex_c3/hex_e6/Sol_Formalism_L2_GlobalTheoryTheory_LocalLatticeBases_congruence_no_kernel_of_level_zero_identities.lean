-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.congruence_no_kernel_of_level_zero_identities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:56.626187+00:00
-- url     : https://prove2.me/submissions/05d00ceb-8f12-47ac-9948-e4bd627555f5

import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_3f.hex_fc.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfLevelZeroIdentities
import Theorems.hex_5c.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_hecke_ramified_zero_of_identities
import Theorems.hex_67.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_congruence_no_kernel_family_minimal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
variable (D : D7) (u : D.what₂.Word)
variable {D u}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution
    (h : ∀ (D : D7) (u : D.what₂.Word), FormsCompatible D u → HidaSetting D u → admS D u →
      HeckeIntegralLevelZero D u ∧ DiamondCommutesLevelZero D u ∧ TraceDiamondInvariantLevelZero D u ∧ DUFormulaLevelZero D u ∧ SecondBranchInclusionLength D u) : CongruenceLatticeLengthBoundFamily :=
  congruence_no_kernel_family_minimal fun D u hT hS hA => by
    obtain ⟨h4, hc, ht, h6, hB⟩ := h D u hT hS hA
    obtain ⟨Tf, -⟩ := hT
    exact ⟨h4, hecke_ramified_zero_of_identities Tf (by have := hS.1; omega) hc ht h6, hB⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
