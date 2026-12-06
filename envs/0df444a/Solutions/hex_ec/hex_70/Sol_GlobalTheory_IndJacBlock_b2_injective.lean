-- Prove2me | solution 1 for GlobalTheory.IndJacBlock.b2_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:33:17.90318+00:00
-- url     : https://prove2.me/submissions/0cf8fb5f-7605-443a-b11a-85bb5c7a7ded

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockCharactersDistinct
import Theorems.hex_c9.hex_6f.Thm_GlobalTheory_IndJacBlock_b2_ne
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndJacBlock
theorem _root_.solution {n d : ℕ} (h : 2 * n ≠ d) {i j : Fin 2} (hij : i ≠ j) :
    (b2 n d i : ℝ) ≠ (b2 n d j : ℝ) := by
  rw [Ne, Nat.cast_inj]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact b2_ne h
  · exact fun e => b2_ne h e.symm
  · exact absurd rfl hij
end GlobalTheory.IndJacBlock
