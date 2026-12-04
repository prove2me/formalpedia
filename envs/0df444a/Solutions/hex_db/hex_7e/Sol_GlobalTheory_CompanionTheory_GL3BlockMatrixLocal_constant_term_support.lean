-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL3BlockMatrixLocal.constant_term_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:40:25.779934+00:00
-- url     : https://prove2.me/submissions/a693fa13-19b3-4cf0-bd4f-52a556b88c85

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariant
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelBlockLevelsSplitPlace
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_79.hex_d1.Thm_GlobalTheory_BCT_CtLevel_exists_ne_zero_of_hint_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL3BlockMatrixLocal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.GL3BlockMatrixLocal
theorem _root_.solution {a b n : ℕ} (h : a + b = n) (w : Pl E) (f : GLw n w → ℂ) (x y : GLw n w)
    (m : GLw a w × GLw b w) (hm : phi3 h w f x y m ≠ 0) :
    ∃ X, blk h w m X ∈ ({x} : Set (GLw n w)) * tsupport f * {y⁻¹} := by
  obtain ⟨X, hX⟩ := CtLevel.exists_ne_zero_of_hint_ne_zero _ _ (right_ne_zero_of_mul hm)
  refine ⟨Multiplicative.toAdd X, ?_⟩
  have e : blk h w m (Multiplicative.toAdd X) =
      x * (x⁻¹ * blk h w m (Multiplicative.toAdd X) * y) * y⁻¹ := by group
  rw [e]
  exact Set.mul_mem_mul (Set.mul_mem_mul rfl (subset_tsupport _ hX)) rfl
end GlobalTheory.CompanionTheory.GL3BlockMatrixLocal
