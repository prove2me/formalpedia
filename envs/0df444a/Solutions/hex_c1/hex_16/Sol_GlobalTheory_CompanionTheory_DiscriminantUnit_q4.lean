-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiscriminantUnit.q4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:52.589688+00:00
-- url     : https://prove2.me/submissions/eb8a3b96-495a-49d7-a2be-3714bf880c94

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour
import Theorems.hex_6a.hex_83.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_fixed_isUnit
import Theorems.hex_05.hex_21.Thm_GlobalTheory_CompanionTheory_DiscriminantUnit_exists_split
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.CompanionTheory.DiscriminantUnit
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.Q4 := by
  intro F E _ _ _ _ _ σ d bs v S σS ϖ hH hϖ
  exact ⟨fun a ha hn => fixed_isUnit hH hϖ a ha hn, exists_split hH⟩
end GlobalTheory.CompanionTheory.DiscriminantUnit
