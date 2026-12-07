-- Prove2me | solution 1 for GlobalTheory.T.constant_term_smooth_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:15:56.876863+00:00
-- url     : https://prove2.me/submissions/f7d7d51b-df2b-4c51-8f2a-bf410d91b4ae

import Mathlib
import Definitions.hex_91.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSmoothParabolic
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_50.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSmoothParabolicStatement
import Theorems.hex_bb.hex_7b.Thm_GlobalTheory_ConstTermSmooth_isSm_of_isConstTermOn
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (C : Matrix (Fin n) (Fin r) E) (d : Fin r → ℕ), IsIsoCols σ J C → ∀ (H K : Subgroup (GAd σ J)) (φ c : GAd σ J → ℂ), ratPts σ J ⊓ parFlag σ J C d ≤ H → IsAutOn σ J H K φ → IsConstTermOn σ J (unipFlag σ J C d) φ c → IsSm σ J c := by
  first | exact @GlobalTheory.ConstTermSmooth.isSm_of_isConstTermOn | exact GlobalTheory.ConstTermSmooth.isSm_of_isConstTermOn | (intros; apply GlobalTheory.ConstTermSmooth.isSm_of_isConstTermOn <;> assumption)
end _root_.GlobalTheory.T
