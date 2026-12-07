-- Prove2me | solution 1 for GlobalTheory.T.compact_height_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:47:28.787432+00:00
-- url     : https://prove2.me/submissions/da09ae26-5ad2-47ca-adfe-88da17fde3a0

import Mathlib
import Definitions.hex_a6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBound
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBoundStatement
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_CompanionTheory_RedCov_Simple_exists_one_le_mul_hgt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (D : Set (GAd σ J)), IsCompact D → ∃ P : ℝ, 0 < P ∧ ∀ g ∈ D, ∀ v : Fin n → E, v ≠ 0 → 1 ≤ P * hgt σ J g v := by
  first | exact @GlobalTheory.CompanionTheory.RedCov.Simple.exists_one_le_mul_hgt | exact GlobalTheory.CompanionTheory.RedCov.Simple.exists_one_le_mul_hgt | (intros; apply GlobalTheory.CompanionTheory.RedCov.Simple.exists_one_le_mul_hgt <;> assumption)
end _root_.GlobalTheory.T
