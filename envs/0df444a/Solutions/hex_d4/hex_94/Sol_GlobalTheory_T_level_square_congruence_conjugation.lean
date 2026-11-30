-- Prove2me | solution 1 for GlobalTheory.T.level_square_congruence_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:20:19.937878+00:00
-- url     : https://prove2.me/submissions/c0adbe7a-4694-404a-a493-b1ba3ee75aea

import Mathlib
import Definitions.hex_ea.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugation
import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_72.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugationStatement
import Theorems.hex_03.hex_b8.Thm_GlobalTheory_CompanionTheory_Jp_Twist_twist_gam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ w : Lˣ, (w : L) = algebraMap O L ϖ → ∀ γ ∈ Gam2 (n := n) ϖ,
      ∃ j' : GL (Ix n) O, inL γ * tauM w = tauM w * inL j' ∧ resK j' = 1 := by
  first | exact @GlobalTheory.CompanionTheory.Jp.Twist.twist_gam | exact GlobalTheory.CompanionTheory.Jp.Twist.twist_gam | (intros; apply GlobalTheory.CompanionTheory.Jp.Twist.twist_gam <;> assumption)
end _root_.GlobalTheory.T
