-- Prove2me | solution 1 for GlobalTheory.T.kaehler_affineOpen_finite_projective_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:27:28.305167+00:00
-- url     : https://prove2.me/submissions/2cb4362e-5c45-436f-9efe-681d197ced08

import Mathlib
import Definitions.hex_1f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRank
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRankStatement
import Theorems.hex_3f.hex_94.Thm_GlobalTheory_CechPer_kaehler_sec_finite_projective_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) (g : ℕ), SmoothOfRelativeDimension g A.hom → ∀ U : A.left.affineOpens, Module.Finite (Sec (str A) U.1) Ω[Sec (str A) U.1⁄ℂ] ∧ Module.Projective (Sec (str A) U.1) Ω[Sec (str A) U.1⁄ℂ] ∧ ∀ p : PrimeSpectrum (Sec (str A) U.1), Module.rankAtStalk Ω[Sec (str A) U.1⁄ℂ] p = g := by
  first | exact @GlobalTheory.CechPer.kaehler_sec_finite_projective_rank | exact GlobalTheory.CechPer.kaehler_sec_finite_projective_rank | (intros; apply GlobalTheory.CechPer.kaehler_sec_finite_projective_rank <;> assumption)
end _root_.GlobalTheory.T
