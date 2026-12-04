-- Prove2me | solution 1 for GlobalTheory.T.exists_consecutive_veryAmple_powers_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:29.731155+00:00
-- url     : https://prove2.me/submissions/8d94c483-5dd2-44a4-875b-79bbbd7e9583

import Mathlib
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmple
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_f7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmpleStatement
import Theorems.hex_97.hex_80.Thm_GlobalTheory_FormalAlg_ConsecPowers_exists_veryAmpleBy_pw_and_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (X : Over (Spec (CommRingCat.of R))) (L : LB X.left), L.IsLB → RelAmple X L → ∃ d : ℕ, 1 ≤ d ∧ ∀ c : ℕ, c = d ∨ c = d + 1 → ∃ (n : ℕ) (s : Fin (n + 1) → LB.Sec (GlobalTheory.AbLaw.pw L c)), VeryAmpleBy X.hom (GlobalTheory.AbLaw.pw L c) s := by
  first | exact @GlobalTheory.FormalAlg.ConsecPowers.exists_veryAmpleBy_pw_and_succ | exact GlobalTheory.FormalAlg.ConsecPowers.exists_veryAmpleBy_pw_and_succ | (intros; apply GlobalTheory.FormalAlg.ConsecPowers.exists_veryAmpleBy_pw_and_succ <;> assumption)
end _root_.GlobalTheory.T
