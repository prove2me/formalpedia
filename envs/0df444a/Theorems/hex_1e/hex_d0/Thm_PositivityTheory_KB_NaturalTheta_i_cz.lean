-- Prove2me | Theorems.hex_1e.hex_d0.Thm_PositivityTheory_KB_NaturalTheta_i_cz
-- name    : PositivityTheory.KB.NaturalTheta.i_cz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:32.757128+00:00
-- url     : https://prove2.me/theorems/1ed0019c-d58d-5cdb-9aa4-9f54b7d5eb85
-- title:
--   Natural Theta: i cz
-- statement:
--   The Natural Theta construction uses the i cz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ICyclesInjective.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CycleBoundaryInjectivity/ICyclesInjective.lean#L50-L57

import Definitions.hex_a8.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_Chains
import Definitions.hex_0d.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CycleBoundaryInjectivity_ICyclesInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory groupHomology UpperTheory.V.KL Finsupp
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.NaturalTheta
variable (G : Type) [Group G]
variable (k : ℕ)

theorem PositivityTheory.KB.NaturalTheta.i_cz (x : LinearMap.ker (Dz G k)) :
    (iCycles (Rep.trivial ℤ G ℤ) (k + 1)).hom (cz G k x) = x.1 := by sorry
