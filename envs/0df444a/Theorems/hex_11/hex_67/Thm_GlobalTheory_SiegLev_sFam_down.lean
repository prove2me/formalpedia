-- Prove2me | Theorems.hex_11.hex_67.Thm_GlobalTheory_SiegLev_sFam_down
-- name    : GlobalTheory.SiegLev.sFam_down
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:25:52.536155+00:00
-- url     : https://prove2.me/theorems/1167ab6f-aea2-5e7a-be37-64bc3abaee5a
-- title:
--   Sieg Lev: s Fam down
-- statement:
--   The Sieg Lev construction uses the s Fam down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptySiegelFamilyOfDivisorLevelSamePrimes.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptySiegelFamilyOfDivisorLevelSamePrimes.lean#L16-L33

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtaleStatement
import Definitions.hex_6e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelLevelLoweringQuotientFamilyStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelQuotientFamilyLocalPointsEqOfObjectStatement
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelLoweringQuotientRepresentsReducedStatement
import Definitions.hex_44.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegLev

theorem GlobalTheory.SiegLev.sFam_down : ∀ h n N : ℕ, 3 ≤ n → Odd N → n ∣ N → (∃ a, N ∣ n ^ a) → Nonempty (SFam h N (zetaAway N)) →
    Nonempty (SFam h n (zetaAway n)) := by sorry
