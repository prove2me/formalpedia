-- Prove2me | Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
-- name    : P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:49:45.616334+00:00
-- url     : https://prove2.me/theorems/3a7100a9-8e67-4e9c-ae21-45a3cea0f4a5
-- title:
--   P2 M Chow Form Height Comparison  CF A mem pr homog b150ce438c0c: P2 M Chow Form Height Comparison  CF A mem pr homog b150ce438c0c
-- statement:
--   The P2 M Chow Form Height Comparison  CF A mem pr homog b150ce438c0c construction uses the P2 M Chow Form Height Comparison  CF A mem pr homog b150ce438c0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L52-L59

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}

theorem P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c {q : Ideal A} {d : ℕ} {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) :
    g ∈ pr c t q ↔ eval₂Hom c t g ∈ q := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«mem_pr_homog» := P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
