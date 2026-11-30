-- Prove2me | Theorems.hex_43.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_dim_nat_70efe23e4c1c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_dim_nat_70efe23e4c1c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:11.909129+00:00
-- url     : https://prove2.me/theorems/43eaea72-29dc-5efc-bd62-ffd44620c1a3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists dim nat 70efe23e4c1c: P2 M Ground Theory Heights  Heights Hilbert Samuel exists dim nat 70efe23e4c1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists dim nat 70efe23e4c1c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists dim nat 70efe23e4c1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L65-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L65-L83

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_dim_nat_70efe23e4c1c [DecidableEq K] {q : Ideal (MRing ι)} (hq : q.IsPrime) (hqm : IsMultiHomogIdeal q)
    (hrel : IsRelevant q) {d : ℕ}
    (hd : ringKrullDim (MRing ι ⧸ q) ≤ ((d + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    ∃ d' ≤ d, ringKrullDim (MRing ι ⧸ q) = ((d' + Fintype.card K : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_dim_nat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_dim_nat_70efe23e4c1c
