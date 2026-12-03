-- Prove2me | Theorems.hex_2d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_exists_isRep_25befb31c260
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_exists_isRep_25befb31c260
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:07:54.448211+00:00
-- url     : https://prove2.me/theorems/2db2a3ae-6fca-513d-b335-68b3954dc8cc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section exists is Rep 25befb31c260: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section exists is Rep 25befb31c260
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section exists is Rep 25befb31c260 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section exists is Rep 25befb31c260 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L211-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L211-L240

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_exists_isRep_25befb31c260 {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {a : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℤ (chartCell c).1) (MRing ι ⧸ idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (idealOver y ℤ)) (KH.cellMon ℤ (chartCell c).1) a) :
    ∃ s, IsRep y ℤ (KH.cellMon ℤ (chartCell c).1) x c s a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«exists_isRep» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_exists_isRep_25befb31c260
