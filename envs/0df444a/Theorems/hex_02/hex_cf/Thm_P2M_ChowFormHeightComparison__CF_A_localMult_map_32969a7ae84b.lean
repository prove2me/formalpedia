-- Prove2me | Theorems.hex_02.hex_cf.Thm_P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b
-- name    : P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:54:53.632285+00:00
-- url     : https://prove2.me/theorems/02cf688d-c2d0-5ceb-b486-e93aa6ece400
-- title:
--   P2 M Chow Form Height Comparison  CF A local Mult map 32969a7ae84b: P2 M Chow Form Height Comparison  CF A local Mult map 32969a7ae84b
-- statement:
--   The P2 M Chow Form Height Comparison  CF A local Mult map 32969a7ae84b construction uses the P2 M Chow Form Height Comparison  CF A local Mult map 32969a7ae84b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L175-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean#L175-L230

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
variable {k : Fin m}

theorem P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b {S L : Type} [CommRing S] [CommRing L] (φ : S →+* L) (W' : Ideal L) [W'.IsPrime] (J : Ideal S)
    (hs : ∀ b, ∃ a s, φ s ∉ W' ∧ b * φ s = φ a) (hJ : RingHom.ker φ ≤ J) :
    localMult (J.map φ) W' = localMult J (W'.comap φ) := by sorry

alias «ChowFormHeightComparison₂».«CF».«A».«localMult_map» := P2M_ChowFormHeightComparison__CF_A_localMult_map_32969a7ae84b
