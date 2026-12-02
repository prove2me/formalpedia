-- Prove2me | Theorems.hex_2a.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_factor_est_93eb7cf73e42
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_factor_est_93eb7cf73e42
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:19.994801+00:00
-- url     : https://prove2.me/theorems/2ab060a2-9018-57e9-ab7e-add556aa2efc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel factor est 93eb7cf73e42: P2 M Ground Theory Heights  Heights Hilbert Samuel factor est 93eb7cf73e42
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel factor est 93eb7cf73e42 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel factor est 93eb7cf73e42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L142-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L142-L261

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
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_factor_est_93eb7cf73e42 [DecidableEq K] {J₂ q : Ideal (MRing ι)} {N d : ℕ} (hN : 0 < N) (hq : q.IsPrime)
    (hqm : IsMultiHomogIdeal q) (hNq : (N : MRing ι) ∈ q) (hJq : J₂ ≤ q)
    (hdim : ∀ W : Ideal (MRing ι), W.IsPrime → J₂ ≤ W → IsRelevant W →
      ringKrullDim (MRing ι ⧸ W) ≤ ((d + Fintype.card K : ℕ) : WithBot ℕ∞))
    (s c : K → ℕ) :
    ∃ (a₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : K → ℕ, (∀ k, a₀ ≤ a k) →
      |lg q (a + s - c) - (if q ∈ topComps J₂ d then appr (Real.log (charOf q)) d q a else 0)| ≤
        C * d * ((tdeg a : ℝ) + 1) ^ (d - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«factor_est» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_factor_est_93eb7cf73e42
