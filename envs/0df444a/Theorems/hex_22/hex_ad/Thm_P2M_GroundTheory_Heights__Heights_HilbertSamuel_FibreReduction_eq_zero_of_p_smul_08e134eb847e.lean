-- Prove2me | Theorems.hex_22.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_eq_zero_of_p_smul_08e134eb847e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_eq_zero_of_p_smul_08e134eb847e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:33.671141+00:00
-- url     : https://prove2.me/theorems/22ade457-0ec0-5870-9d80-83ee433fb05b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction eq zero of p smul 08e134eb847e: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction eq zero of p smul 08e134eb847e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction eq zero of p smul 08e134eb847e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction eq zero of p smul 08e134eb847e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L347-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L347-L371

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
variable (y)
variable (p)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_eq_zero_of_p_smul_08e134eb847e (hP : (mCoordIdeal y).IsPrime) (hH : IsHorizontal (mCoordIdeal y)) (hp : p ≠ 0)
    (I : ∀ k, Finset (ι k)) (x : LocalizedModule (KH.cellMon ℤ I) (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ))
    (h : (p : ℤ) • x = 0) : x = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«eq_zero_of_p_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_eq_zero_of_p_smul_08e134eb847e
