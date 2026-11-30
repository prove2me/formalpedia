-- Prove2me | Theorems.hex_0b.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_key_relation_04cb424ccdd8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_key_relation_04cb424ccdd8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:01.147413+00:00
-- url     : https://prove2.me/theorems/0b260bbd-ece9-567f-badc-c87f9ac93e96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form key relation 04cb424ccdd8: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form key relation 04cb424ccdd8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form key relation 04cb424ccdd8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form key relation 04cb424ccdd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L246-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L246-L285

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_key_relation_04cb424ccdd8 {D : ℕ} (y : (Σ k, ι k) → Ω) (w : Fin (D + 1) → Ω)
    (ℓq : Fin (D + 1) → MvPolynomial (Ix ((k : K) → ι k)) ℚ) (hℓ : ∀ j, (ℓq j).IsHomogeneous 1)
    (hℓx : ∀ j, aeval (segreCoords y) (ℓq j) = w j) {P : MvPolynomial (Ix ((k : K) → ι k)) ℚ} {m : ℕ}
    (hP : P.IsHomogeneous m) (p : Polynomial (coneRing ℚ w))
    (hp : Polynomial.aeval (coneMap ℚ (segreCoords y) P) p = 0) (g : ℕ → MvPolynomial (Fin (D + 1)) ℚ)
    (hg : ∀ k, coneMap ℚ w (g k) = (p.coeff k : Polynomial Ω)) (N : ℕ) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) :
    ∑ k ∈ Finset.range (p.natDegree + 1), (if m * k ≤ N then
      aeval (segreCoords z) P ^ k * aeval (fun j => aeval (segreCoords z) (ℓq j))
        (homogeneousComponent (N - m * k) (g k)) else 0) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«key_relation» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_key_relation_04cb424ccdd8
