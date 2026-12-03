-- Prove2me | Theorems.hex_1d.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_identity_bfc0bb058e39
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_identity_bfc0bb058e39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:42:28.572711+00:00
-- url     : https://prove2.me/theorems/1da20429-4cae-5c03-aab9-9db360b8866e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi identity bfc0bb058e39: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi identity bfc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi identity bfc0bb058e39 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi identity bfc0bb058e39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L220-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L220-L396

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_identity_bfc0bb058e39 (h₁ : LeviLogFlat.Statement) (h₂ : LeviHolPerturb.Statement)
    (h₃ : LeviCompHol.Statement) (h₄ : LeviFSInvariant.Statement) (hsm : IsSmoothHerm A)
    (hgen : KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v)
    (he : ∀ c k, (e c k : ℤ) = d c k + m * A.a k) (hG : ∀ c j, IsMultiHomog (G c j) (e c))
    (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hF : ∀ p ∈ F, IsMultiHomog p.1 p.2 ∧ p.1 ∈ mCoordIdeal y)
    (hFspan : mCoordIdeal y ≤ Ideal.span ((fun p => p.1) '' (F : Set (MRing ι × (K → ℕ)))))
    {z w : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v)))
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) :
    leviForm (fun z' : (Σ k, addIdx ι N k) → ℂ =>
        Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) / 2 - Real.log (Sf d G A m F (basePart₂ z')) / 2) z w =
      (m : ℝ) * leviForm (fun x => Real.log (A.h x)) (basePart₂ z) (basePart₂ w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«levi_identity» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_identity_bfc0bb058e39
