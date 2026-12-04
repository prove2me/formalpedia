-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.DimShift.nonempty_iso_of_middle_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:04.955237+00:00
-- url     : https://prove2.me/submissions/1082d23a-d9b2-4fdc-bb57-6ed128d26975

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso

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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Hodge.DimShift
theorem _root_.solution {S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ)}
    (hS : S.ShortExact) (k : ℕ) (h₁ : IsZero (S.X₂.homology (k + 1)))
    (h₂ : IsZero (S.X₂.homology (k + 2))) :
    Nonempty (S.X₃.homology (k + 1) ≅ S.X₁.homology (k + 2)) := by
  have r : (ComplexShape.up ℕ).Rel (k + 1) (k + 2) := rfl
  haveI : Mono (hS.δ (k + 1) (k + 2) r) :=
    (hS.homology_exact₃ (k + 1) (k + 2) r).mono_g (h₁.eq_of_src _ _)
  haveI : Epi (hS.δ (k + 1) (k + 2) r) :=
    (hS.homology_exact₁ (k + 1) (k + 2) r).epi_f (h₂.eq_of_tgt _ _)
  haveI : IsIso (hS.δ (k + 1) (k + 2) r) := isIso_of_mono_of_epi _
  exact ⟨asIso (hS.δ (k + 1) (k + 2) r)⟩
end GlobalTheory.CompanionTheory.Hodge.DimShift
