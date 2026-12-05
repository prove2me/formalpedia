-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.ArtinRees.sat_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:46.91971+00:00
-- url     : https://prove2.me/submissions/d9504e8a-e24c-4e31-8ac4-04d588b0af92

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_0c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobject

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ArtinRees
variable {X : Scheme.{0}} {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
namespace GlobalTheory.CompanionTheory.GE.ArtinRees
theorem _root_.solution (F : X.Modules) {V : X.Opens} (f : Γ(X, V)) (P : Submodule Γ(X, V) Γ(F, V))
    (y₁ y₂ : Γ(F, X.basicOpen f))
    (h₁ : ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • y₁)
    (h₂ : ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • y₂) :
    ∃ (e : ℕ) (y' : Γ(F, V)), y' ∈ P ∧
      resF F (X.basicOpen_le f) y' = resO (X.basicOpen_le f) f ^ e • (y₁ + y₂) := by
  obtain ⟨e₁, z₁, hz₁, hr₁⟩ := h₁
  obtain ⟨e₂, z₂, hz₂, hr₂⟩ := h₂
  refine ⟨e₁ + e₂, f ^ e₂ • z₁ + f ^ e₁ • z₂, add_mem (P.smul_mem _ hz₁) (P.smul_mem _ hz₂), ?_⟩
  rw [map_add, resF_smul, resF_smul, hr₁, hr₂, smul_smul, smul_smul, smul_add, map_pow, map_pow,
    pow_add, mul_comm (resO (X.basicOpen_le f) f ^ e₂)]
end GlobalTheory.CompanionTheory.GE.ArtinRees
