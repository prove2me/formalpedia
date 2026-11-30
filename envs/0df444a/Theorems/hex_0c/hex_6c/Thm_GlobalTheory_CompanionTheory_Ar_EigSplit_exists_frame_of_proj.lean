-- Prove2me | Theorems.hex_0c.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_exists_frame_of_proj
-- name    : GlobalTheory.CompanionTheory.Ar.EigSplit.exists_frame_of_proj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:34:36.176887+00:00
-- url     : https://prove2.me/theorems/0c6c7d0a-ef57-46c4-9e5a-1f4e6fe56984
-- title:
--   Eig Split: exists frame of proj
-- statement:
--   The Eig Split construction uses the exists frame of proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenVectorBundle.lean#L19-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeEigenVectorBundle.lean#L19-L110

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.EigSplit.exists_frame_of_proj (R : Subring Ω) [IsLocalRing R] (M : Submodule R E) {g : ℕ} (b : Fin g → E)
    (hb : LinearIndependent Ω b) (hspan : Submodule.span Ω (Set.range b) = ⊤)
    (hM : M = Submodule.span R (Set.range b)) (e : E →ₗ[Ω] E) (he : e ∘ₗ e = e) (hMe : ∀ v ∈ M, e v ∈ M) :
    ∃ (r r' : ℕ) (f : Fin r → E) (f' : Fin r' → E),
      LinearIndependent Ω (Sum.elim f f') ∧ Submodule.span Ω (Set.range (Sum.elim f f')) = ⊤ ∧
      Submodule.span R (Set.range (Sum.elim f f')) = M ∧ (∀ i, e (f i) = f i) ∧ (∀ i, e (f' i) = 0) := by sorry
