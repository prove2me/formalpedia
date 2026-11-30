-- Prove2me | Theorems.hex_1c.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_frame_at
-- name    : GlobalTheory.CompanionTheory.Ar.LieVB.frame_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:06:24.593975+00:00
-- url     : https://prove2.me/theorems/1c500456-0fc8-5334-9223-467ab54d9128
-- title:
--   Lie VB: frame at
-- statement:
--   The Lie VB construction uses the frame at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L395-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L395-L441

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {Ω : Type} [Field Ω]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B} {ε : B →+* Ω}

theorem GlobalTheory.CompanionTheory.Ar.LieVB.frame_at (hs : SmoothOfRelativeDimension g G.hom) (M : LieModel G ξ E) (p : Cpt ξ) :
    ∃ U : X.Opens, p.1 ∈ U ∧ ∃ Bs : Module.Basis (Fin g) Ω E, ∀ q : Cpt ξ, q.1 ∈ U →
      M.lat q = Submodule.span (regAt ξ q) (Set.range Bs) := by sorry
