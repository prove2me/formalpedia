-- Prove2me | Theorems.hex_33.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_tan_iff
-- name    : GlobalTheory.CompanionTheory.Ar.LieVB.tan_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:06:53.773124+00:00
-- url     : https://prove2.me/theorems/338beb0a-aa36-4232-ac25-30e7d5db9594
-- title:
--   Lie VB: tan iff
-- statement:
--   The Lie VB construction uses the tan iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L316-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L316-L333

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
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}

theorem GlobalTheory.CompanionTheory.Ar.LieVB.tan_iff (φ : T →+* T') {x' : Spec (CommRingCat.of T') ⟶ X}
    (hφ : Spec.map (CommRingCat.ofHom φ) ≫ x = x') (hc : IsChart J J₀) (hd : IsCoord d w)
    (hε : IsUnitIn J x ε) (y : Fin g → T') (v₀ : LieEx.ob x' T' ⟶ G) (hv₀ : Co A J (φ.comp ε) w v₀ y) :
    (∃ v : epsAt x ⟶ G, IsTanAt G x v ∧ v₀.left = Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ v.left) ↔
      ∀ i, y i ∈ φ.range := by sorry
