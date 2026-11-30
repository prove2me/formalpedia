-- Prove2me | Theorems.hex_2a.hex_e0.Thm_GlobalTheory_FiniteKilled_exists_alg
-- name    : GlobalTheory.FiniteKilled.exists_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:57.40915+00:00
-- url     : https://prove2.me/theorems/2ae0338d-2ecc-4b02-8b80-2824f16553ba
-- title:
--   Finite Killed: exists alg
-- statement:
--   The Finite Killed construction uses the exists alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L71-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean#L71-L161

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} {jU : Spec A ⟶ S'} {Z : Over S'}
  {jW : Spec B ⟶ Z.left} {φ : A ⟶ B}

theorem GlobalTheory.FiniteKilled.exists_alg [Algebra A B] (hφ : φ = CommRingCat.ofHom (algebraMap A B))
    (hc : Spec.map φ ≫ jU = jW ≫ Z.hom) [IsOpenImmersion jW] {G : Over S'} [GrpObj G] (i : Z ⟶ G) [Mono i]
    (hone : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R), ∃ z : tst jU χ ⟶ Z, z ≫ i = 1)
    (hmul : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R) (a b : tst jU χ ⟶ Z), ∃ c : tst jU χ ⟶ Z,
      c ≫ i = (a ≫ i) * (b ≫ i))
    (hfac : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R) (z : tst jU χ ⟶ Z), ∃ (ψ : B ⟶ R) (h : φ ≫ ψ = χ),
      z = pt hc ψ h) :
    ∃ (ε : B →ₐ[A] A) (Δ : B →ₐ[A] B ⊗[A] B),
      (Algebra.TensorProduct.lift ((Algebra.ofId A B).comp ε) (AlgHom.id A B)
        (fun _ _ => Commute.all _ _)).comp Δ = AlgHom.id A B ∧
      (Algebra.TensorProduct.lift (AlgHom.id A B) ((Algebra.ofId A B).comp ε)
        (fun _ _ => Commute.all _ _)).comp Δ = AlgHom.id A B ∧
      ∀ n (h : φ ≫ CommRingCat.ofHom (powAlg ε Δ n).toRingHom = φ),
        pt hc (CommRingCat.ofHom (powAlg ε Δ n).toRingHom) h ≫ i =
          (pt hc (𝟙 B) (Category.comp_id φ) ≫ i) ^ n := by sorry
