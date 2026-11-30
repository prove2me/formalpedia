-- Prove2me | Theorems.hex_3d.hex_0d.Thm_GlobalTheory_AdmClasses_admissible_classes_props_of_flat_coefficient
-- name    : GlobalTheory.AdmClasses.admissible_classes_props_of_flat_coefficient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:33.881833+00:00
-- url     : https://prove2.me/theorems/3d0d6b2c-539d-5da9-b8de-c5f75469e5ab
-- title:
--   Adm Classes: admissible classes props of flat coefficient
-- statement:
--   The Adm Classes construction uses the admissible classes props of flat coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L207-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleClassesPropsOfFlatCoefficient.lean#L207-L270

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmClasses
open GlobalTheory.AdmLoc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {t : ℕ} {Ut : ZMod n → Multiset ℤ}
    {M : Type} [AddCommGroup M] [Module O M] {W : Representation O G M}

theorem GlobalTheory.AdmClasses.admissible_classes_props_of_flat_coefficient [Module.Flat O M]
    (hcl : ClosedClass (fun (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N) =>
      Admissible PD emb Γ t Ut π))
    (hW : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], Admissible PD emb Γ t Ut (coefRep W X))
    (hχ : ∀ a : ℕ, Admissible PD emb Γ t Ut
      (twistRep (Representation.trivial O G (O ⧸ Ideal.span {Γ.lam ^ a})) Γ.χ₁))
    (hnil : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], ∃ a : ℕ, 1 ≤ a ∧ ∀ x : X, Γ.lam ^ a • x = 0)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] :
    (∃ A : Submodule O (H1 (twCoef W Γ.χ₁ X) ⊤), adm PD emb Γ t Ut W X = A) ∧
    (∀ (a : ℕ) (ha : ∀ x : X, Γ.lam ^ a • x = 0), 1 ≤ a →
      adm PD emb Γ t Ut W X = admAt PD emb Γ t Ut W X a ha) ∧
    ∀ (X' : Type) [AddCommGroup X'] [Module O X'] [Finite X'] (f : X →ₗ[O] X') (c : H1 (twCoef W Γ.χ₁ X) ⊤),
      (c ∈ adm PD emb Γ t Ut W X → coefH1 W Γ.χ₁ f c ∈ adm PD emb Γ t Ut W X') ∧
      (Function.Injective f → coefH1 W Γ.χ₁ f c ∈ adm PD emb Γ t Ut W X' → c ∈ adm PD emb Γ t Ut W X) := by sorry
