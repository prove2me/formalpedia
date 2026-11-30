-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsField.killing_ideal_coideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:49:40.814131+00:00
-- url     : https://prove2.me/submissions/13dc13b2-76c1-4f08-a43c-d5be225fc148

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_charVal_multiplicative
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
  {k : Type} [Field k]
open TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.TsField
theorem _root_.solution (b : Sp k ⟶ S) (u : splitTorus S X ⟶ G) [IsMonHom u]
    (J : Ideal (AddMonoidAlgebra k X))
    (hJ : ∀ (A : Type) [CommRing A] (ρ : AddMonoidAlgebra k X →+* A)
      (a : Sp A ⟶ S), a = spMap (ρ.comp (algebraMap k (AddMonoidAlgebra k X))) ≫ b →
      ∀ t : Over.mk a ⟶ splitTorus S X, (∀ χ, charVal t χ = ρ (AddMonoidAlgebra.single χ 1)) →
        (t ≫ u = 1 ↔ J ≤ RingHom.ker ρ)) :
    (∀ f ∈ J, Coalgebra.counit (R := k) f = 0) ∧
    (∀ f ∈ J, TensorProduct.map (J.restrictScalars k).mkQ (J.restrictScalars k).mkQ
      (Coalgebra.comul (R := k) f) = 0) := by
  constructor
  · let ε : AddMonoidAlgebra k X →ₐ[k] k := Bialgebra.counitAlgHom k (AddMonoidAlgebra k X)
    have hε : (ε : AddMonoidAlgebra k X →+* k).comp (algebraMap k (AddMonoidAlgebra k X)) = RingHom.id k := by
      ext c
      exact ε.commutes c
    have hb : b = spMap ((ε : AddMonoidAlgebra k X →+* k).comp (algebraMap k (AddMonoidAlgebra k X))) ≫ b := by
      rw [hε]
      change b = Spec.map (𝟙 _) ≫ b
      rw [Spec.map_id, Category.id_comp]
    have hk := (hJ k (ε : AddMonoidAlgebra k X →+* k) b hb (1 : Over.mk b ⟶ splitTorus S X) ?_).1 (MonObj.one_comp u)
    · intro f hf
      exact hk hf
    · intro χ
      rw [(GlobalTheory.T.charVal_multiplicative S X k b).2.2.1 χ]
      simp [ε]
  · let Q := AddMonoidAlgebra k X ⧸ J
    let mkQ : AddMonoidAlgebra k X →ₐ[k] Q := Ideal.Quotient.mkₐ k J
    let c : AddMonoidAlgebra k X →ₐ[k] Q ⊗[k] Q :=
      (Algebra.TensorProduct.map mkQ mkQ).comp (Bialgebra.comulAlgHom k (AddMonoidAlgebra k X))
    let i₁ : AddMonoidAlgebra k X →ₐ[k] Q ⊗[k] Q := Algebra.TensorProduct.includeLeft.comp mkQ
    let i₂ : AddMonoidAlgebra k X →ₐ[k] Q ⊗[k] Q := Algebra.TensorProduct.includeRight.comp mkQ
    let A := Q ⊗[k] Q
    let a : Sp A ⟶ S := spMap (algebraMap k A) ≫ b
    have hcomp : ∀ φ : AddMonoidAlgebra k X →ₐ[k] A,
        a = spMap ((φ : AddMonoidAlgebra k X →+* A).comp (algebraMap k (AddMonoidAlgebra k X))) ≫ b := by
      intro φ
      rw [φ.comp_algebraMap]
    have hpt : ∀ φ : AddMonoidAlgebra k X →ₐ[k] A, ∃ t : Over.mk a ⟶ splitTorus S X,
        ∀ χ, charVal t χ = φ (AddMonoidAlgebra.single χ 1) := by
      intro φ
      obtain ⟨t, ht⟩ := (GlobalTheory.T.charVal_multiplicative S X A a).2.2.2.2.1
        (((φ : AddMonoidAlgebra k X →+* A) : AddMonoidAlgebra k X →* A).comp (AddMonoidAlgebra.of k X))
      exact ⟨t, fun χ => by simpa using ht χ⟩
    obtain ⟨t₁, ht₁⟩ := hpt i₁
    obtain ⟨t₂, ht₂⟩ := hpt i₂
    have k₁ : t₁ ≫ u = 1 := (hJ A (i₁ : AddMonoidAlgebra k X →+* A) a (hcomp i₁) t₁ ht₁).2 fun f hf => by
      have : mkQ f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
      simp [RingHom.mem_ker, i₁, this]
    have k₂ : t₂ ≫ u = 1 := (hJ A (i₂ : AddMonoidAlgebra k X →+* A) a (hcomp i₂) t₂ ht₂).2 fun f hf => by
      have : mkQ f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
      simp [RingHom.mem_ker, i₂, this]
    have hc : ∀ χ, charVal (t₁ * t₂) χ = (c : AddMonoidAlgebra k X →+* A) (AddMonoidAlgebra.single χ 1) := by
      intro χ
      rw [(GlobalTheory.T.charVal_multiplicative S X A a).2.1 t₁ t₂ χ, ht₁, ht₂]
      have e : (c : AddMonoidAlgebra k X →+* A) (AddMonoidAlgebra.single χ 1) = mkQ (AddMonoidAlgebra.single χ 1) ⊗ₜ mkQ (AddMonoidAlgebra.single χ 1) := by
        simp [c, AddMonoidAlgebra.comul_single, CommSemiring.comul_apply]
      rw [e]
      change (mkQ (AddMonoidAlgebra.single χ 1) ⊗ₜ[k] (1 : Q)) * ((1 : Q) ⊗ₜ[k] mkQ (AddMonoidAlgebra.single χ 1)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    have hk := (hJ A (c : AddMonoidAlgebra k X →+* A) a (hcomp c) (t₁ * t₂) hc).1
      (by rw [MonObj.mul_comp, k₁, k₂, _root_.mul_one])
    intro f hf
    exact hk hf
end GlobalTheory.CompanionTheory.Ar.TsField
