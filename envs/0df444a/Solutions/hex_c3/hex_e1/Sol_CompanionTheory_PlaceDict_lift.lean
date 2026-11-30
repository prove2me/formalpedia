-- Prove2me | solution 1 for CompanionTheory.PlaceDict.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:52.227254+00:00
-- url     : https://prove2.me/submissions/c039c51f-d602-4417-99a6-274b7b91900d

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
namespace CompanionTheory.PlaceDict
theorem _root_.solution [IsGalois E Ω] (L : IntermediateField E Ω) [FiniteDimensional E L] [Normal E L] (Q : Ideal (𝓞 Ω))
    [hQ : Q.IsMaximal] (τ : L ≃ₐ[E] L) (θ : 𝓞 Ω ⧸ Q →+* 𝓞 Ω ⧸ Q)
    (hτ : ∀ x : 𝓞 L, Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 Ω) (τ • x)) =
      θ (Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 Ω) x))) :
    ∃ φ : Ω ≃ₐ[E] Ω, AlgEquiv.restrictNormalHom L φ = τ ∧
      ∀ b : 𝓞 Ω, Ideal.Quotient.mk Q (φ • b) = θ (Ideal.Quotient.mk Q b) := by
  let G := L.fixingSubgroup
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have : CompactSpace G := isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed L).isCompact
  have hfix : ∀ (g : G) (a : 𝓞 L), g • algebraMap (𝓞 L) (𝓞 Ω) a = algebraMap (𝓞 L) (𝓞 Ω) a :=
    fun g a => RingOfIntegers.ext ((mem_fixingSubgroup_iff _ _).1 g.2 _ (a : L).2)
  have : SMulCommClass G (𝓞 L) (𝓞 Ω) := ⟨fun g a b => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hfix]⟩
  have hopen : ∀ b : 𝓞 Ω, IsOpen (MulAction.stabilizer (Ω ≃ₐ[E] Ω) b : Set (Ω ≃ₐ[E] Ω)) := fun b => by
    have : FiniteDimensional E E⟮(b : Ω)⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    exact Subgroup.isOpen_mono (H₁ := (E⟮(b : Ω)⟯).fixingSubgroup) (fun σ hσ => RingOfIntegers.ext
      ((mem_fixingSubgroup_iff _ _).1 hσ _ (mem_adjoin_simple_self E _))) (E⟮(b : Ω)⟯).fixingSubgroup_isOpen
  have : ContinuousSMul G (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.2 fun b =>
    (hopen b).preimage continuous_subtype_val
  have : Algebra.IsInvariant (𝓞 L) (𝓞 Ω) G := ⟨fun b hb => by
    have hmem : (b : Ω) ∈ fixedField L.fixingSubgroup := by
      rw [mem_fixedField_iff]
      intro f hf
      exact congrArg (fun c : 𝓞 Ω => (c : Ω)) (hb ⟨f, hf⟩)
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
    have hint : IsIntegral ℤ (⟨b, hmem⟩ : L) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L Ω) (algebraMap L Ω).injective).1 b.isIntegral_coe
    exact ⟨⟨⟨b, hmem⟩, hint⟩, RingOfIntegers.ext rfl⟩⟩
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := E) (K₁ := L) (E := Ω) τ
  have hgL : ∀ x : 𝓞 L, g • algebraMap (𝓞 L) (𝓞 Ω) x = algebraMap (𝓞 L) (𝓞 Ω) (τ • x) := fun x =>
    RingOfIntegers.ext (by
      rw [← hg]
      exact (AlgEquiv.restrictNormal_commutes g L x).symm)
  let _ : Field (𝓞 Ω ⧸ Q) := Ideal.Quotient.field Q
  have hunder : Q.under (𝓞 L) = (g⁻¹ • Q).under (𝓞 L) := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff, hgL, ← Ideal.Quotient.eq_zero_iff_mem (I := Q),
      ← Ideal.Quotient.eq_zero_iff_mem (I := Q), hτ, map_eq_zero θ]
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 L) (G := G) Q (g⁻¹ • Q) hunder
  set g' : Ω ≃ₐ[E] Ω := g * h with hg'
  have hst : g' • Q = Q := by
    rw [hg', mul_smul]
    exact (congrArg (g • ·) (show (h : Ω ≃ₐ[E] Ω) • Q = g⁻¹ • Q from hh.symm)).trans (smul_inv_smul g Q)
  have hmem : ∀ b : 𝓞 Ω, g'⁻¹ • b ∈ Q ↔ b ∈ Q := fun b => by
    rw [← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hst]
  let u : 𝓞 Ω ⧸ Q →+* 𝓞 Ω ⧸ Q :=
    Ideal.quotientMap Q (MulSemiringAction.toRingHom _ _ g'⁻¹) fun b hb => (hmem b).2 hb
  have hu : ∀ b : 𝓞 Ω, u (Ideal.Quotient.mk Q b) = Ideal.Quotient.mk Q (g'⁻¹ • b) := fun _ => rfl
  have hg'L : ∀ x : 𝓞 L, g'⁻¹ • algebraMap (𝓞 L) (𝓞 Ω) (τ • x) = algebraMap (𝓞 L) (𝓞 Ω) x := fun x => by
    rw [inv_smul_eq_iff, hg', mul_smul, ← hgL]
    exact congrArg (g • ·) (hfix h x).symm
  have : Algebra.IsIntegral (𝓞 L) (𝓞 Ω) := ⟨fun b => (RingOfIntegers.isIntegral b).tower_top⟩
  let ψ : (𝓞 Ω ⧸ Q) →ₐ[𝓞 L ⧸ Q.under (𝓞 L)] (𝓞 Ω ⧸ Q) :=
    { θ.comp u with
      commutes' := fun c => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
        obtain ⟨y, rfl⟩ : ∃ y, τ • y = x := ⟨τ⁻¹ • x, smul_inv_smul τ x⟩
        show θ (u (Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 Ω) (τ • y)))) =
          Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 Ω) (τ • y))
        rw [hu, hg'L, hτ] }
  have hmax : (Q.under (𝓞 L)).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
  let _ : Field (𝓞 L ⧸ Q.under (𝓞 L)) := Ideal.Quotient.field _
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under (𝓞 L)) Q
    (AlgEquiv.ofBijective ψ hbij)
  refine ⟨((k : G) : Ω ≃ₐ[E] Ω) * g', ?_, fun b => ?_⟩
  · have hker : ∀ s : G, AlgEquiv.restrictNormalHom L (s : Ω ≃ₐ[E] Ω) = 1 := fun s => by
      rw [← MonoidHom.mem_ker, restrictNormalHom_ker]
      exact s.2
    rw [hg', map_mul, map_mul, hker, hker, hg, one_mul, mul_one]
  · have e := DFunLike.congr_fun hk (Ideal.Quotient.mk Q (g' • b))
    rw [mul_smul]
    refine (show _ = ψ (Ideal.Quotient.mk Q (g' • b)) from e).trans ?_
    show θ (u _) = _
    rw [hu, inv_smul_smul]
end CompanionTheory.PlaceDict
