-- Prove2me | solution 1 for APSCounting893.Main.curve_branch_algebraic_laurent_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:30:16.397261+00:00
-- url     : https://prove2.me/submissions/d13264c0-e950-43f2-a3ae-a893c4fe96b3

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib
import Theorems.hex_84.hex_7c.Thm_ValuationSubring_exists_ringHom_comp_eq_of_moduleFinite_of_flat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

-- Integral-dimension helpers adapted from Prove2Me submission fb0d0add-1707-549d-bae9-43fc73bcf273 (Apache 2.0).
private lemma exists_ltSeries_comap_eq_last {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective R S x
    exact ⟨RelSeries.singleton _ q, rfl, hq⟩
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      have h1 : PrimeSpectrum.comap (algebraMap R S) L.last ≤ x := hlast ▸ le_of_lt hx
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h1
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal L.last.asIdeal hle
    have hlx : l.last < x := hx
    have hQlt : L.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
      intro h
      refine absurd ?_ (ne_of_lt hlx)
      calc l.last = PrimeSpectrum.comap (algebraMap R S) L.last := hlast.symm
        _ = PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQprime⟩ := by rw [h]
        _ = x := PrimeSpectrum.ext hQcomap
    refine ⟨L.snoc ⟨Q, hQprime⟩ hQlt, by simp [hlen], ?_⟩
    simp only [RelSeries.last_snoc]
    exact PrimeSpectrum.ext hQcomap

theorem integral_dimension_eq {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    refine iSup_le fun l => ?_
    obtain ⟨L, hlen, -⟩ := exists_ltSeries_comap_eq_last hinj l
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)


lemma curve_normalization_parameter (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (hdim : ringKrullDim B = 1) (ψ : B →ₐ[ℂ] ℂ) :
    ∃ g : Polynomial ℂ →ₐ[ℂ] B, Function.Injective g ∧ g.Finite ∧ ψ (g Polynomial.X) = 0 := by
  classical
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  have hs : s = 1 := by
    letI : Algebra (MvPolynomial (Fin s) ℂ) B := g.toRingHom.toAlgebra
    letI : Module.Finite (MvPolynomial (Fin s) ℂ) B := hfin
    have hd := integral_dimension_eq (R := MvPolynomial (Fin s) ℂ) (S := B) hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin, hdim] at hd
    exact_mod_cast hd
  subst s
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let g₀ : Polynomial ℂ →ₐ[ℂ] B := g.comp e.symm.toAlgHom
  let c : ℂ := ψ (g₀ Polynomial.X)
  let shift := Polynomial.algEquivAevalXAddC (-c)
  let g₁ : Polynomial ℂ →ₐ[ℂ] B := g₀.comp shift.toAlgHom
  have hg₀ : g₀.Finite := hfin.comp (RingHom.Finite.of_surjective _ e.symm.surjective)
  have hg₁ : g₁.Finite := hg₀.comp (RingHom.Finite.of_surjective _ shift.surjective)
  refine ⟨g₁, (hinj.comp e.symm.injective).comp shift.injective, hg₁, ?_⟩
  change ψ (g₀ (shift Polynomial.X)) = 0
  have hconst (z : ℂ) : ψ (g₀ (Polynomial.C z)) = z := by
    change ψ (g₀ (algebraMap ℂ (Polynomial ℂ) z)) = z
    rw [g₀.commutes, ψ.commutes]
    rfl
  simp [shift, Polynomial.algEquivAevalXAddC, hconst, c]

end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.GenericSeries
variable {K : Type} [Field K]

lemma curve_normalization_parameter (B : Type) [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] (hdim : ringKrullDim B = 1) (ψ : B →ₐ[K] K) :
    ∃ g : Polynomial K →ₐ[K] B, Function.Injective g ∧ g.Finite ∧ ψ (g Polynomial.X) = 0 := by
  classical
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg K B
  have hs : s = 1 := by
    letI : Algebra (MvPolynomial (Fin s) K) B := g.toRingHom.toAlgebra
    letI : Module.Finite (MvPolynomial (Fin s) K) B := hfin
    have hd := integral_dimension_eq (R := MvPolynomial (Fin s) K) (S := B) hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin, hdim] at hd
    exact_mod_cast hd
  subst s
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  let g₀ : Polynomial K →ₐ[K] B := g.comp e.symm.toAlgHom
  let c : K := ψ (g₀ Polynomial.X)
  let shift := Polynomial.algEquivAevalXAddC (-c)
  let g₁ : Polynomial K →ₐ[K] B := g₀.comp shift.toAlgHom
  have hg₀ : g₀.Finite := hfin.comp (RingHom.Finite.of_surjective _ e.symm.surjective)
  have hg₁ : g₁.Finite := hg₀.comp (RingHom.Finite.of_surjective _ shift.surjective)
  refine ⟨g₁, (hinj.comp e.symm.injective).comp shift.injective, hg₁, ?_⟩
  change ψ (g₀ (shift Polynomial.X)) = 0
  have hconst (z : K) : ψ (g₀ (Polynomial.C z)) = z := by
    change ψ (g₀ (algebraMap K (Polynomial K) z)) = z
    rw [g₀.commutes, ψ.commutes]
    rfl
  simp [shift, Polynomial.algEquivAevalXAddC, hconst, c]


end APSCounting893.Main.GenericSeries
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_flat_laurent_residue_lift {K : Type} [Field K]
    (D : LaurentValuationData K)
    (B : Type) [CommRing B] [IsDomain B] [Algebra (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.Flat (Polynomial K) B]
    (φ₀ : B →+* K)
    (hcomp : φ₀.comp (algebraMap (Polynomial K) B)=Polynomial.evalRingHom (0 : K)) :
    ∃ φ : B →+* D.ring,Function.Injective φ ∧
      φ.comp (algebraMap (Polynomial K) B)=D.polynomialMap ∧ D.residue.comp φ=φ₀ := by
  letI : Algebra (Polynomial K) D.ring := D.polynomialMap.toAlgebra
  obtain ⟨φ,hφ,hResidue⟩ :=
    ValuationSubring.exists_ringHom_comp_eq_of_moduleFinite_of_flat D.ring D.residue
      D.residue_surjective φ₀ (by
        rw [hcomp]
        apply RingHom.ext
        intro p
        exact (D.polynomial_map_residue p).symm)
  have hInjective : Function.Injective φ := by
    apply (RingHom.injective_iff_ker_eq_bot φ).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R:=Polynomial K)
    change RingHom.ker (φ.comp (algebraMap (Polynomial K) B))=⊥
    rw [hφ]
    exact (RingHom.injective_iff_ker_eq_bot D.polynomialMap).mp D.polynomial_map_injective
  exact ⟨φ,hInjective,hφ,hResidue⟩
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_curve_laurent_embedding {K : Type} [Field K]
    (D : LaurentValuationData K) (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.Flat (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (φ₀ : B →+* K)
    (hcomp : φ₀.comp (algebraMap (Polynomial K) B)=Polynomial.evalRingHom (0 : K)) :
    ∃ ρ : M →+* AlgebraicLaurentField K,Function.Injective ρ ∧
      (∀ c : K,ρ (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X))=D.parameter.val ∧
      ∀ b : B,∃ x : D.ring,x.val=ρ (algebraMap B M b) ∧ D.residue x=φ₀ b := by
  obtain ⟨φ,hInjective,hφ,hResidue⟩ := finite_flat_laurent_residue_lift D B φ₀ hcomp
  let f : B →+* AlgebraicLaurentField K := D.ring.subtype.comp φ
  have hf : Function.Injective f := Subtype.val_injective.comp hInjective
  letI : Algebra B (AlgebraicLaurentField K) := f.toAlgebra
  letI : Module.IsTorsionFree B (AlgebraicLaurentField K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let σ : M →ₐ[B] AlgebraicLaurentField K := IsAlgClosed.lift
  have hσ (b : B) : σ (algebraMap B M b)=f b := σ.commutes b
  refine ⟨σ.toRingHom,σ.toRingHom.injective,?_,?_,?_⟩
  · intro c
    change σ (algebraMap K M c)=_
    rw [IsScalarTower.algebraMap_apply K B M,hσ,IsScalarTower.algebraMap_apply K (Polynomial K) B]
    have hh := RingHom.congr_fun hφ (Polynomial.C c)
    simp only [RingHom.comp_apply,LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C] at hh
    change (φ (algebraMap (Polynomial K) B (Polynomial.C c))).val=_
    rw [hh]
    exact D.coefficient_val c
  · change σ _=_
    rw [hσ]
    have hh := RingHom.congr_fun hφ Polynomial.X
    simp only [RingHom.comp_apply,LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] at hh
    change (φ (algebraMap (Polynomial K) B Polynomial.X)).val=D.parameter.val
    rw [hh]
  · intro b
    refine ⟨φ b,?_,RingHom.congr_fun hResidue b⟩
    change (φ b).val=σ (algebraMap B M b)
    exact (hσ b).symm
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma curve_branch_algebraic_laurent_embedding_proof
    (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (B M : Type) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (hDimension : ringKrullDim B=1)
    [Field M] [Algebra K M] [Algebra B M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M] (point : B →ₐ[K] K) :
    ∃ (g : Polynomial K →ₐ[K] B)
      (ρ : M →+* AlgebraicLaurentField K),
      Function.Injective g ∧ g.Finite ∧ point (g Polynomial.X)=0 ∧
      Function.Injective ρ ∧
      (∀ c : K,ρ (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (g Polynomial.X))=D.parameter.val ∧
      ∀ b : B,∃ x : D.ring,x.val=ρ (algebraMap B M b) ∧ D.residue x=point b := by
  classical
  obtain ⟨g,hInjective,hFinite,hPoint⟩ :=
    GenericSeries.curve_normalization_parameter B hDimension point
  letI : Algebra (Polynomial K) B := g.toRingHom.toAlgebra
  letI : Module.Finite (Polynomial K) B := hFinite
  letI : Module.IsTorsionFree (Polynomial K) B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hInjective
  letI : Module.Flat (Polynomial K) B := inferInstance
  letI : IsScalarTower K (Polynomial K) B := IsScalarTower.of_algebraMap_eq (fun c => by
    change algebraMap K B c=g (algebraMap K (Polynomial K) c)
    exact (g.commutes c).symm)
  have hComp : point.toRingHom.comp (algebraMap (Polynomial K) B)=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,Polynomial.eval_C]
      change point (g (algebraMap K (Polynomial K) c))=c
      rw [g.commutes,point.commutes]
      rfl
    · simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,Polynomial.eval_X]
      change point (g Polynomial.X)=0
      exact hPoint
  obtain ⟨ρ,hρ,hConstants,hParameter,hResidue⟩ :=
    finite_curve_laurent_embedding D B M point.toRingHom hComp
  exact ⟨g,ρ,hInjective,hFinite,hPoint,hρ,hConstants,hParameter,hResidue⟩
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (B M : Type) [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (hDimension : ringKrullDim B=1)
    [Field M] [Algebra K M] [Algebra B M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M] (point : B →ₐ[K] K) :
    ∃ (g : Polynomial K →ₐ[K] B)
      (ρ : M →+* AlgebraicLaurentField K),
      Function.Injective g ∧ g.Finite ∧ point (g Polynomial.X)=0 ∧
      Function.Injective ρ ∧
      (∀ c : K,ρ (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (g Polynomial.X))=D.parameter.val ∧
      ∀ b : B,∃ x : D.ring,x.val=ρ (algebraMap B M b) ∧ D.residue x=point b := by
  exact APSCounting893.Main.curve_branch_algebraic_laurent_embedding_proof K D B M hDimension point
