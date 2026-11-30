-- Prove2me | solution 1 for APSCounting893.Main.characteristic_free_valuative_aps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:40:06.560419+00:00
-- url     : https://prove2.me/submissions/de6c7a73-f2a9-45f1-a9d4-0baf4b5e2940

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib
import Theorems.hex_f3.hex_50.Thm_APSCounting893_Main_curve_branch_algebraic_laurent_embedding
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
import Theorems.hex_dd.hex_0f.Thm_Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
lemma exact_zero_laurent_witness {K : Type} [Field K] (D : LaurentValuationData K)
    {n m : ℕ} (F : PolynomialMap K n m) (x : Affine K n) (hx : evaluate F x=0) :
    ∃ z : Fin n → AlgebraicLaurentField K,
      ∀ j,0<D.valuation (MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) z (F j)) := by
  let κ := LaurentValuationData.constantEmbedding K
  let z : Fin n → AlgebraicLaurentField K := fun i => κ (x i)
  refine ⟨z,?_⟩
  intro j
  have he : κ.comp (MvPolynomial.eval x)=MvPolynomial.eval₂Hom κ z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [z]
  have hValue := RingHom.congr_fun he (F j)
  have hZero : MvPolynomial.eval x (F j)=0 := congrFun hx j
  change κ (MvPolynomial.eval x (F j))=MvPolynomial.eval₂ κ z (F j) at hValue
  rw [←hValue,hZero,map_zero]
  simp
end APSCounting893.Main.CharacteristicFree
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.CharacteristicFree
lemma image_coordinate_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ} (F : PolynomialMap K n m) :
    vanishingIdeal K (imageClosure F) = RingHom.ker (MvPolynomial.aeval F).toRingHom := by
  rw [imageClosure, vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
  rfl

noncomputable def imageCoordinateMap {K : Type} [Field K] [Infinite K] {n m : ℕ} (F : PolynomialMap K n m) :
    CoordinateRing (imageClosure F) →ₐ[K] Polynomials K n :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval F) (fun p hp => by
    rw [image_coordinate_kernel] at hp
    exact hp)

lemma imageCoordinateMap_mk {K : Type} [Field K] [Infinite K] {n m : ℕ} (F : PolynomialMap K n m) (p : Polynomials K m) :
    imageCoordinateMap F (Ideal.Quotient.mk _ p) = MvPolynomial.aeval F p := rfl

lemma imageCoordinateMap_injective {K : Type} [Field K] [Infinite K] {n m : ℕ} (F : PolynomialMap K n m) :
    Function.Injective (imageCoordinateMap F) := by
  apply (RingHom.injective_iff_ker_eq_bot (imageCoordinateMap F).toRingHom).mpr
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change imageCoordinateMap F (Ideal.Quotient.mk _ p) = 0 at ha
  rw [imageCoordinateMap_mk] at ha
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, image_coordinate_kernel]
  exact ha

noncomputable def imagePointHom {K : Type} [Field K] [Infinite K] {n m : ℕ} (F : PolynomialMap K n m)
    (y : Affine K m) (hy : y ∈ imageClosure F) : CoordinateRing (imageClosure F) →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval y) (fun p hp => hp y hy)

lemma imagePointHom_mk {K : Type} [Field K] [Infinite K] {n m : ℕ} (F : PolynomialMap K n m)
    (y : Affine K m) (hy : y ∈ imageClosure F) (p : Polynomials K m) :
    imagePointHom F y hy (Ideal.Quotient.mk _ p) = MvPolynomial.eval y p := by
  rfl

lemma coefficient_algHom_surjective {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] (f : A →ₐ[K] K) :
    Function.Surjective f := by
  intro c
  refine ⟨algebraMap K A c, ?_⟩
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using f.commutes c

end APSCounting893.Main.CharacteristicFree
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
noncomputable def quotientEmbeddingMap {K : Type} [Field K] {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (P : Ideal R) (Q : Ideal S)
    (hQP : Q.comap f.toRingHom = P) : (R ⧸ P) →ₐ[K] (S ⧸ Q) :=
  Ideal.Quotient.liftₐ P ((Ideal.Quotient.mkₐ K Q).comp f) (fun r hr => by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change r ∈ Q.comap f.toRingHom
    rwa [hQP])

lemma quotientEmbeddingMap_mk {K : Type} [Field K] {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (P : Ideal R) (Q : Ideal S)
    (hQP : Q.comap f.toRingHom = P) (r : R) :
    quotientEmbeddingMap f P Q hQP (Ideal.Quotient.mk P r) = Ideal.Quotient.mk Q (f r) := rfl

lemma quotientEmbeddingMap_injective {K : Type} [Field K] {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (P : Ideal R) (Q : Ideal S)
    (hQP : Q.comap f.toRingHom = P) : Function.Injective (quotientEmbeddingMap f P Q hQP) := by
  apply (RingHom.injective_iff_ker_eq_bot (quotientEmbeddingMap f P Q hQP).toRingHom).mpr
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  change quotientEmbeddingMap f P Q hQP (Ideal.Quotient.mk P r) = 0 at ha
  rw [quotientEmbeddingMap_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hQP]
  exact ha

end APSCounting893.Main.CharacteristicFree
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open Topology
namespace APSCounting893.Main

-- Adapted from Prove2Me submission f939c467-880d-596a-93cc-5365595436ae (Apache 2.0).
lemma constructible_generic_mem_open {Y : Type} [TopologicalSpace Y]
    (ξ : Y) (hgen : IsGenericPoint ξ Set.univ)
    {s : Set Y} (hs : IsConstructible s) (hξ : ξ ∈ s) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ s := by
  have hmem : ∀ W : Set Y, IsOpen W → W.Nonempty → ξ ∈ W := fun W hW hne =>
    (hgen.mem_open_set_iff hW).mpr (by simpa using hne)
  revert hξ
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    intro hξ
    have hV0 : V = ∅ := by
      by_contra hne
      exact hξ.2 (hmem V hV.1 (Set.nonempty_iff_ne_empty.mpr hne))
    refine ⟨U, hU.1, ⟨_, hξ.1⟩, ?_⟩
    rw [hV0, Set.diff_empty]
  | sup s _ t _ hs' ht' =>
    rintro (h | h)
    · obtain ⟨V, hV, hne, hsub⟩ := hs' h
      exact ⟨V, hV, hne, hsub.trans Set.subset_union_left⟩
    · obtain ⟨V, hV, hne, hsub⟩ := ht' h
      exact ⟨V, hV, hne, hsub.trans Set.subset_union_right⟩

lemma exists_principal_open_in_spectrum_image
    {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (hfin : f.FinitePresentation) :
    ∃ b : R, b ≠ 0 ∧ ∀ p : PrimeSpectrum R, b ∉ p.asIdeal →
      ∃ q : PrimeSpectrum S, PrimeSpectrum.comap f q = p := by
  classical
  let ξ : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hgen : IsGenericPoint ξ Set.univ := by
    simp only [IsGenericPoint, PrimeSpectrum.closure_singleton, ξ, PrimeSpectrum.zeroLocus_bot]
  have hξ : ξ ∈ Set.range (PrimeSpectrum.comap f) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap f ⊥ = ⊥
    exact (RingHom.injective_iff_ker_eq_bot f).mp hf
  obtain ⟨V, hV, hVne, hVrange⟩ := constructible_generic_mem_open ξ hgen
    (PrimeSpectrum.isConstructible_range_comap hfin) hξ
  have hξV : ξ ∈ V := (hgen.mem_open_set_iff hV).mpr (by simpa using hVne)
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hξb, hbV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hξV hV
  refine ⟨b, ?_, ?_⟩
  · change b ∉ (⊥ : Ideal R) at hξb
    simpa only [Ideal.mem_bot] using hξb
  · intro p hp
    exact hVrange (hbV hp)

end APSCounting893.Main
end Component_4

section Component_5

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main

lemma generic_fiber_point
    (R S K Ω : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.FiniteType R S] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
    (hinj : Function.Injective (algebraMap R S)) : Nonempty (S →ₐ[R] Ω) := by
  classical
  let F := FractionRing S
  have hRΩ (r : R) : algebraMap R Ω r = algebraMap K Ω (algebraMap R K r) :=
    IsScalarTower.algebraMap_apply R K Ω r
  letI : IsScalarTower R S F := inferInstance
  let f : R →+* F := (algebraMap S F).comp (algebraMap R S)
  have hf : Function.Injective f := (IsFractionRing.injective S F).comp hinj
  let ρ : K →+* F := IsFractionRing.lift hf
  letI : Algebra K F := ρ.toAlgebra
  letI : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq (fun r => by
    change f r = ρ (algebraMap R K r)
    exact (IsFractionRing.lift_algebraMap hf r).symm)
  let T := K ⊗[R] S
  let e : T →ₐ[K] F := (AlgHom.liftEquiv R K S F)
    (IsScalarTower.toAlgHom R S F)
  letI : Nontrivial T := e.toRingHom.domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal T
  letI : M.IsMaximal := hM
  letI := Ideal.Quotient.field M
  let L := T ⧸ M
  letI : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  let σ : L →ₐ[K] Ω := IsAlgClosed.lift
  let τ : S →ₐ[R] L := (Ideal.Quotient.mkₐ R M).comp Algebra.TensorProduct.includeRight
  have hσR (r : R) : σ (algebraMap R L r) = algebraMap R Ω r := by
    rw [IsScalarTower.algebraMap_apply R K L, σ.commutes]
    exact (hRΩ r).symm
  exact ⟨{ σ.toRingHom.comp τ.toRingHom with
    commutes' := fun r => by
      change σ (τ (algebraMap R S r)) = algebraMap R Ω r
      rw [τ.commutes, hσR] }⟩

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma curve_dominant_laurent_lift (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (R S : Type)
    [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    [CommRing S] [IsDomain S] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType R S]
    (hg : Function.Injective (algebraMap R S)) (hdim : ringKrullDim R=1)
    (point : R →ₐ[K] K) :
    ∃ h : S →+* AlgebraicLaurentField K,
      (∀ c : K,h (algebraMap K S c)=LaurentValuationData.constantEmbedding K c) ∧
      ∀ r : R,∃ w : D.ring,w.val=h (algebraMap R S r) ∧ D.residue w=point r := by
  let E := AlgebraicClosure (FractionRing R)
  letI : IsScalarTower R (FractionRing R) E := inferInstance
  letI : IsScalarTower K (FractionRing R) E := inferInstance
  letI : IsScalarTower K R E := inferInstance
  letI : Module.IsTorsionFree R E := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap (FractionRing R) E).injective.comp (IsFractionRing.injective R (FractionRing R)))
  letI : Algebra.IsAlgebraic R E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := FractionRing R) (C := E)).mpr inferInstance
  obtain ⟨σ⟩ := generic_fiber_point R S (FractionRing R) E hg
  obtain ⟨gN,ρ,hGNInjective,hGNFinite,hGNPoint,hρInjective,hρConstants,hρParameter,hρres⟩ :=
    curve_branch_algebraic_laurent_embedding K D R E hdim point
  refine ⟨ρ.comp σ.toRingHom,?_,?_⟩
  · intro c
    change ρ (σ (algebraMap K S c))=_
    have hc : σ (algebraMap K S c)=algebraMap K E c := (σ.restrictScalars K).commutes c
    exact (congrArg ρ hc).trans (hρConstants c)
  · intro r
    obtain ⟨w,hw,hres⟩ := hρres r
    refine ⟨w,?_,hres⟩
    change w.val=ρ (σ (algebraMap R S r))
    rw [σ.commutes]
    exact hw
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
lemma quotient_curve_laurent_lift (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (B A : Type)
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (φ : B →ₐ[K] A) (P : Ideal B) (Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hQP : Q.comap φ.toRingHom=P) (hdim : ringKrullDim (B ⧸ P)=1)
    (point : B →ₐ[K] K) (hPoint : P ≤ RingHom.ker point.toRingHom) :
    ∃ h : A →+* AlgebraicLaurentField K,
      (∀ c : K,h (algebraMap K A c)=LaurentValuationData.constantEmbedding K c) ∧
      ∀ b : B,∃ w : D.ring,w.val=h (φ b) ∧ D.residue w=point b := by
  let R := B ⧸ P
  let S := A ⧸ Q
  let g : R →ₐ[K] S := quotientEmbeddingMap φ P Q hQP
  have hg : Function.Injective g := quotientEmbeddingMap_injective φ P Q hQP
  letI : Algebra R S := g.toRingHom.toAlgebra
  letI : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  letI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType K R S
  let ψ : R →ₐ[K] K := Ideal.Quotient.liftₐ P point (fun r hr => hPoint hr)
  obtain ⟨τ,hConstants,hResidues⟩ := curve_dominant_laurent_lift K D R S hg hdim ψ
  refine ⟨τ.comp (Ideal.Quotient.mk Q),?_,?_⟩
  · intro c
    exact hConstants c
  · intro b
    obtain ⟨w,hw,hRes⟩ := hResidues (Ideal.Quotient.mk P b)
    refine ⟨w,?_,hRes⟩
    change w.val=τ (Ideal.Quotient.mk Q (φ b))
    exact hw.trans (congrArg τ (quotientEmbeddingMap_mk φ P Q hQP b))
end APSCounting893.Main.CharacteristicFree
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main.CharacteristicFree
lemma image_curve_quotients {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (F : PolynomialMap K n m)
    (hAPS : (0 : Affine K m)∈imageClosure F)
    (hexact : ¬∃ x : Affine K n, evaluate F x = 0) :
    ∃ (P : Ideal (CoordinateRing (imageClosure F))) (Q : Ideal (Polynomials K n)),
      P.IsPrime ∧ Q.IsPrime ∧
      Q.comap (imageCoordinateMap F).toRingHom = P ∧
      P ≤ RingHom.ker (imagePointHom F 0 hAPS).toRingHom ∧
      ringKrullDim ((CoordinateRing (imageClosure F)) ⧸ P) = 1 := by
  classical
  let Y := imageClosure F
  let B := CoordinateRing Y
  let A := Polynomials K n
  let φ : B →ₐ[K] A := imageCoordinateMap F
  have hφ : Function.Injective φ := imageCoordinateMap_injective F
  letI : (vanishingIdeal K Y).IsPrime := irreducibleAffine_ideal_prime (irreducibleAffine_imageClosure F)
  letI : Algebra B A := φ.toRingHom.toAlgebra
  letI : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  letI : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType K B A
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  letI : Algebra.FinitePresentation B A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hφfin : φ.toRingHom.FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
  let ψ₀ : B →ₐ[K] K := imagePointHom F 0 hAPS
  let m₀ : Ideal B := RingHom.ker ψ₀.toRingHom
  letI : m₀.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ₀ (coefficient_algHom_surjective ψ₀)
  obtain ⟨b, hb, hopen⟩ := exists_principal_open_in_spectrum_image φ.toRingHom hφ hφfin
  have hb₀ : ψ₀ b = 0 := by
    by_contra hnot
    obtain ⟨q, hq⟩ := hopen ⟨m₀, inferInstance⟩ hnot
    have hqcomp : q.asIdeal.comap φ.toRingHom = m₀ := congrArg PrimeSpectrum.asIdeal hq
    obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨x, hxM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
    apply hexact
    refine ⟨x, ?_⟩
    funext j
    have hr : Ideal.Quotient.mk (vanishingIdeal K Y) (MvPolynomial.X j) ∈ m₀ := by
      change ψ₀ (Ideal.Quotient.mk _ (MvPolynomial.X j)) = 0
      exact (imagePointHom_mk F 0 hAPS (MvPolynomial.X j)).trans (by simp)
    have hF : F j ∈ q.asIdeal := by
      have hh : φ (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q.asIdeal := by
        change Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ q.asIdeal.comap φ.toRingHom
        rw [hqcomp]
        exact hr
      have hm : φ (Ideal.Quotient.mk _ (MvPolynomial.X j)) = F j :=
        (imageCoordinateMap_mk F (MvPolynomial.X j)).trans (MvPolynomial.aeval_X F j)
      rwa [hm] at hh
    have hz := hqM hF
    rw [hxM] at hz
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluate, Pi.zero_apply] using hz x (Set.mem_singleton x)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective b
  have hpoint : ∃ y ∈ Y, MvPolynomial.eval y p ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hpI : p ∈ vanishingIdeal K Y := by
      intro y hy
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hn y hy
    exact hb (hp.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hpI))
  obtain ⟨y₁, hy₁, hpy₁⟩ := hpoint
  let ψ₁ : B →ₐ[K] K := imagePointHom F y₁ hy₁
  let m₁ : Ideal B := RingHom.ker ψ₁.toRingHom
  letI : m₁.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ₁ (coefficient_algHom_surjective ψ₁)
  have hb₁ : b ∉ m₁ := by
    change ψ₁ b ≠ 0
    rw [← hp]
    exact hpy₁
  have hdimB : 1 ≤ ringKrullDim B := by
    have hnonzero : b ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_ne_zero.mpr hb
    have hspan : Ideal.span ({b} : Set B) ≤ m₀ := Ideal.span_le.mpr (by
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact hb₀)
    have hheight : (1 : ℕ∞) ≤ m₀.height :=
      (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors hnonzero).trans
        (Ideal.height_mono hspan)
    exact (show (1 : WithBot ℕ∞) ≤ (m₀.height : WithBot ℕ∞) by exact_mod_cast hheight).trans
      Ideal.height_le_ringKrullDim_of_isPrime
  obtain ⟨P, hPprime, hP₀, hP₁, hdimR⟩ :=
    Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one K hdimB m₀ m₁
  letI : P.IsPrime := hPprime
  have hbP : b ∉ P := fun h => hb₁ (hP₁ h)
  obtain ⟨q, hq⟩ := hopen ⟨P, hPprime⟩ hbP
  let Q := q.asIdeal
  letI : Q.IsPrime := q.isPrime
  have hQP : Q.comap φ.toRingHom = P := congrArg PrimeSpectrum.asIdeal hq
  exact ⟨P,Q,hPprime,q.isPrime,hQP,hP₀,hdimR⟩

lemma origin_closure_has_laurent_witness {K : Type} [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) {n m : ℕ} (F : PolynomialMap K n m)
    (hAPS : (0 : Affine K m)∈imageClosure F) :
    ∃ z : Fin n → AlgebraicLaurentField K,
      ∀ j,0<D.valuation (MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) z (F j)) := by
  classical
  by_cases hexact : ∃ x : Affine K n, evaluate F x = 0
  · obtain ⟨x, hx⟩ := hexact
    exact exact_zero_laurent_witness D F x hx
  let Y := imageClosure F
  let B := CoordinateRing Y
  let A := Polynomials K n
  let φ : B →ₐ[K] A := imageCoordinateMap F
  let ψ₀ : B →ₐ[K] K := imagePointHom F 0 hAPS
  obtain ⟨P,Q,hPprime,hQprime,hQP,hP₀,hdimR⟩ := image_curve_quotients F hAPS hexact
  letI : P.IsPrime := hPprime
  letI : Q.IsPrime := hQprime
  obtain ⟨h,hConstants,hResidues⟩ :=
    quotient_curve_laurent_lift K D B A φ P Q hQP hdimR ψ₀ hP₀
  let β : Fin n → AlgebraicLaurentField K := fun i => h (MvPolynomial.X i)
  have hmap (p : Polynomials K n) :
      MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) β p=h p := by
    have heq : MvPolynomial.eval₂Hom (LaurentValuationData.constantEmbedding K) β=h := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C]
        exact (hConstants c).symm
      · intro i
        exact MvPolynomial.eval₂Hom_X' _ _ _
    exact RingHom.congr_fun heq p
  refine ⟨β,?_⟩
  intro j
  let b : B := Ideal.Quotient.mk (vanishingIdeal K Y) (MvPolynomial.X j)
  have hφb : φ b=F j :=
    (imageCoordinateMap_mk F (MvPolynomial.X j)).trans (MvPolynomial.aeval_X F j)
  have hψ : ψ₀ b=0 :=
    (imagePointHom_mk F 0 hAPS (MvPolynomial.X j)).trans (by simp)
  rw [hmap,←hφb]
  obtain ⟨w,hw,hResidue⟩ := hResidues b
  rw [←hw]
  exact (D.residue_positive w).mp (hResidue.trans hψ)
end APSCounting893.Main.CharacteristicFree
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.CharacteristicFree
lemma laurent_witness_implies_origin_closure {K : Type} [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) {n m : ℕ} (F : PolynomialMap K n m)
    (x : Fin n → AlgebraicLaurentField K)
    (hValues : ∀ j,0<D.valuation (MvPolynomial.eval₂
      (LaurentValuationData.constantEmbedding K) x (F j))) :
    (0 : Affine K m)∈imageClosure F := by
  classical
  let κ := LaurentValuationData.constantEmbedding K
  let y : Fin m → D.ring := fun j =>
    ⟨MvPolynomial.eval₂ κ x (F j),le_of_lt (hValues j)⟩
  have hCoefficient : D.ring.subtype.comp D.coefficient=κ := by
    apply RingHom.ext
    intro c
    exact D.coefficient_val c
  have hResidueCoefficient : D.residue.comp D.coefficient=RingHom.id K := by
    apply RingHom.ext
    intro c
    exact D.residue_coefficient c
  have hResidueY : (fun j => D.residue (y j))=(0 : Fin m → K) := by
    funext j
    exact (D.residue_positive (y j)).mpr (hValues j)
  have hCriterion := origin_relations_descent (E:=K) F
  simp only [Algebra.algebraMap_self,MvPolynomial.map_id] at hCriterion
  apply hCriterion.mpr
  intro p hAnn
  have hActual := congrArg (MvPolynomial.eval₂Hom κ x) hAnn
  simp only [map_zero] at hActual
  have hSub := MvPolynomial.map_eval₂Hom
    (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) F (MvPolynomial.eval₂Hom κ x) p
  simp only [MvPolynomial.eval₂Hom_comp_C] at hSub
  have hZero := hSub.symm.trans hActual
  have hValuationZero : MvPolynomial.eval₂Hom D.coefficient y p=0 := by
    apply Subtype.val_injective
    change D.ring.subtype (MvPolynomial.eval₂Hom D.coefficient y p) = D.ring.subtype 0
    rw [MvPolynomial.map_eval₂Hom,hCoefficient,map_zero]
    exact hZero
  have hResidue := congrArg D.residue hValuationZero
  simp only [map_zero] at hResidue
  have hEvalResidue := MvPolynomial.map_eval₂Hom D.coefficient y D.residue p
  rw [hResidueCoefficient,hResidueY] at hEvalResidue
  exact hEvalResidue.symm.trans hResidue
end APSCounting893.Main.CharacteristicFree
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma characteristic_free_valuative_aps_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (n m : ℕ) (F : PolynomialMap K n m) :
    ((∃ x : Fin n → AlgebraicLaurentField K,
      ∀ j,0<D.valuation (MvPolynomial.eval₂
        (LaurentValuationData.constantEmbedding K) x (F j))) ↔
        (0 : Affine K m)∈imageClosure F) ∧
      ((0 : Affine K m)∈imageClosure F ↔
        ∀ p : Polynomials K m,MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
          MvPolynomial.eval (0 : Affine K m) p=0) := by
  refine ⟨⟨?_,CharacteristicFree.origin_closure_has_laurent_witness D F⟩,?_⟩
  · rintro ⟨x,hValues⟩
    exact CharacteristicFree.laurent_witness_implies_origin_closure D F x hValues
  · have h := origin_relations_descent (E:=K) F
    simpa only [Algebra.algebraMap_self,MvPolynomial.map_id] using h
end APSCounting893.Main
end Component_10

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (n m : ℕ) (F : PolynomialMap K n m) :
    ((∃ x : Fin n → AlgebraicLaurentField K,
      ∀ j,0<D.valuation (MvPolynomial.eval₂
        (LaurentValuationData.constantEmbedding K) x (F j))) ↔
        (0 : Affine K m)∈imageClosure F) ∧
      ((0 : Affine K m)∈imageClosure F ↔
        ∀ p : Polynomials K m,MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
          MvPolynomial.eval (0 : Affine K m) p=0) := by
  exact APSCounting893.Main.characteristic_free_valuative_aps_proof K D n m F
