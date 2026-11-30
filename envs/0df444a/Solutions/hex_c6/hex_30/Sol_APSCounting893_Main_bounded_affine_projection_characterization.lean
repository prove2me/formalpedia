-- Prove2me | solution 1 for APSCounting893.Main.bounded_affine_projection_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T10:19:18.626318+00:00
-- url     : https://prove2.me/submissions/c2c7d151-40c9-4eab-a2da-7946ae923edc

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_d5.hex_36.Def_APSCounting893_Main_RandomReduction
import Mathlib
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic
import Theorems.hex_8d.hex_a4.Thm_APSCounting893_Main_direct_affine_section_certificate
import Theorems.hex_cf.hex_ca.Thm_APSCounting893_Main_output_projection_nonvanishing_certificate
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
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def composePolynomialMap {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (G : PolynomialMap K m r) : PolynomialMap K n r :=
  fun j => MvPolynomial.eval₂Hom MvPolynomial.C F (G j)

lemma evaluate_composePolynomialMap {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (G : PolynomialMap K m r) (x : Affine K n) :
    evaluate (composePolynomialMap F G) x = evaluate G (evaluate F x) := by
  funext j
  exact evaluation_substitution F (G j) x

end APSCounting893.Main
end Component_1

section Component_2

end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial Finset Fintype
namespace APSCounting893.Main

open Classical in
lemma finite_grid_success_lower_bound {R : Type} [CommRing R] [IsDomain R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (hp : p ≠ 0) (B : Finset R) (hB : B.Nonempty)
    (D : ℕ) (hD : p.totalDegree ≤ D) (Good : (Fin n → R) → Prop)
    (hgood : ∀ x ∈ piFinset (fun _ : Fin n => B), MvPolynomial.eval x p ≠ 0 → Good x) :
    ((piFinset (fun _ : Fin n => B)).filter Good).card / (B.card ^ n : ℝ) ≥
      1 - (D : ℝ) / B.card := by
  classical
  have hs := MvPolynomial.schwartz_zippel_totalDegree hp B
  have hsR : (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p = 0)).card : ℝ) /
      (B.card ^ n : ℝ) ≤ (p.totalDegree : ℝ) / B.card := by
    have hh := (NNRat.cast_le (K := ℝ)).mpr hs
    simpa only [NNRat.cast_div,NNRat.cast_pow,NNRat.cast_natCast] using hh
  have hcard : (piFinset (fun _ : Fin n => B)).card = B.card ^ n := by simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := piFinset (fun _ : Fin n => B)) (p := fun x => MvPolynomial.eval x p = 0)
  have hle : ((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p ≠ 0)).card ≤
      ((piFinset (fun _ : Fin n => B)).filter Good).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hne⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,hgood x hx hne⟩
  have hden : (0 : ℝ) < B.card ^ n := by positivity
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsplitR :
      (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p = 0)).card : ℝ) +
      (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p ≠ 0)).card : ℝ) =
        (B.card ^ n : ℝ) := by exact_mod_cast (hsplit.trans hcard)
  have hleR :
      (((piFinset (fun _ : Fin n => B)).filter (fun x => MvPolynomial.eval x p ≠ 0)).card : ℝ) ≤
      (((piFinset (fun _ : Fin n => B)).filter Good).card : ℝ) := by exact_mod_cast hle
  have hdeg : (p.totalDegree : ℝ) / B.card ≤ (D : ℝ) / B.card := by gcongr
  have hbound := hsR.trans hdeg
  apply (le_div_iff₀ hden).mpr
  have hh := (div_le_iff₀ hden).mp hbound
  have htmp : (1-(D : ℝ)/B.card)*(B.card^n : ℝ) =
      (B.card^n : ℝ) - ((D : ℝ)/B.card)*(B.card^n : ℝ) := by ring
  rw [htmp]
  linarith

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma exists_nat_grid_eval_ne_zero {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (p : MvPolynomial σ K) (hp : p≠0) (D : ℕ) (hD : p.totalDegree ≤ D) :
    ∃ x : σ → ℕ, (∀ i, x i ≤ D) ∧ MvPolynomial.eval (fun i => (x i : K)) p≠0 := by
  classical
  let e := Fintype.equivFin σ
  let P := MvPolynomial.rename e p
  have hP : P≠0 := fun hz => hp (MvPolynomial.rename_injective _ e.injective hz)
  let B : Finset K := (Finset.range (D+1)).image (fun a : ℕ => (a : K))
  have hB : B.Nonempty := by
    refine ⟨0,Finset.mem_image.mpr ⟨0,by simp,by simp⟩⟩
  have hCard : B.card=D+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have hProb := finite_grid_success_lower_bound P hP B hB D
    ((MvPolynomial.totalDegree_rename_le e p).trans hD)
    (fun z => MvPolynomial.eval z P≠0) (fun _ _ hz => hz)
  have hPos : (0 : ℝ) < 1-(D : ℝ)/(D+1) := by
    have hh : (D : ℝ)/(D+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hGood : 0 < ((Fintype.piFinset (fun _ : Fin (Fintype.card σ) => B)).filter
      (fun z => MvPolynomial.eval z P≠0)).card := by
    by_contra hz
    have he : ((Fintype.piFinset (fun _ : Fin (Fintype.card σ) => B)).filter
      (fun z => MvPolynomial.eval z P≠0)).card=0 := by omega
    have hProb' : (((Fintype.piFinset (fun _ : Fin (Fintype.card σ) => B)).filter
      (fun z => MvPolynomial.eval z P≠0)).card : ℝ)/(B.card^(Fintype.card σ) : ℝ) ≥
        1-(D : ℝ)/B.card := by
      convert hProb using 1 <;> congr
    rw [he,hCard] at hProb'
    have hh : (0 : ℝ) ≥ 1-(D : ℝ)/(D+1) := by
      simpa only [Nat.cast_zero,zero_div,Nat.cast_add,Nat.cast_one] using hProb' 
    exact (not_le_of_gt hPos) hh
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hGood
  obtain ⟨hz,hEval⟩ := Finset.mem_filter.mp hz
  have hLift (i : Fin (Fintype.card σ)) :
      ∃ a : ℕ, a ≤ D ∧ (a : K)=z i := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hz i)
    exact ⟨a,by have hh := Finset.mem_range.mp ha;omega,he⟩
  choose a ha he using hLift
  refine ⟨fun i => a (e i),fun i => ha (e i),?_⟩
  have hFunctions : (fun i : σ => (a (e i) : K))=z ∘ e := by
    funext i
    exact he (e i)
  rw [hFunctions]
  simpa only [P,MvPolynomial.eval_rename] using hEval
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma parameterMap_totalDegree_le {n r : ℕ} (p : SectionParameter n r) (i : Fin n) :
    (parameterMap p i).totalDegree ≤ 1 := by
  classical
  unfold parameterMap
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_eval₂_bounded_general {K L σ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial σ L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma bounded_direct_affine_section {n m r : ℕ} (F : PolynomialMap ℂ n (m+1))
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ s : Fin n × Fin (r+1) → ℕ, (∀ a, s a ≤ r*inputDegree F) ∧
      imageClosure (composePolynomialMap
        (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
          (fun a => (s (a,Fin.last r) : ℚ)))) F)=imageClosure F := by
  classical
  obtain ⟨q,hq,hDegree,hGood⟩ := direct_affine_section_certificate F hdim
  obtain ⟨s,hs,hEval⟩ := exists_nat_grid_eval_ne_zero q hq _ hDegree
  refine ⟨s,hs,?_⟩
  apply hGood (fun a => (s a : ℚ))
  simpa only [Rat.cast_natCast] using hEval
lemma inputDegree_affine_restriction_le {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (p : SectionParameter n r) :
    inputDegree (composePolynomialMap (parameterMap p) F) ≤ inputDegree F := by
  classical
  apply max_le (le_max_left _ _)
  apply Finset.sup_le
  intro i hi
  have hSub := totalDegree_eval₂_bounded_general (RingHom.id ℂ) (parameterMap p) 1
    (parameterMap_totalDegree_le p) (F i)
  have hFi : (F i).totalDegree ≤ inputDegree F :=
    (Finset.le_sup (f:=fun a => (F a).totalDegree) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hSub' : (composePolynomialMap (parameterMap p) F i).totalDegree ≤ (F i).totalDegree := by
    simpa only [composePolynomialMap,RingHom.comp_id,one_mul] using hSub
  exact hSub'.trans hFi
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
lemma imageClosure_compose_subset {K : Type} [Field K] {n a m : ℕ}
    (P : PolynomialMap K a n) (F : PolynomialMap K n m) :
    imageClosure (composePolynomialMap P F) ⊆ imageClosure F := by
  apply MvPolynomial.zeroLocus_anti_mono
  apply MvPolynomial.vanishingIdeal_anti_mono
  rintro y ⟨x,rfl⟩
  exact ⟨evaluate P x,(evaluate_composePolynomialMap P F x).symm⟩

lemma polynomialImage_maps_closure {K : Type} [Field K] {n m t : ℕ}
    (F : PolynomialMap K n m) (P : PolynomialMap K m t) :
    evaluate P '' imageClosure F ⊆ imageClosure (composePolynomialMap F P) := by
  rintro y ⟨x,hx,rfl⟩ p hp
  have hvan : MvPolynomial.aeval P p ∈ vanishingIdeal K (Set.range (evaluate F)) := by
    intro z hz
    obtain ⟨u,rfl⟩ := hz
    have hh := hp (evaluate (composePolynomialMap F P) u) (Set.mem_range_self u)
    rw [evaluate_composePolynomialMap] at hh
    exact (evaluation_substitution P p (evaluate F u)).trans hh
  have hh := hx (MvPolynomial.aeval P p) hvan
  exact (evaluation_substitution P p x).symm.trans hh

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def outputProjection {K : Type} [Field K] {m r : ℕ}
    (A : Fin (r+1) × Fin m → K) : PolynomialMap K m (r+1) :=
  fun i => ∑ j, MvPolynomial.C (A (i,j)) * MvPolynomial.X j

lemma outputProjection_composite {K : Type} [Field K] {n m r : ℕ}
    (F : PolynomialMap K n m) (A : Fin (r+1) × Fin m → K) (i : Fin (r+1)) :
    composePolynomialMap F (outputProjection A) i = ∑ j, MvPolynomial.C (A (i,j)) * F j := by
  classical
  simp [composePolynomialMap,outputProjection]


end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma hasAPS_output_projection {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (A : Fin (r+1) × Fin m → ℂ) (h : hasAPS F) :
    hasAPS (fun i => ∑ j, MvPolynomial.C (A (i,j))*F j) := by
  classical
  have hZero : evaluate (outputProjection A) (0 : Affine ℂ m)=0 := by
    funext i
    simp [evaluate,outputProjection]
  have hImage : evaluate (outputProjection A) (0 : Affine ℂ m) ∈
      imageClosure (composePolynomialMap F (outputProjection A)) :=
    polynomialImage_maps_closure F _ ⟨0,h,rfl⟩
  rw [hZero] at hImage
  change (0 : Affine ℂ (r+1)) ∈ imageClosure _
  rw [←funext (outputProjection_composite F A)]
  exact hImage
lemma bounded_output_projection {n m r : ℕ} (F : PolynomialMap ℂ n m)
    (hr : 0 < r) (hrm : r < m)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    ∃ A : Fin (r+1) × Fin m → ℕ,
      (∀ a, A a ≤ (r+1)*(inputDegree F)^r) ∧
      RSCapacity.algDim (imageClosure
        (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j))=((r : ℕ∞) : WithBot ℕ∞) ∧
      (hasAPS F ↔ hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j)) := by
  classical
  obtain ⟨q,hq,hDegree,hGood⟩ := output_projection_nonvanishing_certificate F hr hrm hdim
  obtain ⟨A,hA,hEval⟩ := exists_nat_grid_eval_ne_zero q hq _ hDegree
  refine ⟨A,hA,?_⟩
  apply hGood (fun a => (A a : ℚ))
  simpa only [Rat.cast_natCast] using hEval
lemma hasAPS_iff_all_bounded_full_dimension_projections {n m r : ℕ}
    (F : PolynomialMap ℂ n m) (hr : 0 < r) (hrm : r < m)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞))
    (D : ℕ) (hD : (r+1)*(inputDegree F)^r ≤ D) :
    hasAPS F ↔ ∀ A : Fin (r+1) × Fin m → ℕ, (∀ a, A a ≤ D) →
      RSCapacity.algDim (imageClosure
        (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j))=((r : ℕ∞) : WithBot ℕ∞) →
      hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*F j) := by
  constructor
  · intro h A _ _
    exact hasAPS_output_projection F (fun a => ((A a : ℚ) : ℂ)) h
  · intro h
    obtain ⟨A,hA,hDim,hAPS⟩ := bounded_output_projection F hr hrm hdim
    exact hAPS.mpr (h A (fun a => (hA a).trans hD) hDim)
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma aps_bounded_affine_projection_characterization {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1)) (hr : 0 < r) (hrm : r < m+1)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    let G : (Fin n × Fin (r+1) → ℕ) → PolynomialMap ℂ r (m+1) :=
      fun s => composePolynomialMap
        (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
          (fun a => (s (a,Fin.last r) : ℚ)))) F
    hasAPS F ↔ ∃ s : Fin n × Fin (r+1) → ℕ,
      (∀ a, s a ≤ r*inputDegree F) ∧
      RSCapacity.algDim (imageClosure (G s))=((r : ℕ∞) : WithBot ℕ∞) ∧
      ∀ A : Fin (r+1) × Fin (m+1) → ℕ,
        (∀ a, A a ≤ (r+1)*(inputDegree F)^r) →
        RSCapacity.algDim (imageClosure
          (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*(G s) j))=
            ((r : ℕ∞) : WithBot ℕ∞) →
        hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*(G s) j) := by
  dsimp only
  constructor
  · intro hF
    obtain ⟨s,hs,hClosure⟩ := bounded_direct_affine_section F hdim
    refine ⟨s,hs,?_,?_⟩
    · rw [hClosure]
      exact hdim
    · intro A _ _
      have hRestr : hasAPS (composePolynomialMap
          (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
            (fun a => (s (a,Fin.last r) : ℚ)))) F) := by
        change (0 : Affine ℂ (m+1)) ∈ _
        rw [hClosure]
        exact hF
      exact hasAPS_output_projection _ (fun a => ((A a : ℚ) : ℂ)) hRestr
  · rintro ⟨s,hs,hDim,hAll⟩
    let p : SectionParameter n r :=
      ((fun a j => (s (a,j.castSucc) : ℚ)),(fun a => (s (a,Fin.last r) : ℚ)))
    let G := composePolynomialMap (parameterMap p) F
    have hDegree : inputDegree G ≤ inputDegree F := inputDegree_affine_restriction_le F p
    have hBound : (r+1)*(inputDegree G)^r ≤ (r+1)*(inputDegree F)^r :=
      Nat.mul_le_mul_left (r+1) (Nat.pow_le_pow_left hDegree r)
    have hG : hasAPS G :=
      (hasAPS_iff_all_bounded_full_dimension_projections G hr hrm hDim _ hBound).mpr hAll
    exact imageClosure_compose_subset (parameterMap p) F hG
end APSCounting893.Main
end Component_11

open APSCounting893.Main
theorem solution {n m r : ℕ}
    (F : PolynomialMap ℂ n (m+1)) (hr : 0 < r) (hrm : r < m+1)
    (hdim : RSCapacity.algDim (imageClosure F)=((r : ℕ∞) : WithBot ℕ∞)) :
    let G : (Fin n × Fin (r+1) → ℕ) → PolynomialMap ℂ r (m+1) :=
      fun s i => MvPolynomial.eval₂Hom MvPolynomial.C
        (parameterMap ((fun a j => (s (a,j.castSucc) : ℚ)),
          (fun a => (s (a,Fin.last r) : ℚ)))) (F i)
    hasAPS F ↔ ∃ s : Fin n × Fin (r+1) → ℕ,
      (∀ a, s a ≤ r*inputDegree F) ∧
      RSCapacity.algDim (imageClosure (G s))=((r : ℕ∞) : WithBot ℕ∞) ∧
      ∀ A : Fin (r+1) × Fin (m+1) → ℕ,
        (∀ a, A a ≤ (r+1)*(inputDegree F)^r) →
        RSCapacity.algDim (imageClosure
          (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*(G s) j))=
            ((r : ℕ∞) : WithBot ℕ∞) →
        hasAPS (fun i => ∑ j, MvPolynomial.C ((A (i,j) : ℚ) : ℂ)*(G s) j) := by
  exact aps_bounded_affine_projection_characterization F hr hrm hdim
