-- Prove2me | solution 1 for APSCounting893.Main.sampled_grid_correctness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T09:32:20.514134+00:00
-- url     : https://prove2.me/submissions/44645939-2c28-4c48-a469-b08b460bc5ed

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_af.hex_2d.Def_APSCounting893_Main_SymbolicSampledResultant
import Theorems.hex_5f.hex_e8.Thm_APSCounting893_Main_nested_trailing_grid_success_probability
import Theorems.hex_2b.hex_ad.Thm_APSCounting893_Main_sampling_grid_resource_bound
import Theorems.hex_41.hex_9d.Thm_APSCounting893_Main_symbolic_resultant_criterion
import Theorems.hex_42.hex_d8.Thm_APSCounting893_Main_symbolic_sampled_resultant_degree
import Theorems.hex_78.hex_30.Thm_APSCounting893_Main_symbolic_sampled_resultant_properties
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def positiveRationalGrid (M : ℕ) : Finset ℚ :=
  (Finset.range M).image (fun j : ℕ => (j : ℚ)+1)

lemma positive_rational_grid_card (M : ℕ) : (positiveRationalGrid M).card=M := by
  have hInjective : Function.Injective (fun j : ℕ => (j : ℚ)+1) := by
    intro i j h
    exact_mod_cast (add_right_cancel h : (i : ℚ)=(j : ℚ))
  rw [positiveRationalGrid,Finset.card_image_of_injective _ hInjective,Finset.card_range]

lemma positive_rational_grid_nonempty {M : ℕ} (hM : 0 < M) :
    (positiveRationalGrid M).Nonempty := by
  refine ⟨1,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hM,?_⟩⟩
  simp

noncomputable def positiveRationalGridEquiv (M : ℕ) :
    Fin M ≃ {q : ℚ // q ∈ positiveRationalGrid M} := by
  classical
  apply Equiv.ofBijective (fun i : Fin M =>
    (⟨(i.val : ℚ)+1,Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩⟩ :
      {q : ℚ // q ∈ positiveRationalGrid M}))
  constructor
  · intro i j h
    have hv : (i.val : ℚ)+1=(j.val : ℚ)+1 := congrArg Subtype.val h
    apply Fin.ext
    exact_mod_cast (add_right_cancel hv : (i.val : ℚ)=(j.val : ℚ))
  · intro q
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp q.property
    exact ⟨⟨i,Finset.mem_range.mp hi⟩,Subtype.ext he⟩

lemma positive_rational_grid_equiv_value (M : ℕ) (i : Fin M) :
    (positiveRationalGridEquiv M i).val=(i.val : ℚ)+1 := rfl

lemma positive_grid_function_count {s : ℕ} (M : ℕ)
    (Good : (Fin s → ℚ) → Prop) :
    Set.ncard {theta : Fin s → Fin M | Good (fun i => ((theta i).val : ℚ)+1)} =
      Set.ncard {theta : Fin s → {q : ℚ // q ∈ positiveRationalGrid M} |
        Good (fun i => (theta i).val)} := by
  classical
  let e : (Fin s → Fin M) ≃ (Fin s → {q : ℚ // q ∈ positiveRationalGrid M}) :=
    Equiv.piCongrRight (fun _ => positiveRationalGridEquiv M)
  have hValue (theta : Fin s → Fin M) :
      (fun i => (e theta i).val)=(fun i => ((theta i).val : ℚ)+1) := by
    funext i
    exact positive_rational_grid_equiv_value M (theta i)
  apply Set.ncard_congr (fun theta _ => e theta)
  · intro theta hTheta
    change Good (fun i => (e theta i).val)
    rw [hValue]
    exact hTheta
  · intro theta phi hTheta hPhi hEq
    exact e.injective hEq
  · intro theta hTheta
    refine ⟨e.symm theta,?_,e.apply_symm_apply theta⟩
    change Good (fun i => (((e.symm theta) i).val : ℚ)+1)
    rw [←hValue,e.apply_symm_apply]
    exact hTheta

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma parameter_auxiliary_flatten_specialize {K : Type} [Field K] [Algebra ℚ K]
    (s : ℕ) (theta : Fin s → K)
    (p : MvPolynomial (Fin 4) (MvPolynomial (Fin s) ℚ)) :
    specializeParameters (k:=3) theta (parameterAuxiliaryFlatten s p) =
      MvPolynomial.map (MvPolynomial.eval₂Hom (algebraMap ℚ K) theta) p := by
  let f : MvPolynomial (Fin s) ℚ →+* K :=
    MvPolynomial.eval₂Hom (algebraMap ℚ K) theta
  let spec : MvPolynomial (Fin (s+4)) ℚ →+* MvPolynomial (Fin 4) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ K))
      (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)
  have hCoeff :
      spec.comp (MvPolynomial.rename (fun i : Fin s => i.castAdd 4)).toRingHom =
        MvPolynomial.C.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec,f]
    · intro i
      simp [spec,f]
  have hHom : spec.comp (parameterAuxiliaryFlatten s) = MvPolynomial.map f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,parameterAuxiliaryFlatten,
        MvPolynomial.eval₂Hom_C,MvPolynomial.map_C]
      exact congrArg (fun h : MvPolynomial (Fin s) ℚ →+* MvPolynomial (Fin 4) K => h a) hCoeff
    · intro i
      simp [spec,parameterAuxiliaryFlatten]
  exact congrArg
    (fun h : MvPolynomial (Fin 4) (MvPolynomial (Fin s) ℚ) →+* MvPolynomial (Fin 4) K => h p) hHom

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main


lemma equationWithAux_eq_auxiliaryEquation (F : RawMap) (c alpha : Fin F.n → ℂ)
    (i : Fin (F.n+(F.n+1))) : equationWithAux F c alpha i=auxiliaryEquation F.F c alpha i := by
  unfold equationWithAux affineLineEquations auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F.F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main



lemma perturbedEquation_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1))) :
    perturbedEquation F c alpha degrees i=auxiliaryPerturbedEquation F.F c alpha degrees i := by
  simp only [perturbedEquation,homogenizedEquation,auxiliaryPerturbedEquation,
    equationWithAux_eq_auxiliaryEquation]

lemma resultantFor_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (lambda : Fin (F.n+1) → ℂ) (degrees : Fin (F.n+(F.n+1)) → ℕ) :
    resultantFor F c alpha lambda degrees=auxiliaryResultant F.F c alpha lambda degrees := by
  unfold resultantFor auxiliaryResultant
  apply congrArg (homogeneousResultant _)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    rfl
  · simp only [Fin.lastCases_castSucc,perturbedEquation_eq_auxiliary]

lemma auxiliaryPerturbedEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryPerturbedEquation F c alpha degrees i)=
      auxiliaryPerturbedEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) degrees i := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,auxiliaryEquation_map,
    map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]

lemma homogeneousResultant_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma auxiliaryResultant_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map f (auxiliaryResultant F c alpha lambda degrees)=
      auxiliaryResultant (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) (fun j => f (lambda j)) degrees := by
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma symbolic_sampled_resultant_specialization {K : Type} [Field K] [Algebra ℚ K]
    (I : ReducedCircuit) (theta : Fin (I.n+I.n+(I.n+1)) → K) :
    specializeParameters (k:=3) theta (symbolicSampledResultant I) =
      auxiliaryResultant
        (fun j => MvPolynomial.map (algebraMap ℚ K)
          (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)))
        (fun i => theta ((i.castAdd I.n).castAdd (I.n+1)))
        (fun i => theta ((i.natAdd I.n).castAdd (I.n+1)))
        (fun i => theta (i.natAdd (I.n+I.n))) I.homogenizingDegrees := by
  let f : MvPolynomial (Fin (I.n+I.n+(I.n+1))) ℚ →+* K :=
    MvPolynomial.eval₂Hom (algebraMap ℚ K) theta
  have hC : f.comp MvPolynomial.C = algebraMap ℚ K := by
    ext q
    simp [f]
  have hF (j : Fin (I.n+1)) :
      MvPolynomial.map f (MvPolynomial.map MvPolynomial.C
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))) =
      MvPolynomial.map (algebraMap ℚ K)
        (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j)) := by
    rw [MvPolynomial.map_map,hC]
  unfold symbolicSampledResultant
  rw [parameter_auxiliary_flatten_specialize,auxiliaryResultant_map]
  simp only [symbolicSampleCoordinates,MvPolynomial.eval₂Hom_X']
  congr 1
  funext j
  exact hF j

lemma symbolic_sampled_resultant_integer_specialization (I : ReducedCircuit)
    (theta : SampleTuple I) :
    specializeParameters (k:=3) (fun i => (theta i : ℚ)) (symbolicSampledResultant I) =
      rationalSampledResultant I theta := by
  rw [symbolic_sampled_resultant_specialization]
  simp only [Algebra.algebraMap_self,MvPolynomial.map_id,
    rationalSampledResultant,rationalSampleCoordinates]

end APSCounting893.Main
end Component_5

section Component_6

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma sampled_grid_correctness_bound (I : ReducedCircuit) (M : ℕ) (hM : 0 < M)
    (hGrid : 48*sourceDStar I.n I.rawMap.d ≤ M) :
    (Set.ncard {theta : Fin (I.n+I.n+(I.n+1)) → Fin M |
      MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
        (nestedTrailing [0,1,2] (rationalSampledResultant I
          (fun i => ((theta i).val : ℤ)+1))) = 0 ↔ hasAPS I.rawMap.F} : ℝ) /
      (Fintype.card (Fin (I.n+I.n+(I.n+1)) → Fin M) : ℝ) ≥ 11/12 := by
  classical
  let s := I.n+I.n+(I.n+1)
  let D := sourceDStar I.n I.rawMap.d
  let R := symbolicSampledResultant I
  let B := positiveRationalGrid M
  let test : (Fin s → ℚ) → ℚ := fun theta =>
    MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
      (nestedTrailing [0,1,2] (specializeParameters (k:=3) theta R))
  let actual : (Fin s → Fin M) → ℚ := fun theta =>
    MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
      (nestedTrailing [0,1,2] (rationalSampledResultant I
        (fun i => ((theta i).val : ℤ)+1)))
  let Good : (Fin s → ℚ) → Prop := fun theta => test theta=0 ↔ hasAPS I.rawMap.F
  have hB : B.Nonempty := positive_rational_grid_nonempty hM
  have hBCard : B.card=M := positive_rational_grid_card M
  have hR : R≠0 := (symbolic_sampled_resultant_properties I).1
  have hProb := nested_trailing_grid_success_probability s 3 D R hR
    (symbolic_sampled_resultant_degree I) B hB
  dsimp only at hProb
  rw [←symbolic_resultant_criterion I] at hProb
  have hList : List.ofFn (fun i : Fin 3 => i.castSucc)=[0,1,2] := by decide
  have hProbGood :
      (Set.ncard {theta : Fin s → {q : ℚ // q ∈ B} |
        Good (fun i => (theta i).val)} : ℝ) /
        (Fintype.card (Fin s → {q : ℚ // q ∈ B}) : ℝ) ≥
          1-(4*D : ℝ)/M := by
    simpa only [Good,test,hBCard,hList,show (3+1 : ℕ)=4 from rfl,
      Nat.cast_mul,Nat.cast_ofNat] using hProb
  have hCount := positive_grid_function_count M Good
  have hCardQ : Fintype.card (Fin s → {q : ℚ // q ∈ B})=M^s := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hBCard]
  have hSpecial (theta : Fin s → Fin M) :
      test (fun i => ((theta i).val : ℚ)+1)=actual theta := by
    have hParam : (fun i : Fin s => ((((theta i).val : ℤ)+1 : ℤ) : ℚ)) =
        (fun i : Fin s => ((theta i).val : ℚ)+1) := by
      funext i
      simp
    have h := symbolic_sampled_resultant_integer_specialization I
      (fun i => ((theta i).val : ℤ)+1)
    rw [hParam] at h
    dsimp only [test,actual]
    rw [h]
  have hGoodInput :
      {theta : Fin s → Fin M | Good (fun i => ((theta i).val : ℚ)+1)} =
      {theta : Fin s → Fin M | actual theta=0 ↔ hasAPS I.rawMap.F} := by
    ext theta
    simp only [Set.mem_setOf_eq,Good]
    rw [hSpecial]
  have hTransfer :
      (Set.ncard {theta : Fin s → Fin M | actual theta=0 ↔ hasAPS I.rawMap.F} : ℝ) /
        (M^s : ℝ) ≥ 1-(4*D : ℝ)/M := by
    rw [hCardQ,←hCount,hGoodInput] at hProbGood
    simpa only [Nat.cast_pow] using hProbGood
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hGridReal : (48*D : ℝ) ≤ M := by exact_mod_cast hGrid
  have hError : (4*D : ℝ)/M ≤ 1/12 := by
    apply (div_le_iff₀ hMReal).mpr
    nlinarith
  have hLower : (11/12 : ℝ) ≤ 1-(4*D : ℝ)/M := by linarith
  simpa only [s,actual,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
    hLower.trans hTransfer

lemma sampled_polynomial_grid_correctness (I : ReducedCircuit) :
    let M := 2^polyBound 40 2 I.C.encode.length
    (Set.ncard {theta : Fin (I.n+I.n+(I.n+1)) → Fin M |
      MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
        (nestedTrailing [0,1,2] (rationalSampledResultant I
          (fun i => ((theta i).val : ℤ)+1))) = 0 ↔ hasAPS I.rawMap.F} : ℝ) /
      (Fintype.card (Fin (I.n+I.n+(I.n+1)) → Fin M) : ℝ) ≥ 11/12 := by
  obtain ⟨k,hPower,hGrid,hBits⟩ := sampling_grid_resource_bound I
  apply sampled_grid_correctness_bound I _ (Nat.two_pow_pos _)
  have hSize : samplingGridSize I ≤ 2^polyBound 40 2 I.C.encode.length := by
    rw [hPower]
    exact Nat.pow_le_pow_right (by decide) hBits
  exact hGrid.le.trans hSize

end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution (I : ReducedCircuit) (M : ℕ) (hM : 0 < M)
    (hGrid : 48*sourceDStar I.n I.rawMap.d ≤ M) :
    (Set.ncard {theta : Fin (I.n+I.n+(I.n+1)) → Fin M |
      MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
        (nestedTrailing [0,1,2] (rationalSampledResultant I
          (fun i => ((theta i).val : ℤ)+1))) = 0 ↔ hasAPS I.rawMap.F} : ℝ) /
      (Fintype.card (Fin (I.n+I.n+(I.n+1)) → Fin M) : ℝ) ≥ 11/12 := by
  exact sampled_grid_correctness_bound I M hM hGrid
