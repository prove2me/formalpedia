-- Prove2me | solution 1 for APSCounting893.Main.universal_resultant_coordinate_power
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T22:52:07.144306+00:00
-- url     : https://prove2.me/submissions/d0d9d3e0-5461-4a7a-a4af-1be4d8e9e024

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_df.hex_df.Thm_ResultantVNP_lemma_2_2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Finset
abbrev coordinateDegreeVector {n : ℕ} (d : Fin n → ℕ) (b : ℕ) : Fin (n+1) → ℕ :=
  Fin.lastCases b d
noncomputable def coordinateCoefficientEmbedding {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (v : ResultantVNP.CoeffVar d) : ResultantVNP.CoeffVar (coordinateDegreeVector d b) :=
  ⟨v.1.castSucc,⟨v.2.1.mapDomain Fin.castSucc,by
    rw [←Finsupp.degree_eq_sum,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum,v.2.2]
    simp [coordinateDegreeVector]⟩⟩
lemma coordinateCoefficientEmbedding_injective {n : ℕ} (d : Fin n → ℕ) (b : ℕ) :
    Function.Injective (coordinateCoefficientEmbedding d b) := by
  intro v w h
  obtain ⟨i,e⟩:=v
  obtain ⟨j,f⟩:=w
  have hij : i.castSucc=j.castSucc:=congrArg Sigma.fst h
  have hij' : i=j:=Fin.castSucc_injective n hij
  subst j
  have hef : e.1.mapDomain Fin.castSucc=f.1.mapDomain Fin.castSucc :=
    congrArg (fun v : ResultantVNP.CoeffVar (coordinateDegreeVector d b)=>v.2.1) h
  have hef' : e.1=f.1:=Finsupp.mapDomain_injective (Fin.castSucc_injective n) hef
  exact congrArg (Sigma.mk i) (Subtype.ext hef')
noncomputable def resultantGenericForm {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommSemiring R]
    (i : Fin n) : MvPolynomial (Fin n) (MvPolynomial (ResultantVNP.CoeffVar d) R) :=
  ∑ e : {e : Fin n →₀ ℕ // ∑ j,e j=d i},monomial e.1 (X ⟨i,e⟩)
lemma resultantGenericForm_coeff {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommSemiring R]
    (i : Fin n) (e : Fin n →₀ ℕ) :
    (resultantGenericForm d R i).coeff e=
      if h : ∑ j,e j=d i then X ⟨i,⟨e,h⟩⟩ else 0 := by
  classical
  unfold resultantGenericForm
  rw [coeff_sum]
  by_cases he : ∑ j,e j=d i
  · rw [dif_pos he]
    rw [sum_eq_single (⟨e,he⟩ : {e : Fin n →₀ ℕ // ∑ j,e j=d i})]
    · simp
    · intro f hf hfe
      have hNe : f.1≠e:=fun hh=>hfe (Subtype.ext hh)
      simp [coeff_monomial,hNe]
    · simp
  · rw [dif_neg he]
    apply sum_eq_zero
    intro f hf
    have hNe : f.1≠e:=fun hh=>he (hh ▸ f.2)
    simp [coeff_monomial,hNe]
lemma resultantGenericForm_homogeneous {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommSemiring R]
    (i : Fin n) : (resultantGenericForm d R i).IsHomogeneous (d i) := by
  classical
  apply IsHomogeneous.sum
  intro e he
  exact isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum];exact e.2)
lemma resultantGenericForm_coefficient_homogeneous {n : ℕ} (d : Fin n → ℕ)
    (R : Type) [CommSemiring R] (i : Fin n) (e : Fin n →₀ ℕ) :
    ((resultantGenericForm d R i).coeff e).IsHomogeneous 1 := by
  rw [resultantGenericForm_coeff]
  split_ifs
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _
lemma resultantGenericForm_eval {n : ℕ} (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → ℂ)
    (i : Fin n) :
    MvPolynomial.map (MvPolynomial.eval c) (resultantGenericForm d ℂ i)=ResultantVNP.form d c i := by
  classical
  simp only [resultantGenericForm,ResultantVNP.form,map_sum,map_monomial,eval_X]
lemma resultantGenericForm_restrict {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommSemiring R] (i : Fin n) :
    MvPolynomial.killCompl (Fin.castSucc_injective n)
      (resultantGenericForm (coordinateDegreeVector d b) R i.castSucc)=
      MvPolynomial.map (MvPolynomial.rename (coordinateCoefficientEmbedding d b)).toRingHom
        (resultantGenericForm d R i) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_killCompl,MvPolynomial.coeff_map,resultantGenericForm_coeff,
    resultantGenericForm_coeff]
  have hDeg : ∑ j : Fin (n+1),(e.mapDomain Fin.castSucc) j=∑ j : Fin n,e j := by
    rw [←Finsupp.degree_eq_sum,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum]
  simp only [hDeg,coordinateDegreeVector,Fin.lastCases_castSucc]
  split_ifs with h
  · change _ = MvPolynomial.rename (coordinateCoefficientEmbedding d b) (X ⟨i,⟨e,h⟩⟩)
    rw [MvPolynomial.rename_X]
    rfl
  · simp only [map_zero]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
noncomputable def resultantCoefficientForm {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (i : Fin n) :
    MvPolynomial (Fin n) R :=
  ∑ e : {e : Fin n →₀ ℕ // ∑ j,e j=d i},monomial e.1 (c ⟨i,e⟩)
lemma resultantCoefficientForm_homogeneous {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (i : Fin n) :
    (resultantCoefficientForm d c i).IsHomogeneous (d i) := by
  classical
  apply IsHomogeneous.sum
  intro e he
  exact isHomogeneous_monomial _ (by rw [Finsupp.degree_eq_sum];exact e.2)
lemma resultantCoefficientForm_reconstruct {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (F : Fin n → MvPolynomial (Fin n) R)
    (hF : ∀ i,(F i).IsHomogeneous (d i)) (i : Fin n) :
    resultantCoefficientForm d (fun v=>(F v.1).coeff v.2.1) i=F i := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [resultantCoefficientForm,coeff_sum]
  by_cases he : ∑ j,e j=d i
  · rw [sum_eq_single (⟨e,he⟩ : {e : Fin n →₀ ℕ // ∑ j,e j=d i})]
    · simp
    · intro v hv hNe
      have hNe' : v.1≠e:=fun h=>hNe (Subtype.ext h)
      simp [coeff_monomial,hNe']
    · simp
  · rw [(hF i).coeff_eq_zero (by simpa only [Finsupp.degree_eq_sum] using he)]
    apply sum_eq_zero
    intro v hv
    have hNe : v.1≠e:=fun h=>he (h ▸ v.2)
    simp [coeff_monomial,hNe]
lemma resultantGenericForm_map_eval {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.eval c) (resultantGenericForm d R i)=
      resultantCoefficientForm d c i := by
  classical
  simp only [resultantGenericForm,resultantCoefficientForm,map_sum,map_monomial,eval_X]
lemma resultantGenericForm_map_base {n : ℕ} {R S : Type} [CommSemiring R] [CommSemiring S]
    (d : Fin n → ℕ) (f : R →+* S) (i : Fin n) :
    MvPolynomial.map (MvPolynomial.map f) (resultantGenericForm d R i)=resultantGenericForm d S i := by
  classical
  simp only [resultantGenericForm,map_sum,map_monomial,map_X]
lemma homogeneousResultant_map_light {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i=>MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hCast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hCast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
lemma normalized_polynomial_power {K σ : Type} [Field K] [IsAlgClosed K] [Finite σ]
    {P Q : MvPolynomial σ K}
    (hP : Irreducible P) (hz : ∀ x : σ → K,eval x Q=0 → eval x P=0)
    (delta : σ → K) (hDeltaP : eval delta P=1) (hDeltaQ : eval delta Q=1) :
    ∃ m : ℕ,Q=P^m := by
  classical
  let I : Ideal (MvPolynomial σ K):=Ideal.span {Q}
  have hmem : P ∈ vanishingIdeal K (zeroLocus K I) := by
    intro x hx
    rw [aeval_eq_eval]
    apply hz
    have h:=hx Q (Ideal.subset_span (by simp : Q ∈ ({Q} : Set _)))
    simpa only [aeval_eq_eval] using h
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨r,hr⟩:=hmem
  have hPrime : Prime P:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
  obtain ⟨m,hm,hAssoc⟩:=(dvd_prime_pow hPrime r).mp (Ideal.mem_span_singleton.mp hr)
  obtain ⟨u,hu⟩:=hAssoc.symm
  obtain ⟨a,haUnit,ha⟩:=isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hEq : Q=C a*P^m := by simpa [ha,mul_comm] using hu.symm
  have hOne : a=1 := by simpa [hEq,hDeltaP] using hDeltaQ
  exact ⟨m,by simp [hEq,hOne]⟩
lemma homogeneous_aeval_of_weighted {σ τ R : Type} [CommSemiring R]
    {P : MvPolynomial σ R} {w : σ → ℕ} {D : ℕ}
    (hP : P.IsWeightedHomogeneous w D) (f : σ → MvPolynomial τ R)
    (hf : ∀ i,(f i).IsHomogeneous (w i)) : (aeval f P).IsHomogeneous D := by
  classical
  rw [←P.support_sum_monomial_coeff,map_sum]
  apply IsHomogeneous.sum
  intro mu hmu
  rw [aeval_monomial]
  have hProd : (mu.prod fun i e=>f i^e).IsHomogeneous (Finsupp.weight w mu) := by
    have h:=IsHomogeneous.prod mu.support (fun i=>f i^mu i)
      (fun i=>w i*mu i) (fun i _=>(hf i).pow (mu i))
    simpa [Finsupp.prod,Finsupp.weight_apply,Finsupp.sum,mul_comm] using h
  have h:=(isHomogeneous_C τ (P.coeff mu)).mul hProd
  simpa [hP (mem_support_iff.mp hmu)] using h
lemma weighted_homogeneous_by_blocks {σ R : Type} [Fintype σ] [CommSemiring R] {n : ℕ}
    (row : σ → Fin n) (p : MvPolynomial σ R) (delta w : Fin n → ℕ)
    (hBlocks : ∀ i,p.IsWeightedHomogeneous (fun v=>if row v=i then 1 else 0) (delta i)) :
    p.IsWeightedHomogeneous (fun v=>w (row v)) (∑ i,w i*delta i) := by
  classical
  intro mu hmu
  have hb (i : Fin n) : Finsupp.weight (fun v=>if row v=i then 1 else 0) mu=delta i:=hBlocks i hmu
  calc
    _ = ∑ v,mu v*w (row v) := by simp only [Finsupp.weight_eq_sum,smul_eq_mul]
    _ = ∑ v : σ,∑ i : Fin n,w i*(mu v*(if row v=i then 1 else 0)) := by simp [mul_comm]
    _ = ∑ i : Fin n,w i*Finsupp.weight (fun v=>if row v=i then 1 else 0) mu := by
      rw [sum_comm]
      simp only [Finsupp.weight_eq_sum,smul_eq_mul,mul_sum]
    _ = _ := by simp_rw [hb]
lemma prime_rename_of_injective {K σ τ : Type} [Field K] {P : MvPolynomial σ K}
    (hP : Prime P) (f : σ → τ) (hf : Function.Injective f) : Prime (rename f P) := by
  classical
  let E : σ ≃ Set.range f:=Equiv.ofInjective f hf
  have hIrr:=(hP.irreducible.map (renameEquiv K E).toMulEquiv)
  have hPrime : Prime (rename E P):=UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have h:=(prime_rename_iff (Set.range f)).mpr hPrime
  change Prime (rename Subtype.val (rename E P)) at h
  rw [rename_rename] at h
  exact h
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def universalResultantSystem : ResultantVNP.ResultantSystem where
  res:=universalResultant
  spec:=by
    intro n d hn hd
    cases n with
    | zero => omega
    | succ n => exact Classical.epsilon_spec (normalized_resultant_foundation d hd).1

lemma universalResultant_homogeneous {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).IsHomogeneous (∑ i,∏ j ∈ Finset.univ.erase i,d j) :=
  (ResultantVNP.lemma_2_2 universalResultantSystem (by omega) d hd).2.2.1

lemma universalResultant_totalDegree_le {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).totalDegree ≤ ∑ i,∏ j ∈ Finset.univ.erase i,d j := by
  have hh:=universalResultant_homogeneous d hd
  exact hh.totalDegree_le

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
lemma weighted_homogeneous_map {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) (w : σ → ℕ) (D : ℕ)
    (h : p.IsWeightedHomogeneous w D) :
    (MvPolynomial.map f p).IsWeightedHomogeneous w D := by
  intro e he
  apply h
  intro hZero
  apply he
  rw [coeff_map,hZero,map_zero]
lemma universalResultant_weighted_rows {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd : ∀ i,0 < d i) (R : Type) [CommRing R] (w : Fin n → ℕ) :
    (MvPolynomial.map (Int.castRingHom R) (universalResultant d)).IsWeightedHomogeneous
      (fun v=>w v.1) (∑ i,w i*(∏ j ∈ Finset.univ.erase i,d j)) := by
  apply weighted_homogeneous_by_blocks (fun v : ResultantVNP.CoeffVar d=>v.1)
  intro i
  exact weighted_homogeneous_map (Int.castRingHom R) _ _ _
    ((ResultantVNP.lemma_2_2 universalResultantSystem hn d hd).1 i)
lemma coordinate_degree_product {n : ℕ} (d : Fin n → ℕ) (b : ℕ) :
    (∏ j : Fin (n+1),coordinateDegreeVector d b j)=(∏ j : Fin n,d j)*b := by
  rw [Fin.prod_univ_castSucc]
  simp only [coordinateDegreeVector,Fin.lastCases_castSucc,Fin.lastCases_last]
lemma coordinate_erased_degree_product {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hd : ∀ j,0 < d j) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i.castSucc,coordinateDegreeVector d b j)=
      b*(∏ j ∈ Finset.univ.erase i,d j) := by
  classical
  have hBig:=Finset.prod_erase_mul (Finset.univ : Finset (Fin (n+1)))
    (coordinateDegreeVector d b) (Finset.mem_univ i.castSucc)
  have hSmall:=Finset.prod_erase_mul (Finset.univ : Finset (Fin n)) d (Finset.mem_univ i)
  simp only [coordinateDegreeVector,Fin.lastCases_castSucc] at hBig
  apply Nat.eq_of_mul_eq_mul_right (hd i)
  calc
    _ = ∏ j : Fin (n+1),coordinateDegreeVector d b j := hBig
    _ = (∏ j : Fin n,d j)*b := coordinate_degree_product d b
    _ = _ := by rw [←hSmall];ring
lemma coordinate_other_block_degree {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hd : ∀ j,0 < d j) :
    (∑ i : Fin (n+1),(if i=Fin.last n then 0 else 1)*
      (∏ j ∈ Finset.univ.erase i,coordinateDegreeVector d b j))=
        b*(∑ i : Fin n,∏ j ∈ Finset.univ.erase i,d j) := by
  classical
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last,ite_false,one_mul,ite_true,zero_mul,add_zero]
  simp_rw [coordinate_erased_degree_product d b hd]
  rw [Finset.mul_sum]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
noncomputable def coordinateGenericSystem {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] : Fin (n+1) →
      MvPolynomial (Fin (n+1)) (MvPolynomial (ResultantVNP.CoeffVar (coordinateDegreeVector d b)) R) :=
  Fin.lastCases (X (Fin.last n)^b)
    (fun i=>resultantGenericForm (coordinateDegreeVector d b) R i.castSucc)
noncomputable def coordinateResultantPolynomial {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] :
    MvPolynomial (ResultantVNP.CoeffVar (coordinateDegreeVector d b)) R :=
  homogeneousResultant (coordinateDegreeVector d b) (coordinateGenericSystem d b R)
lemma coordinateGenericSystem_homogeneous {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] (i : Fin (n+1)) :
    (coordinateGenericSystem d b R i).IsHomogeneous (coordinateDegreeVector d b i) := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa only [coordinateGenericSystem,coordinateDegreeVector,Fin.lastCases_last] using
      isHomogeneous_X_pow (Fin.last n) b
  · simpa only [coordinateGenericSystem,coordinateDegreeVector,Fin.lastCases_castSucc] using
      resultantGenericForm_homogeneous (coordinateDegreeVector d b) R j.castSucc
lemma coordinateGenericSystem_coefficient_homogeneous {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] (i : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) :
    ((coordinateGenericSystem d b R i).coeff e).IsHomogeneous (if i=Fin.last n then 0 else 1) := by
  classical
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [coordinateGenericSystem,Fin.lastCases_last,ite_true,coeff_X_pow]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  · simpa only [coordinateGenericSystem,Fin.lastCases_castSucc,Fin.castSucc_ne_last,ite_false] using
      resultantGenericForm_coefficient_homogeneous (coordinateDegreeVector d b) R j.castSucc e
lemma coordinateGenericSystem_map_base {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin (n+1)) :
    MvPolynomial.map (MvPolynomial.map f) (coordinateGenericSystem d b R i)=
      coordinateGenericSystem d b S i := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [coordinateGenericSystem,Fin.lastCases_last,map_pow,map_X]
  · simp only [coordinateGenericSystem,Fin.lastCases_castSucc,resultantGenericForm_map_base]
lemma coordinateResultantPolynomial_map_base {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (coordinateResultantPolynomial d b R)=coordinateResultantPolynomial d b S := by
  unfold coordinateResultantPolynomial
  rw [homogeneousResultant_map_light]
  apply congrArg (homogeneousResultant (coordinateDegreeVector d b))
  funext i
  exact coordinateGenericSystem_map_base d b f i
lemma coordinateResultantPolynomial_eval {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    {R : Type} [CommRing R] (c : ResultantVNP.CoeffVar (coordinateDegreeVector d b) → R) :
    MvPolynomial.eval c (coordinateResultantPolynomial d b R)=
      homogeneousResultant (coordinateDegreeVector d b)
        (Fin.lastCases (X (Fin.last n)^b)
          (fun i=>resultantCoefficientForm (coordinateDegreeVector d b) c i.castSucc)) := by
  unfold coordinateResultantPolynomial
  rw [homogeneousResultant_map_light]
  apply congrArg (homogeneousResultant (coordinateDegreeVector d b))
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [coordinateGenericSystem,Fin.lastCases_last,map_pow,map_X]
  · simp only [coordinateGenericSystem,Fin.lastCases_castSucc,resultantGenericForm_map_eval]
lemma coordinateResultantPolynomial_homogeneous {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hd : ∀ i,0 < d i) (hb : 0 < b) (R : Type) [CommRing R] :
    (coordinateResultantPolynomial d b R).IsHomogeneous
      (b*(∑ i : Fin n,∏ j ∈ Finset.univ.erase i,d j)) := by
  classical
  let D:=coordinateDegreeVector d b
  have hD : ∀ i,0 < D i := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [D,coordinateDegreeVector,Fin.lastCases_last] using hb
    · simpa only [D,coordinateDegreeVector,Fin.lastCases_castSucc] using hd j
  have hW:=universalResultant_weighted_rows (by omega : 0 < n+1) D hD R
    (fun i=>if i=Fin.last n then 0 else 1)
  have hHom:=homogeneous_aeval_of_weighted hW
    (fun v : ResultantVNP.CoeffVar D=>(coordinateGenericSystem d b R v.1).coeff v.2.1)
    (fun v=>coordinateGenericSystem_coefficient_homogeneous d b R v.1 v.2.1)
  rw [coordinate_other_block_degree d b hd] at hHom
  have hCast : (algebraMap R (MvPolynomial (ResultantVNP.CoeffVar D) R)).comp
      (Int.castRingHom R)=Int.castRingHom (MvPolynomial (ResultantVNP.CoeffVar D) R) := by
    ext z
    simp
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_map,hCast] at hHom
  exact hHom
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def resultantDiagonalPoint {n : ℕ} (d : Fin n → ℕ) (R : Type) [CommRing R]
    (v : ResultantVNP.CoeffVar d) : R :=
  if v.2.1=Finsupp.single v.1 (d v.1) then 1 else 0
lemma eval_universalResultant_diagonal {n : ℕ} (d : Fin n → ℕ) (hn : 0 < n)
    (hd : ∀ i,0 < d i) (R : Type) [CommRing R] :
    MvPolynomial.eval (resultantDiagonalPoint d R)
      (MvPolynomial.map (Int.castRingHom R) (universalResultant d))=1 := by
  classical
  have h:=congrArg (Int.castRingHom R) ((universalResultantSystem.spec d hn hd).2.1)
  rw [MvPolynomial.map_eval] at h
  rw [MvPolynomial.eval_map]
  change MvPolynomial.eval₂ (Int.castRingHom R)
    (fun v : ResultantVNP.CoeffVar d=>if v.2.1=Finsupp.single v.1 (d v.1) then (1 : R) else 0)
    (universalResultant d)=1
  simpa [Function.comp_def,universalResultantSystem] using h
lemma resultantCoefficientForm_diagonal {n : ℕ} (d : Fin n → ℕ)
    (R : Type) [CommRing R] (i : Fin n) :
    resultantCoefficientForm d (resultantDiagonalPoint d R) i=(MvPolynomial.X i)^d i := by
  classical
  have hCoeff : (fun v : ResultantVNP.CoeffVar d=>
      (MvPolynomial.X v.1^d v.1 : MvPolynomial (Fin n) R).coeff v.2.1)=resultantDiagonalPoint d R := by
    funext v
    simp only [resultantDiagonalPoint,MvPolynomial.coeff_X_pow,eq_comm]
  rw [←hCoeff]
  exact resultantCoefficientForm_reconstruct d (fun i=>MvPolynomial.X i^d i)
    (fun i=>MvPolynomial.isHomogeneous_X_pow i (d i)) i
lemma homogeneousResultant_pure_powers_light {n : ℕ} (d : Fin n → ℕ) (hn : 0 < n)
    (hd : ∀ i,0 < d i) (R : Type) [CommRing R] :
    homogeneousResultant d (fun i=>(MvPolynomial.X i : MvPolynomial (Fin n) R)^d i)=1 := by
  classical
  have h:=eval_universalResultant_diagonal d hn hd R
  rw [MvPolynomial.eval_map] at h
  unfold homogeneousResultant
  convert h using 1
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  simp only [resultantDiagonalPoint,MvPolynomial.coeff_X_pow,eq_comm]
lemma coordinateDiagonalPoint_comp {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] :
    resultantDiagonalPoint (coordinateDegreeVector d b) R ∘ coordinateCoefficientEmbedding d b=
      resultantDiagonalPoint d R := by
  classical
  funext v
  have hEq :
      (v.2.1.mapDomain Fin.castSucc=Finsupp.single v.1.castSucc (d v.1)) ↔
        v.2.1=Finsupp.single v.1 (d v.1) := by
    rw [←Finsupp.mapDomain_single]
    exact (Finsupp.mapDomain_injective (Fin.castSucc_injective n)).eq_iff
  simp only [Function.comp_apply,resultantDiagonalPoint,coordinateCoefficientEmbedding,
    coordinateDegreeVector,Fin.lastCases_castSucc,hEq]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
lemma resultantCoefficientForm_coeff {n : ℕ} {R : Type} [CommSemiring R]
    (d : Fin n → ℕ) (c : ResultantVNP.CoeffVar d → R) (v : ResultantVNP.CoeffVar d) :
    (resultantCoefficientForm d c v.1).coeff v.2.1=c v := by
  classical
  unfold resultantCoefficientForm
  rw [coeff_sum,sum_eq_single v.2]
  · simp
  · intro e he hNe
    have hNe' : e.1≠v.2.1:=fun h=>hNe (Subtype.ext h)
    simp [coeff_monomial,hNe']
  · simp
lemma homogeneousResultant_complex_zero_iff {n : ℕ} (d : Fin n → ℕ) (hn : 0 < n)
    (hd : ∀ i,0 < d i) (G : Fin n → MvPolynomial (Fin n) ℂ)
    (hG : ∀ i,(G i).IsHomogeneous (d i)) :
    homogeneousResultant d G=0 ↔ ∃ x : Fin n → ℂ,x≠0 ∧ ∀ i,MvPolynomial.eval x (G i)=0 := by
  have h:=(universalResultantSystem.spec d hn hd).1 (fun v=>(G v.1).coeff v.2.1)
  have hForms : ResultantVNP.form d (fun v=>(G v.1).coeff v.2.1)=G := by
    funext i
    exact resultantCoefficientForm_reconstruct d G hG i
  rw [hForms] at h
  simpa only [homogeneousResultant,MvPolynomial.eval_map,universalResultantSystem] using h
noncomputable def coordinateSmallerResultantPolynomial {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (R : Type) [CommRing R] :
    MvPolynomial (ResultantVNP.CoeffVar (coordinateDegreeVector d b)) R :=
  MvPolynomial.rename (coordinateCoefficientEmbedding d b)
    (MvPolynomial.map (Int.castRingHom R) (universalResultant d))
lemma coordinateSmallerResultantPolynomial_eval {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    {R : Type} [CommRing R] (c : ResultantVNP.CoeffVar (coordinateDegreeVector d b) → R) :
    MvPolynomial.eval c (coordinateSmallerResultantPolynomial d b R)=
      homogeneousResultant d (resultantCoefficientForm d (c ∘ coordinateCoefficientEmbedding d b)) := by
  unfold coordinateSmallerResultantPolynomial homogeneousResultant
  rw [MvPolynomial.eval_rename,MvPolynomial.eval_map]
  simp only [resultantCoefficientForm_coeff]
lemma coordinateSmallerResultantPolynomial_prime {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) :
    Prime (coordinateSmallerResultantPolynomial d b ℂ) := by
  have hIrr:=(universalResultantSystem.spec d hn hd).2.2
  have hPrime : Prime (MvPolynomial.map (Int.castRingHom ℂ) (universalResultant d)):=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  exact prime_rename_of_injective hPrime _ (coordinateCoefficientEmbedding_injective d b)
lemma coordinateSmallerResultantPolynomial_homogeneous {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) :
    (coordinateSmallerResultantPolynomial d b ℂ).IsHomogeneous
      (∑ i,∏ j ∈ Finset.univ.erase i,d j) := by
  have h:=(ResultantVNP.lemma_2_2 universalResultantSystem hn d hd).2.2.1
  exact (h.map (Int.castRingHom ℂ)).rename_isHomogeneous
lemma coordinateSmallerResultantPolynomial_diagonal {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) :
    MvPolynomial.eval (resultantDiagonalPoint (coordinateDegreeVector d b) ℂ)
      (coordinateSmallerResultantPolynomial d b ℂ)=1 := by
  unfold coordinateSmallerResultantPolynomial
  rw [MvPolynomial.eval_rename,coordinateDiagonalPoint_comp]
  exact eval_universalResultant_diagonal d hn hd ℂ
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial
lemma eval_kill_last {R : Type} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → R) :
    MvPolynomial.eval x (MvPolynomial.killCompl (Fin.castSucc_injective n) p)=
      MvPolynomial.eval (Fin.lastCases 0 x) p := by
  have h : (MvPolynomial.eval x).comp (MvPolynomial.killCompl (Fin.castSucc_injective n)).toRingHom=
      MvPolynomial.eval (Fin.lastCases 0 x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      change MvPolynomial.eval x (MvPolynomial.killCompl (Fin.castSucc_injective n) (X i))=_
      rw [MvPolynomial.eval_X]
      refine Fin.lastCases ?_ (fun j=>?_) i
      · have hNot : Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n+1)) := by
          rintro ⟨j,hj⟩
          exact Fin.castSucc_ne_last j hj
        simp only [MvPolynomial.killCompl,MvPolynomial.aeval_X,dif_neg hNot,map_zero,Fin.lastCases_last]
      · have hh:=MvPolynomial.killCompl_rename_app (Fin.castSucc_injective n) (X j : MvPolynomial (Fin n) R)
        rw [MvPolynomial.rename_X] at hh
        rw [hh,MvPolynomial.eval_X,Fin.lastCases_castSucc]
  exact RingHom.congr_fun h p
lemma resultantCoefficientForm_restrict {n : ℕ} {R : Type} [CommRing R]
    (d : Fin n → ℕ) (b : ℕ) (c : ResultantVNP.CoeffVar (coordinateDegreeVector d b) → R)
    (i : Fin n) :
    MvPolynomial.killCompl (Fin.castSucc_injective n)
      (resultantCoefficientForm (coordinateDegreeVector d b) c i.castSucc)=
        resultantCoefficientForm d (c ∘ coordinateCoefficientEmbedding d b) i := by
  have hh:=congrArg (MvPolynomial.map (MvPolynomial.eval c))
    (resultantGenericForm_restrict d b R i)
  rw [←MvPolynomial.killCompl_map,resultantGenericForm_map_eval,MvPolynomial.map_map] at hh
  have hComp : (MvPolynomial.eval c).comp
      (MvPolynomial.rename (coordinateCoefficientEmbedding d b)).toRingHom=
        MvPolynomial.eval (c ∘ coordinateCoefficientEmbedding d b) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.eval c (MvPolynomial.rename (coordinateCoefficientEmbedding d b) p)=_
    exact MvPolynomial.eval_rename (coordinateCoefficientEmbedding d b) c p
  rw [hComp,resultantGenericForm_map_eval] at hh
  exact hh
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial Finset
lemma coordinateResultantPolynomial_diagonal {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hd : ∀ i,0 < d i) (hb : 0 < b) :
    MvPolynomial.eval (resultantDiagonalPoint (coordinateDegreeVector d b) ℂ)
      (coordinateResultantPolynomial d b ℂ)=1 := by
  classical
  rw [coordinateResultantPolynomial_eval]
  have hSys :
      Fin.lastCases (X (Fin.last n)^b)
        (fun i=>resultantCoefficientForm (coordinateDegreeVector d b)
          (resultantDiagonalPoint (coordinateDegreeVector d b) ℂ) i.castSucc)=
      (fun i : Fin (n+1)=>(X i : MvPolynomial (Fin (n+1)) ℂ)^coordinateDegreeVector d b i) := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [coordinateDegreeVector,Fin.lastCases_last]
    · simp only [coordinateDegreeVector,Fin.lastCases_castSucc,resultantCoefficientForm_diagonal]
  rw [hSys]
  apply homogeneousResultant_pure_powers_light _ (by omega)
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simpa only [coordinateDegreeVector,Fin.lastCases_last] using hb
  · simpa only [coordinateDegreeVector,Fin.lastCases_castSucc] using hd j
lemma coordinateResultantPolynomial_zero_implies_smaller {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b)
    (c : ResultantVNP.CoeffVar (coordinateDegreeVector d b) → ℂ)
    (hZero : MvPolynomial.eval c (coordinateResultantPolynomial d b ℂ)=0) :
    MvPolynomial.eval c (coordinateSmallerResultantPolynomial d b ℂ)=0 := by
  classical
  let D:=coordinateDegreeVector d b
  have hD : ∀ i,0 < D i := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [D,coordinateDegreeVector,Fin.lastCases_last] using hb
    · simpa only [D,coordinateDegreeVector,Fin.lastCases_castSucc] using hd j
  let G : Fin (n+1) → MvPolynomial (Fin (n+1)) ℂ:=
    Fin.lastCases (X (Fin.last n)^b) (fun i=>resultantCoefficientForm D c i.castSucc)
  have hG : ∀ i,(G i).IsHomogeneous (D i) := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [G,D,coordinateDegreeVector,Fin.lastCases_last] using
        isHomogeneous_X_pow (Fin.last n) b
    · simpa only [G,Fin.lastCases_castSucc] using resultantCoefficientForm_homogeneous D c j.castSucc
  rw [coordinateResultantPolynomial_eval] at hZero
  obtain ⟨x,hx,hRoots⟩:=(homogeneousResultant_complex_zero_iff D (by omega) hD G hG).mp hZero
  have hLast : x (Fin.last n)=0 := by
    apply eq_zero_of_pow_eq_zero (n:=b)
    simpa only [G,Fin.lastCases_last,map_pow,eval_X] using hRoots (Fin.last n)
  let y : Fin n → ℂ:=fun i=>x i.castSucc
  have hy : y≠0 := by
    intro hY
    apply hx
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact hLast
    · exact congrFun hY j
  have hX : Fin.lastCases (0 : ℂ) y=x := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.lastCases_last] using hLast.symm
    · simp only [Fin.lastCases_castSucc,y]
  rw [coordinateSmallerResultantPolynomial_eval]
  apply (homogeneousResultant_complex_zero_iff d hn hd _
    (resultantCoefficientForm_homogeneous d (c ∘ coordinateCoefficientEmbedding d b))).mpr
  refine ⟨y,hy,?_⟩
  intro i
  rw [←resultantCoefficientForm_restrict d b c i,eval_kill_last,hX]
  simpa only [G,Fin.lastCases_castSucc] using hRoots i.castSucc
lemma coordinateResultantPolynomial_power_complex {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b) :
    coordinateResultantPolynomial d b ℂ=(coordinateSmallerResultantPolynomial d b ℂ)^b := by
  classical
  let P:=coordinateSmallerResultantPolynomial d b ℂ
  let Q:=coordinateResultantPolynomial d b ℂ
  let delta:=resultantDiagonalPoint (coordinateDegreeVector d b) ℂ
  have hP:=(coordinateSmallerResultantPolynomial_prime d b hn hd).irreducible
  have hDP : eval delta P=1:=coordinateSmallerResultantPolynomial_diagonal d b hn hd
  have hDQ : eval delta Q=1:=coordinateResultantPolynomial_diagonal d b hd hb
  obtain ⟨m,hm⟩:=normalized_polynomial_power hP
    (coordinateResultantPolynomial_zero_implies_smaller d b hn hd hb) delta hDP hDQ
  have hP0 : P≠0:=by intro h;simp only [h,map_zero] at hDP;exact zero_ne_one hDP
  have hQ0 : Q≠0:=by intro h;simp only [h,map_zero] at hDQ;exact zero_ne_one hDQ
  have hPhom:=coordinateSmallerResultantPolynomial_homogeneous d b hn hd
  have hQhom:=coordinateResultantPolynomial_homogeneous d b hd hb ℂ
  have hDegree:=congrArg MvPolynomial.totalDegree hm
  rw [hQhom.totalDegree hQ0,(hPhom.pow m).totalDegree (pow_ne_zero _ hP0)] at hDegree
  let S:=∑ i : Fin n,∏ j ∈ Finset.univ.erase i,d j
  have hS : 0 < S := by
    let i : Fin n:=⟨0,hn⟩
    have hProd : 0 < ∏ j ∈ Finset.univ.erase i,d j:=Finset.prod_pos (fun j hj=>hd j)
    exact hProd.trans_le (Finset.single_le_sum (f:=fun i : Fin n=>∏ j ∈ Finset.univ.erase i,d j)
      (fun j hj=>Nat.zero_le _) (Finset.mem_univ i))
  have hM : m=b := by
    apply Nat.eq_of_mul_eq_mul_left hS
    change b*S=S*m at hDegree
    exact hDegree.symm.trans (Nat.mul_comm b S)
  simpa only [hM] using hm
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
lemma coordinateSmallerResultantPolynomial_map_base {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (coordinateSmallerResultantPolynomial d b R)=
      coordinateSmallerResultantPolynomial d b S := by
  unfold coordinateSmallerResultantPolynomial
  rw [MvPolynomial.map_rename,MvPolynomial.map_map]
  have hCast : f.comp (Int.castRingHom R)=Int.castRingHom S := by ext z;simp
  rw [hCast]
lemma coordinateResultantPolynomial_power_integer {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b) :
    coordinateResultantPolynomial d b ℤ=(coordinateSmallerResultantPolynomial d b ℤ)^b := by
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [coordinateResultantPolynomial_map_base,map_pow,coordinateSmallerResultantPolynomial_map_base]
  exact coordinateResultantPolynomial_power_complex d b hn hd hb
lemma coordinateResultantPolynomial_power {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b) (R : Type) [CommRing R] :
    coordinateResultantPolynomial d b R=(coordinateSmallerResultantPolynomial d b R)^b := by
  have h:=congrArg (MvPolynomial.map (Int.castRingHom R))
    (coordinateResultantPolynomial_power_integer d b hn hd hb)
  rw [coordinateResultantPolynomial_map_base,map_pow,coordinateSmallerResultantPolynomial_map_base] at h
  exact h
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
lemma universal_resultant_coordinate_power_proof
    {R : Type} [CommRing R] {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b)
    (F : Fin n → MvPolynomial (Fin (n+1)) R)
    (hF : ∀ i,(F i).IsHomogeneous (d i)) :
    homogeneousResultant (Fin.lastCases b d)
      (Fin.lastCases (MvPolynomial.X (Fin.last n)^b) F)=
    (homogeneousResultant d
      (fun i=>MvPolynomial.killCompl (Fin.castSucc_injective n) (F i)))^b := by
  classical
  let D:=coordinateDegreeVector d b
  let full : Fin (n+1) → MvPolynomial (Fin (n+1)) R:=Fin.lastCases 0 F
  have hFull : ∀ i,(full i).IsHomogeneous (D i) := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [full,D,coordinateDegreeVector,Fin.lastCases_last]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · simpa only [full,D,coordinateDegreeVector,Fin.lastCases_castSucc] using hF j
  let c : ResultantVNP.CoeffVar D → R:=fun v=>(full v.1).coeff v.2.1
  have hQ : MvPolynomial.eval c (coordinateResultantPolynomial d b R)=
      homogeneousResultant D (Fin.lastCases (MvPolynomial.X (Fin.last n)^b) F) := by
    rw [coordinateResultantPolynomial_eval]
    apply congrArg (homogeneousResultant D)
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
      have h:=resultantCoefficientForm_reconstruct D full hFull j.castSucc
      simpa only [full,Fin.lastCases_castSucc] using h
  have hP : MvPolynomial.eval c (coordinateSmallerResultantPolynomial d b R)=
      homogeneousResultant d (fun i=>MvPolynomial.killCompl (Fin.castSucc_injective n) (F i)) := by
    rw [coordinateSmallerResultantPolynomial_eval]
    apply congrArg (homogeneousResultant d)
    funext i
    rw [←resultantCoefficientForm_restrict d b c i]
    have h:=resultantCoefficientForm_reconstruct D full hFull i.castSucc
    change resultantCoefficientForm D c i.castSucc=full i.castSucc at h
    rw [h]
    simp only [full,Fin.lastCases_castSucc]
  have h:=congrArg (MvPolynomial.eval c) (coordinateResultantPolynomial_power d b hn hd hb R)
  rw [map_pow,hQ,hP] at h
  exact h
end APSCounting893.Main
end Component_11

open APSCounting893.Main
theorem solution
    {R : Type} [CommRing R] {n : ℕ} (d : Fin n → ℕ) (b : ℕ)
    (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b)
    (F : Fin n → MvPolynomial (Fin (n+1)) R)
    (hF : ∀ i,(F i).IsHomogeneous (d i)) :
    homogeneousResultant (Fin.lastCases b d)
      (Fin.lastCases (MvPolynomial.X (Fin.last n)^b) F)=
    (homogeneousResultant d
      (fun i=>MvPolynomial.killCompl (Fin.castSucc_injective n) (F i)))^b := by
  exact universal_resultant_coordinate_power_proof d b hn hd hb F hF
