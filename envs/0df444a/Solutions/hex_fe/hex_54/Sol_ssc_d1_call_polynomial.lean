-- Prove2me | solution 1 for ssc_d1_call_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:32.036634+00:00
-- url     : https://prove2.me/submissions/6c82abe5-d466-4217-9f81-20fe82ac3d2c

import Definitions.hex_8b.hex_82.Def_SscGridKernel
import Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel
import Theorems.hex_8b.hex_b1.Thm_ssc_d1_deformation_origin
private theorem mapDeformation {R T : Type} [CommRing R] [CommRing T] {n : ℕ} (φ : R →+* T)
    (A B : (Fin n → Bool) → R) (W : Fin n → Fin n → R) :
    φ (Ssc.D1.deformation A B W) = Ssc.D1.deformation (φ ∘ A) (φ ∘ B) (fun i j => φ (W i j)) := by
  simp [Ssc.D1.deformation,Ssc.D1.selector,apply_ite φ]

private theorem degreeDeformation {K : Type} [CommRing K] {n : ℕ} (A B : (Fin n → Bool) → K)
    (W : Fin n → Fin n → Polynomial K) (d : ℕ) (bound : ∀ i j, (W i j).natDegree≤d) :
    (Ssc.D1.deformation (fun y => Polynomial.C (A y)) (fun x => Polynomial.C (B x)) W).natDegree ≤ n*d := by
  classical
  have row (x : Fin n → Bool) (i : Fin n) :
      (Finset.univ.sum (fun j => W i j*(if x j then 1 else 0))).natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    cases x j <;> simp [bound]
  have factor (x y : Fin n → Bool) (i : Fin n) :
      (Ssc.D1.selector (y i) (Finset.univ.sum (fun j => W i j * (if x j then 1 else 0)))).natDegree ≤ d := by
    cases y i
    · exact (Polynomial.natDegree_sub_le (1 : Polynomial K) _).trans (max_le (by simp) (row x i))
    · exact row x i
  unfold Ssc.D1.deformation
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x _
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro y _
  rw [←map_mul]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le ..).trans ?_)
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin n => d) (fun i _ => factor x y i))

theorem solution {A K : Type} [CommRing A] [CommRing K] [Algebra ℚ K]
    (lift : Ssc.D1.dyadicIntegers →+* A) (into : A →+* K)
    (commutes : into.comp lift=(algebraMap ℚ K).comp Ssc.D1.dyadicIntegers.subtype)
    {a n : ℕ} (b : Ssc.D1.Grid a) (slot : Fin n → Fin n → Option (Ssc.D1.Grid a))
    (diagonal : ∀ i j, slot i j=some b ↔ i=j) (left right : (Fin n → Bool) → A) :
    let F := Ssc.D1.callPolynomial b slot (into ∘ left) (into ∘ right)
    F.natDegree ≤ n*(2*2^a-1) ∧
      F.eval 0=into (Finset.univ.sum (fun x => left x*right x)) ∧
      ∀ t, ∃ G : Polynomial A,
        G.map into=F.comp ((Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
          Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X).map (algebraMap ℚ K)) := by
  classical
  let F := Ssc.D1.callPolynomial b slot (into ∘ left) (into ∘ right)
  let W := fun i j => Ssc.D1.portKernel (K:=K) b (slot i j)
  constructor
  · apply degreeDeformation (into ∘ left) (into ∘ right) W
    intro i j
    unfold W
    cases slot i j with
    | none => simp [Ssc.D1.portKernel]
    | some r => exact (Polynomial.natDegree_map_le ..).trans (ssc_d1_centered_kernel b r 0).2.1
  constructor
  · have evalW (i j) : (W i j).eval 0 = if i=j then 1 else 0 := by
      cases e : slot i j with
      | none =>
        have ne : i≠j := fun h => by simpa [e] using (diagonal i j).mpr h
        simp [W,e,Ssc.D1.portKernel,ne]
      | some r =>
        have eq : r=b ↔ i=j := by simpa [e] using diagonal i j
        change Polynomial.eval 0 (Ssc.D1.portKernel b (slot i j) : Polynomial K) = _
        rw [e]
        change ((Ssc.D1.kernelPolynomial b r).map (algebraMap ℚ K)).eval 0 = _
        rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,Polynomial.coeff_zero_eq_eval_zero,
          (ssc_d1_centered_kernel b r 0).2.2.1]
        by_cases h:r=b
        · simp [h,eq.mp h]
        · have ne : i≠j := fun ij => h (eq.mpr ij)
          simp [h,ne]
    change (Polynomial.evalRingHom (0:K)) (Ssc.D1.deformation _ _ W) = _
    rw [mapDeformation]
    simp only [Function.comp_def,Polynomial.coe_evalRingHom,Polynomial.eval_C,evalW]
    rw [ssc_d1_deformation_origin,map_sum]
    simp
  · intro t
    let shift := (Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
        Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)
    let T := shift.map (algebraMap ℚ K)
    have localEntry (i j) : ∃ P : Polynomial A, P.map into=(W i j).comp T := by
      unfold W
      cases slot i j with
      | none => exact ⟨0,by simp [Ssc.D1.portKernel]⟩
      | some r =>
        obtain ⟨p,rep⟩ := (ssc_d1_centered_kernel b r t).2.2.2
        refine ⟨p.map lift,?_⟩
        rw [Polynomial.map_map,commutes,←Polynomial.map_map,rep,Polynomial.map_comp]
        rfl
    choose entries eq using localEntry
    refine ⟨Ssc.D1.deformation (fun y => Polynomial.C (left y)) (fun x => Polynomial.C (right x)) entries,?_⟩
    change (Polynomial.mapRingHom into) (Ssc.D1.deformation _ _ entries) =
      (Polynomial.compRingHom T) (Ssc.D1.deformation _ _ W)
    rw [mapDeformation,mapDeformation]
    simp only [Function.comp_def,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.coe_compRingHom,
      Polynomial.C_comp,eq]
