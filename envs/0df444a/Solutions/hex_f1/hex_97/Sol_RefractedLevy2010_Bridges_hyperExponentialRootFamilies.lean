-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hyperExponentialRootFamilies
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:47:59.97719+00:00
-- url     : https://prove2.me/submissions/635706c2-0a9f-4741-af28-d7a3da9ea627

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_79.hex_9a.Thm_RefractedLevy2010_Bridges_hyperExponentialReducedRoots
import Theorems.hex_18.hex_e3.Thm_RefractedLevy2010_Bridges_hyperExponentialRootSimple
import Theorems.hex_08.hex_e5.Thm_RefractedLevy2010_Bridges_positiveResidueRootFamily

open Set Filter RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem solution {n : ℕ} (c l δ q p r : ℝ) (A α : Fin (n+1) → ℝ)
    (hc : δ < c) (hδ : 0 < δ) (hl : 0 < l) (hq : 0 < q)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i) (hsum : ∑ i,A i = 1)
    (hαinj : Function.Injective α) (hp : 0 < p) (hr : 0 < r)
    (hp' : hyperExponent c l A α p = q) (hr' : hyperExponent c l A α r-δ*r = q) :
    let ψ := hyperExponent c l A α
    ∃ θ ρ : Fin (n+2) → ℝ,
      Function.Injective θ ∧ Function.Injective ρ ∧
      θ 0 = p ∧ ρ 0 = r ∧
      (∀ i, i ≠ 0 → θ i < 0 ∧ ρ i < 0) ∧
      (∀ i j, θ i ≠ -α j ∧ ρ i ≠ -α j) ∧
      (∀ i, ψ (θ i) = q ∧ ψ (ρ i) - δ*ρ i = q) ∧
      (∀ i j, θ i ≠ ρ j) ∧
      (∀ t : ℝ, (∀ j, t ≠ -α j) →
        ((ψ t = q ↔ ∃ i, t = θ i) ∧ (ψ t - δ*t = q ↔ ∃ i, t = ρ i))) ∧
      (∀ i, deriv ψ (θ i) ≠ 0 ∧ deriv ψ (ρ i) - δ ≠ 0) := by
  intro ψ
  let a : Fin (n+2) → ℝ := Fin.cases 0 (fun i => -α i)
  let b : Fin (n+2) → ℝ := Fin.cases q (fun i => l*A i)
  have hNeg (i : Fin (n+2)) (hi : i ≠ 0) : a i < 0 := by
    refine Fin.cases ?_ (fun j _ => ?_) i hi
    · exact fun H => False.elim (H rfl)
    · simpa only [a,Fin.cases_succ] using neg_lt_zero.mpr (hα j)
  have hb (i : Fin (n+2)) : 0 < b i := by
    refine Fin.cases hq (fun j => ?_) i
    simpa only [b,Fin.cases_succ] using mul_pos hl (hA j)
  have ha : Function.Injective a := by
    intro i j h
    refine Fin.cases ?_ (fun k => ?_) i h
    · refine Fin.cases (fun _ => rfl) (fun k H => ?_) j
      exact False.elim ((hNeg k.succ (Fin.succ_ne_zero k)).ne H.symm)
    · refine Fin.cases (fun H => ?_) (fun r H => ?_) j
      · exact False.elim ((hNeg k.succ (Fin.succ_ne_zero k)).ne H)
      · have H' : α k = α r := by simpa only [a,Fin.cases_succ,neg_inj] using H
        exact congrArg Fin.succ (hαinj H')
  have hA0 (t : ℝ) (h : ∀ i,t≠a i) : t ≠ 0 := h 0
  have hAp (t : ℝ) (h : ∀ i,t≠a i) (j : Fin (n+1)) : t≠-α j := h j.succ
  have hAall (t : ℝ) (h0 : t≠0) (h' : ∀ j,t≠-α j) : ∀ i,t≠a i := Fin.cases h0 h'
  have he (d t : ℝ) (ht : ∀ i,t≠a i) :
      hyperExponent d l A α t-q=t*(d-∑ i,b i/(t-a i)) := by
    have H := (Bridges.hyperExponentialReducedRoots d l q A α hA hl hq hsum t
      (hA0 t ht) (hAp t ht)).1
    rw [Fin.sum_univ_succ]
    simp only [a,b,Fin.cases_zero,Fin.cases_succ,sub_zero,sub_neg_eq_add] 
    have hC : (∑ i : Fin (n+1), l*A i/(t+α i)) = l*∑ i,A i/(α i+t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [add_comm t,← mul_div_assoc]
    rw [hC]
    convert H using 1 <;> ring
  have hpA : ∀ i,p≠a i := hAall p hp.ne' (fun i H => (neg_lt_zero.mpr (hα i)).not_gt (H.symm ▸ hp))
  have hrA : ∀ i,r≠a i := hAall r hr.ne' (fun i H => (neg_lt_zero.mpr (hα i)).not_gt (H.symm ▸ hr))
  have hShift (t : ℝ) : hyperExponent (c-δ) l A α t=ψ t-δ*t := by
    dsimp [ψ,hyperExponent]
    ring
  have hP : c-∑ i,b i/(p-a i)=0 := by
    have H := he c p hpA
    rw [hp',sub_self] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hp.ne'
  have hR : c-δ-∑ i,b i/(r-a i)=0 := by
    have H := he (c-δ) r hrA
    rw [hShift,hr',sub_self] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hr.ne'
  obtain ⟨θ,hθ,ht0,htNeg,htNot,htRoot,htAll⟩ :=
    Bridges.positiveResidueRootFamily a b ha hb 0 rfl hNeg c p (hδ.trans hc) hp hP
  obtain ⟨ρ,hρ,hr0,hrNeg,hrNot,hrRoot,hrAll⟩ :=
    Bridges.positiveResidueRootFamily a b ha hb 0 rfl hNeg (c-δ) r (sub_pos.mpr hc) hr hR
  have htR (i : Fin (n+2)) : ψ (θ i)=q := by
    have H := he c (θ i) (htNot i)
    simp only [htRoot i,mul_zero] at H
    exact sub_eq_zero.mp H
  have hrR (i : Fin (n+2)) : ψ (ρ i)-δ*ρ i=q := by
    have H := he (c-δ) (ρ i) (hrNot i)
    rw [hShift] at H
    have K : c-δ-∑ j,b j/(ρ i-a j)=0 := hrRoot i
    rw [K,mul_zero] at H
    exact sub_eq_zero.mp H
  refine ⟨θ,ρ,hθ,hρ,ht0,hr0,fun i H => ⟨htNeg i H,hrNeg i H⟩,
    fun i j => ⟨htNot i j.succ,hrNot i j.succ⟩,
    fun i => ⟨htR i,hrR i⟩,?_,?_,?_⟩
  · intro i j He
    have H := hrR j
    rw [← He,htR i] at H
    have hθ0 : θ i ≠ 0 := htNot i 0
    exact (mul_ne_zero hδ.ne' hθ0) (by linarith)
  · intro t ht
    have h1 (d : ℝ) (H : hyperExponent d l A α t=q) : ∀ j,t≠a j :=
      hAall t (Bridges.hyperExponentialRootSimple d l q A α hA hα hl hq hsum t ht H).1 ht
    constructor
    · refine ⟨?_,fun ⟨i,H⟩ => H.symm ▸ htR i⟩
      intro H
      change hyperExponent c l A α t=q at H
      have W := he c t (h1 c H)
      rw [H,sub_self] at W
      exact (htAll t (h1 c H)).mp ((mul_eq_zero.mp W.symm).resolve_left (hA0 t (h1 c H)))
    · refine ⟨?_,fun ⟨i,H⟩ => H.symm ▸ hrR i⟩
      intro H
      have H' : hyperExponent (c-δ) l A α t=q := (hShift t).trans H
      have W := he (c-δ) t (h1 _ H')
      rw [H',sub_self] at W
      exact (hrAll t (h1 _ H')).mp ((mul_eq_zero.mp W.symm).resolve_left (hA0 t (h1 _ H')))
  · intro i
    refine ⟨(Bridges.hyperExponentialRootSimple c l q A α hA hα hl hq hsum
      (θ i) (hAp (θ i) (htNot i)) (htR i)).2,?_⟩
    have H := (Bridges.hyperExponentialRootSimple (c-δ) l q A α hA hα hl hq hsum
      (ρ i) (hAp (ρ i) (hrNot i)) ((hShift _).trans (hrR i))).2
    have H' : hyperExponent (c-δ) l A α = fun t => ψ t-δ*t := funext hShift
    rw [H',deriv_fun_sub] at H
    · simpa using H
    · have hpd (j : Fin (n+1)) : α j+ρ i ≠ 0 := by
        intro h; exact (hAp (ρ i) (hrNot i) j) (by linarith)
      change DifferentiableAt ℝ (fun t => c*t-l+l*∑ j,A j*α j/(α j+t)) (ρ i)
      apply DifferentiableAt.add (by fun_prop)
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.fun_sum
      intro j hj
      exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (hpd j)
    · fun_prop
