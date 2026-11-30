-- Prove2me | solution 1 for APSCounting893.Main.circuit_coefficient_mass_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:25.116002+00:00
-- url     : https://prove2.me/submissions/1200b075-a939-47ba-9547-ba35ade6654d

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma integerPolynomialMass_eq_sum {σ : Type} (p : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : p.support⊆s) : integerPolynomialMass p=∑ e ∈ s,(p.coeff e).natAbs := by
  classical
  apply Finset.sum_subset hs
  intro e he hnot
  rw [MvPolynomial.notMem_support_iff.mp hnot]
  rfl
lemma integerPolynomialMass_add {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p+q) ≤ integerPolynomialMass p+integerPolynomialMass q := by
  classical
  let s := p.support∪q.support
  rw [integerPolynomialMass_eq_sum (p+q) s MvPolynomial.support_add,
    integerPolynomialMass_eq_sum p s Finset.subset_union_left,
    integerPolynomialMass_eq_sum q s Finset.subset_union_right,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _
lemma integerPolynomialMass_zero {σ : Type} : integerPolynomialMass (0 : MvPolynomial σ ℤ)=0 := by
  simp [integerPolynomialMass]
lemma integerPolynomialMass_neg {σ : Type} (p : MvPolynomial σ ℤ) :
    integerPolynomialMass (-p)=integerPolynomialMass p := by
  classical
  simp [integerPolynomialMass,MvPolynomial.support_neg]
lemma integerPolynomialMass_sub {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p-q) ≤ integerPolynomialMass p+integerPolynomialMass q := by
  simpa only [sub_eq_add_neg,integerPolynomialMass_neg] using integerPolynomialMass_add p (-q)
lemma integerPolynomialMass_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    integerPolynomialMass (∑ i ∈ s,f i) ≤ ∑ i ∈ s,integerPolynomialMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integerPolynomialMass_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (integerPolynomialMass_add _ _).trans (Nat.add_le_add_left ih _)
lemma integerPolynomialMass_monomial {σ : Type} (e : σ →₀ ℕ) (a : ℤ) :
    integerPolynomialMass (MvPolynomial.monomial e a)=a.natAbs := by
  classical
  by_cases ha : a=0
  · simp [ha,integerPolynomialMass_zero]
  · simp [integerPolynomialMass,MvPolynomial.support_monomial,ha]
lemma integerPolynomialMass_mul {σ : Type} (p q : MvPolynomial σ ℤ) :
    integerPolynomialMass (p*q) ≤ integerPolynomialMass p*integerPolynomialMass q := by
  classical
  have he : p*q=∑ e ∈ p.support,∑ f ∈ q.support,
      MvPolynomial.monomial (e+f) (p.coeff e*q.coeff f) := by
    conv_lhs => rw [p.as_sum,q.as_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,MvPolynomial.monomial_mul]
    rw [Finset.sum_comm]
  rw [he]
  apply (integerPolynomialMass_sum _ _).trans
  calc
    _  ≤  ∑ e ∈ p.support,∑ f ∈ q.support,(p.coeff e).natAbs*(q.coeff f).natAbs := by
      apply Finset.sum_le_sum
      intro e he
      simpa only [integerPolynomialMass_monomial,Int.natAbs_mul] using
        integerPolynomialMass_sum q.support (fun f=>MvPolynomial.monomial (e+f) (p.coeff e*q.coeff f))
    _ = integerPolynomialMass p*integerPolynomialMass q := by
      simp only [integerPolynomialMass,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
lemma integerPolynomial_coeff_le_mass {σ : Type} (p : MvPolynomial σ ℤ) (e : σ →₀ ℕ) :
    (p.coeff e).natAbs ≤ integerPolynomialMass p := by
  classical
  by_cases he : e∈p.support
  · unfold integerPolynomialMass
    exact Finset.single_le_sum (f:=fun i=>(p.coeff i).natAbs) (fun i hi=>Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]
    exact Nat.zero_le _
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
local instance : CharZero CoefficientPresentation.rational.Field := inferInstanceAs (CharZero ℚ)
lemma integerPolynomialEmbedding_injective (n : ℕ) : Function.Injective (integerPolynomialEmbedding n) :=
  (IsFractionRing.injective (MvPolynomial (Fin n) CoefficientPresentation.rational.Field) _).comp
    (MvPolynomial.map_injective (Int.castRingHom CoefficientPresentation.rational.Field) Int.cast_injective)

lemma IntegerPolynomialPair.add_value {n : ℕ} (p q : IntegerPolynomialPair n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.add q).value=p.value+q.value := by
  have hp' : integerPolynomialEmbedding n p.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hp
  have hq' : integerPolynomialEmbedding n q.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hq
  simp only [add,value,map_add,map_mul]
  field_simp
  <;> ring

lemma IntegerPolynomialPair.sub_value {n : ℕ} (p q : IntegerPolynomialPair n)
    (hp : p.2≠0) (hq : q.2≠0) : (p.sub q).value=p.value-q.value := by
  have hp' : integerPolynomialEmbedding n p.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hp
  have hq' : integerPolynomialEmbedding n q.2≠0 := by exact (map_ne_zero_iff _ (integerPolynomialEmbedding_injective n)).mpr hq
  simp only [sub,value,map_sub,map_mul]
  field_simp
  <;> ring

lemma IntegerPolynomialPair.mul_value {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.mul q).value=p.value*q.value := by simp only [mul,value,map_mul,div_mul_div_comm]

lemma IntegerPolynomialPair.div_value {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.div q).value=p.value/q.value := by
  simp [div,value,map_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
namespace IntegerPolynomialPair

lemma coefficientMass_add {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.add q).coefficientMass ≤ 2*p.coefficientMass*q.coefficientMass := by
  have hp1 := le_max_left (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hp2 := le_max_right (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hq1 := le_max_left (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  have hq2 := le_max_right (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  change max (integerPolynomialMass (p.1*q.2+q.1*p.2)) (integerPolynomialMass (p.2*q.2)) ≤ _
  have hn := (integerPolynomialMass_add (p.1*q.2) (q.1*p.2)).trans
    (Nat.add_le_add (integerPolynomialMass_mul p.1 q.2) (integerPolynomialMass_mul q.1 p.2))
  apply max_le
  · apply hn.trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · apply (integerPolynomialMass_mul p.2 q.2).trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp2 hq2]
lemma coefficientMass_sub {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.sub q).coefficientMass ≤ 2*p.coefficientMass*q.coefficientMass := by
  have hp1 := le_max_left (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hp2 := le_max_right (integerPolynomialMass p.1) (integerPolynomialMass p.2)
  have hq1 := le_max_left (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  have hq2 := le_max_right (integerPolynomialMass q.1) (integerPolynomialMass q.2)
  change max (integerPolynomialMass (p.1*q.2-q.1*p.2)) (integerPolynomialMass (p.2*q.2)) ≤ _
  have hn := (integerPolynomialMass_sub (p.1*q.2) (q.1*p.2)).trans
    (Nat.add_le_add (integerPolynomialMass_mul p.1 q.2) (integerPolynomialMass_mul q.1 p.2))
  apply max_le
  · apply hn.trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp1 hq2,Nat.mul_le_mul hq1 hp2]
  · apply (integerPolynomialMass_mul p.2 q.2).trans
    change _ ≤ 2*max (integerPolynomialMass p.1) (integerPolynomialMass p.2)*
      max (integerPolynomialMass q.1) (integerPolynomialMass q.2)
    nlinarith [Nat.mul_le_mul hp2 hq2]
lemma coefficientMass_mul {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.mul q).coefficientMass ≤ p.coefficientMass*q.coefficientMass := by
  change max (integerPolynomialMass (p.1*q.1)) (integerPolynomialMass (p.2*q.2)) ≤ _
  apply max_le
  · exact (integerPolynomialMass_mul p.1 q.1).trans
      (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _))
  · exact (integerPolynomialMass_mul p.2 q.2).trans
      (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _))
lemma coefficientMass_div {n : ℕ} (p q : IntegerPolynomialPair n) :
    (p.div q).coefficientMass ≤ p.coefficientMass*q.coefficientMass := by
  change max (integerPolynomialMass (p.1*q.2)) (integerPolynomialMass (p.2*q.1)) ≤ _
  apply max_le
  · exact (integerPolynomialMass_mul p.1 q.2).trans
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
  · exact (integerPolynomialMass_mul p.2 q.1).trans
      (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
end IntegerPolynomialPair

lemma integerPolynomialMass_C {σ : Type} (z : ℤ) :
    integerPolynomialMass (MvPolynomial.C z : MvPolynomial σ ℤ)=z.natAbs := by
  exact integerPolynomialMass_monomial 0 z
lemma integerPolynomialMass_one {σ : Type} : integerPolynomialMass (1 : MvPolynomial σ ℤ)=1 := by
  simpa only [map_one,Int.natAbs_one] using (integerPolynomialMass_C (σ:=σ) 1)
lemma integerPolynomialMass_X {σ : Type} (i : σ) :
    integerPolynomialMass (MvPolynomial.X i : MvPolynomial σ ℤ)=1 := by
  exact integerPolynomialMass_monomial (Finsupp.single i 1) 1
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma integerGateValue_coefficientMass_bound {n : ℕ}
    (prior : List (IntegerPolynomialPair n)) (H M : ℕ) (hH : 1 ≤ H) (hHM : H ≤ M)
    (g : ArithmeticGate n)
    (hconst : match g with
      | .constant cs => (cs.headD 0).num.natAbs ≤ H ∧ (cs.headD 0).den ≤ H
      | _ => True)
    (hprior : ∀ p ∈ prior,p.coefficientMass ≤ M)
    (p : IntegerPolynomialPair n) (hp : integerGateValue prior g=some p) :
    p.coefficientMass ≤ 2*M*M := by
  cases g with
  | «variable» i =>
    simp only [integerGateValue,Option.some.injEq] at hp
    subst p
    change max (integerPolynomialMass (MvPolynomial.X i)) (integerPolynomialMass 1)  ≤  _
    simp only [integerPolynomialMass_X,integerPolynomialMass_one,max_self]
    have hm : 1 ≤ M := hH.trans hHM
    nlinarith
  | «constant» cs =>
    simp only [integerGateValue,Option.some.injEq] at hp
    subst p
    change max (integerPolynomialMass (MvPolynomial.C (cs.headD 0).num))
      (integerPolynomialMass (MvPolynomial.C ((cs.headD 0).den : ℤ)))  ≤  _
    simp only [integerPolynomialMass_C,Int.natAbs_natCast]
    have hh:=hconst
    apply (max_le hh.1 hh.2).trans
    have hm : 1 ≤ M := hH.trans hHM
    nlinarith
  | add a b | sub a b | mul a b | div a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;> simp [integerGateValue,ha,hb] at hp
    subst p
    rename_i p q
    have hp':=hprior p (List.mem_of_getElem? ha)
    have hq':=hprior q (List.mem_of_getElem? hb)
    first
    | exact (IntegerPolynomialPair.coefficientMass_add p q).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp') hq')
    | exact (IntegerPolynomialPair.coefficientMass_sub p q).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp') hq')
    | exact (IntegerPolynomialPair.coefficientMass_mul p q).trans
        ((Nat.mul_le_mul hp' hq').trans (Nat.mul_le_mul_right _ (by omega)))
    | exact (IntegerPolynomialPair.coefficientMass_div p q).trans
        ((Nat.mul_le_mul hp' hq').trans (Nat.mul_le_mul_right _ (by omega)))

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma integerCircuitValues_coefficientMass_bound {n : ℕ} (C : ArithmeticCircuit n)
    (H : ℕ) (hH : 1 ≤ H)
    (hconst : ∀ g ∈ C.gates,match g with
      | .constant cs => (cs.headD 0).num.natAbs ≤ H ∧ (cs.headD 0).den ≤ H
      | _ => True)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,p.coefficientMass ≤ (2*H)^(2^C.gates.length) := by
  let step := fun (acc : Option (List (IntegerPolynomialPair n))) (g : ArithmeticGate n) => do
    let prior ← acc
    let p ← integerGateValue prior g
    return prior++[p]
  have hnone (gs : List (ArithmeticGate n)) : gs.foldl step none=none := by
    induction gs with
    | nil => rfl
    | cons g gs ih => exact ih
  have hfold (gs : List (ArithmeticGate n))
      (hcs : ∀ g ∈ gs,match g with
        | .constant cs => (cs.headD 0).num.natAbs ≤ H ∧ (cs.headD 0).den ≤ H
        | _ => True)
      (prior : List (IntegerPolynomialPair n)) (M : ℕ) (hHM : H ≤ M)
      (hprior : ∀ p ∈ prior,p.coefficientMass ≤ M) (out : List (IntegerPolynomialPair n))
      (hout : gs.foldl step (some prior)=some out) :
      ∀ p ∈ out,p.coefficientMass ≤ (2*M)^(2^gs.length) := by
    induction gs generalizing prior M out with
    | nil =>
      have he : prior=out := Option.some.inj hout
      subst out
      intro p hp
      simpa only [List.length_nil,pow_zero,pow_one] using (hprior p hp).trans (by omega : M ≤ 2*M)
    | cons g gs ih =>
      rw [List.foldl_cons] at hout
      change gs.foldl step ((integerGateValue prior g).bind (fun p => some (prior++[p])))=some out at hout
      cases hg : integerGateValue prior g with
      | none => simp only [hg,Option.bind_none,hnone] at hout;cases hout
      | some q =>
        have hqd:=integerGateValue_coefficientMass_bound prior H M hH hHM g (hcs g (by simp)) hprior q hg
        have hM : 1 ≤ M := hH.trans hHM
        have hM' : M ≤ 2*M*M := by nlinarith
        have hnew : ∀ p ∈ prior++[q],p.coefficientMass ≤ 2*M*M := by
          intro p hp
          rcases List.mem_append.mp hp with hp|hp
          · exact (hprior p hp).trans hM'
          · have he : p=q := by simpa using hp
            simpa only [he] using hqd
        have hh : gs.foldl step (some (prior++[q]))=some out := by simpa only [hg,Option.bind_some] using hout
        intro p hp
        have hb:=ih (fun g hg => hcs g (by simp [hg])) (prior++[q]) (2*M*M)
          (hHM.trans hM') hnew out hh p hp
        have he : (2*(2*M*M))^(2^gs.length)=(2*M)^(2^(g::gs).length) := by
          rw [show 2*(2*M*M)=(2*M)^2 by ring,←pow_mul]
          simp [pow_succ,Nat.mul_comm]
        rwa [he] at hb
  exact hfold C.gates hconst [] H le_rfl (by simp) ps hps

end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution {n : ℕ} (C : ArithmeticCircuit n)
    (H : ℕ) (hH : 1 ≤ H)
    (hconst : ∀ g ∈ C.gates,match g with
      | .constant cs => (cs.headD 0).num.natAbs ≤ H ∧ (cs.headD 0).den ≤ H
      | _ => True)
    (ps : List (IntegerPolynomialPair n)) (hps : integerCircuitValues C=some ps) :
    ∀ p ∈ ps,p.coefficientMass ≤ (2*H)^(2^C.gates.length) := by
  exact integerCircuitValues_coefficientMass_bound C H hH hconst ps hps
