-- Prove2me | solution 1 for unique_fixed_layer_bernoulli_kl_optimum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:36:12.20352+00:00
-- url     : https://prove2.me/submissions/a752c383-daea-423b-a488-8757b9abad22

import Definitions.hex_a8.hex_43.Def_B66S0101
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LayerKL

private theorem termBound (a b : ℝ) (ha : 0≤a) (hb : 0<b) :
    a-b≤term a b ∧ (a≠b → a-b<term a b) := by
  by_cases e : a=0
  · subst a; simp [term,hb,hb.le]
  have hpa := lt_of_le_of_ne ha (Ne.symm e)
  have pos : 0 < b/a := div_pos hb hpa
  have id : a*(b/a-1)=b-a := by field_simp <;> ring
  have w := Real.log_le_sub_one_of_pos pos
  rw [Real.log_div hb.ne' e] at w
  have j := mul_le_mul_of_nonneg_left w ha
  rw [id] at j
  constructor
  · unfold term; linarith
  · intro ne
    have eq : b/a≠1 := by
      intro hh
      have z : b=a := by simpa using (div_eq_iff hpa.ne').mp hh
      exact ne z.symm
    have g := Real.log_lt_sub_one_of_pos pos eq
    rw [Real.log_div hb.ne' e] at g
    have z := mul_lt_mul_of_pos_left g hpa
    rw [id] at z
    unfold term; linarith

private theorem binBound (q p : ℝ) (hq : q∈Set.Icc (0:ℝ) 1) (hp : p∈Set.Ioo (0:ℝ) 1) :
    0≤binary q p ∧ (q≠p → 0<binary q p) := by
  have g := termBound q p hq.1 hp.1
  have h := termBound (1-q) (1-p) (by linarith [hq.2]) (by linarith [hp.2])
  constructor
  · unfold binary; linarith [g.1,h.1]
  · intro ne; unfold binary; linarith [g.2 ne,h.1]

private theorem normPos (p t : ℝ) (hp : p∈Set.Ioo (0:ℝ) 1) (ht : 0≤t) : 0<normalizer p t := by
  unfold normalizer
  have : 0≤(1-p)*t := mul_nonneg (by linarith [hp.2]) ht
  linarith [hp.1]

private theorem invTiltValid (p t : ℝ) (hp : p∈Set.Ioo (0:ℝ) 1) (ht : 0≤t) :
    tilt p t∈Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg hp.1.le (normPos p t hp ht).le, ?_⟩
  exact (div_le_one (normPos p t hp ht)).mpr
    (by unfold normalizer; have := mul_nonneg (by linarith [hp.2] : 0≤1-p) ht; linarith)

private theorem invTiltInner (p t : ℝ) (hp : p∈Set.Ioo (0:ℝ) 1) (ht : 0<t) :
    tilt p t∈Set.Ioo (0:ℝ) 1 := by
  refine ⟨div_pos hp.1 (normPos p t hp ht.le), ?_⟩
  exact (div_lt_one (normPos p t hp ht.le)).mpr
    (by unfold normalizer; have := mul_pos (by linarith [hp.2] : 0<1-p) ht; linarith)

private theorem invTiltStrict {p x y : ℝ} (hp : p∈Set.Ioo (0:ℝ) 1) (hx : 0≤x) (hxy : x<y) : tilt p y<tilt p x := by
  unfold tilt
  apply div_lt_div_of_pos_left hp.1 (normPos p x hp hx)
  unfold normalizer
  have h := mul_lt_mul_of_pos_left hxy (by linarith [hp.2] : 0<1-p)
  linarith

private theorem binSelf (p : ℝ) : binary p p=0 := by simp [binary,term]
private theorem binOne (p : ℝ) : binary 1 p= -Real.log p := by simp [binary,term]
private theorem tiltOne (p : ℝ) : tilt p 1=p := by simp [tilt,normalizer]
private theorem tiltZero (p : ℝ) (hp : p≠0) : tilt p 0=1 := by simp [tilt,normalizer,hp]

private theorem primitive (p q t : ℝ) (hp : p∈Set.Ioo (0:ℝ) 1) (ht : 0<t) :
    binary q p = binary q (tilt p t) + (1-q)*Real.log t - Real.log (normalizer p t) := by
  have hn := normPos p t hp ht.le
  have comp : 1-tilt p t = (1-p)*t/normalizer p t := by
    apply (eq_div_iff hn.ne').mpr
    unfold tilt
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
    unfold normalizer
    ring
  have a : Real.log (tilt p t)=Real.log p-Real.log (normalizer p t) := Real.log_div hp.1.ne' hn.ne'
  have b : Real.log (1-tilt p t)=Real.log (1-p)+Real.log t-Real.log (normalizer p t) := by
    have x : 1-p≠0 := by linarith [hp.2]
    rw [comp,Real.log_div (mul_ne_zero x ht.ne') hn.ne',Real.log_mul x ht.ne']
  unfold binary term
  rw [a,b]; ring

private theorem changeBase (p q t : ℝ) (hp : p∈Set.Ioo (0:ℝ) 1) (ht : 0<t) :
    binary q p=binary (tilt p t) p+binary q (tilt p t)+(-Real.log t)*(q-tilt p t) := by
  rw [primitive p q t hp ht,primitive p (tilt p t) t hp ht,binSelf]
  ring

variable {I : Type*} [Fintype I]

private theorem costNonneg (w p q : I → ℝ) (hw : ∀ i,0<w i)
    (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) (hq : Valid q) :
    0≤cost w p q ∧ (q≠p → 0<cost w p q) := by
  have z (i : I) := binBound (q i) (p i) (hq i) (hp i)
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (z i).1)
  · intro ne
    classical
    obtain ⟨i,hi⟩ : ∃ i,q i≠p i := by by_contra no; push Not at no; exact ne (funext no)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (z j).1)
      ⟨i,Finset.mem_univ _,mul_pos (hw i) ((z i).2 hi)⟩

private theorem endpoints (w p : I → ℝ) (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) :
    budget w p 0=saturates w p ∧ budget w p 1=0 := by
  constructor
  · unfold budget cost saturates
    apply Finset.sum_congr rfl; intro i _
    simp only [tiltZero _ (hp i).1.ne',binOne]
  · simp [budget,cost,tiltOne,binSelf]

private theorem costStrict [Nonempty I] (w p : I → ℝ) (hw : ∀ i,0<w i)
    (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) : StrictAntiOn (budget w p) (Set.Icc 0 1) := by
  intro x hx y hy xy
  have py : 0<y := hx.1.trans_lt xy
  have strict (i : I) : binary (tilt (p i) y) (p i)<binary (tilt (p i) x) (p i) := by
    have r := invTiltStrict (hp i) hx.1 xy
    have g := (binBound _ _ (invTiltValid _ _ (hp i) hx.1) (invTiltInner _ _ (hp i) py)).2 r.ne'
    have h := mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hy.1 hy.2)) (sub_nonneg.mpr r.le)
    linarith [changeBase (p i) (tilt (p i) x) y (hp i) py]
  apply Finset.sum_lt_sum
  · exact fun i _ => mul_le_mul_of_nonneg_left (strict i).le (hw i).le
  · let i : I := Classical.choice ‹Nonempty I›
    exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (strict i) (hw i)⟩

private theorem binContinuous (p : ℝ) : Continuous (fun q => binary q p) := by
  have g (b : ℝ) : Continuous (fun q => term q b) := by
    unfold term
    simp only [mul_sub]
    exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
  exact (g p).add ((g (1-p)).comp (continuous_const.sub continuous_id))

private theorem budgetContinuous (w p : I → ℝ) (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) :
    ContinuousOn (budget w p) (Set.Icc 0 1) := by
  unfold budget cost
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.mul
  apply (binContinuous (p i)).comp_continuousOn
  unfold tilt
  refine continuousOn_const.div ?_ (fun t ht => (normPos _ _ (hp i) ht.1).ne')
  exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)

private theorem totalChange (w p q : I → ℝ) (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) {t : ℝ} (ht : 0<t) :
    cost w p q = budget w p t + cost w (fun i => tilt (p i) t) q +
      (-Real.log t)*(rate w q-rate w (fun i => tilt (p i) t)) := by
  dsimp only [budget,cost,rate]
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith only [congrArg (w i * ·) (changeBase (p i) (q i) t (hp i) ht)]

private theorem exactOpt (w p q : I → ℝ) (hw : ∀ i,0<w i) (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t∈Set.Ioo (0:ℝ) 1) (hq : Valid q) (hc : cost w p q≤budget w p t) :
      rate w q≤rate w (fun i => tilt (p i) t) ∧
        (rate w q=rate w (fun i => tilt (p i) t) ↔ q=(fun i => tilt (p i) t)) := by
  let z := fun i => tilt (p i) t
  have hinner : ∀ i, z i∈Set.Ioo (0:ℝ) 1 := fun i => invTiltInner _ _ (hp i) ht.1
  have diff := costNonneg w z q hw hinner hq
  have hlog : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have H : cost w z q + (-Real.log t)*(rate w q-rate w z)≤0 := by linarith [totalChange w p q hp ht.1]
  constructor
  · by_contra eq
    exact (not_lt_of_ge H) (add_pos_of_nonneg_of_pos diff.1 (mul_pos hlog (by linarith)))
  · constructor
    · intro eq
      by_contra hn
      have P := diff.2 hn
      rw [eq,sub_self,mul_zero,add_zero] at H
      exact P.not_ge H
    · intro e; rw [e]

private theorem strictLog (w p : I → ℝ) (hw : ∀ i,0<w i) (hW : (∑ i,w i)=1)
    (hp : ∀ i,0<p i) (dif : ∃ i j,p i≠p j) :
    (∑ i,w i*Real.log (p i))<Real.log (rate w p) := by
  obtain ⟨i,j,hij⟩ := dif
  simpa [rate,smul_eq_mul] using strictConcaveOn_log_Ioi.lt_map_sum
    (t:=Finset.univ) (w:=w) (p:=p) (fun i _ => hw i) hW (fun i _ => hp i)
      ⟨i,Finset.mem_univ _,j,Finset.mem_univ _,hij⟩

private theorem pooledGap [Nonempty I] (w p q : I → ℝ) (hw : ∀ i,0<w i) (hW : (∑ i,w i)=1)
    (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) (dif : ∃ i j,p i≠p j) (hq : Valid q)
    (growth : rate w p<rate w q) : binary (rate w q) (rate w p)<cost w p q := by
  classical
  let P := rate w p
  let Q := rate w q
  have qle : Q≤1 := by
    change rate w q≤1
    rw [←hW]
    exact Finset.sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (hq i).2 (hw i).le)
  have pp : 0<P := by
    let i : I := Classical.choice ‹Nonempty I›
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (hp j).1.le)
      ⟨i,Finset.mem_univ _,mul_pos (hw i) (hp i).1⟩
  have p1 : P<1 := growth.trans_le qle
  have pr : P∈Set.Ioo (0:ℝ) 1 := ⟨pp,p1⟩
  by_cases full : Q=1
  · have qall : q=(fun _ => 1) := by
      funext i
      by_contra ne
      have low := lt_of_le_of_ne (hq i).2 ne
      have st : (∑ j,w j*q j) < ∑ j,w j*1 := Finset.sum_lt_sum
        (fun j _ => mul_le_mul_of_nonneg_left (hq j).2 (hw j).le)
        ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left low (hw i)⟩
      simp only [mul_one,hW] at st
      exact st.ne full
    have j := strictLog w p hw hW (fun i => (hp i).1) dif
    change binary Q P<cost w p q
    rw [full,binOne,qall]
    unfold cost
    simp only [binOne,mul_neg,Finset.sum_neg_distrib]
    exact neg_lt_neg j
  · have pq : 0<Q := pp.trans growth
    have qp : Q<1 := lt_of_le_of_ne qle full
    let t := P*(1-Q)/((1-P)*Q)
    have tp : 0<t := div_pos (mul_pos pp (by linarith)) (mul_pos (by linarith) pq)
    have ts : t<1 := (div_lt_one (mul_pos (by linarith) pq)).mpr (by linarith)
    have tQ : tilt P t=Q := by
      apply (div_eq_iff (normPos P t pr tp.le).ne').mpr
      have ht : ((1-P)*Q)*t=P*(1-Q) := by
        dsimp [t]; rw [mul_div_cancel₀ _ (mul_ne_zero (by linarith) pq.ne')]
      unfold normalizer
      nlinarith only [ht]
    have hZ : rate w (fun i => normalizer (p i) t)=normalizer P t := by
      have hbd : (∑ i,w i*(1-p i))=1-P := by
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hW]
        rfl
      unfold rate normalizer
      simp only [mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul,hbd]
      rfl
    have dZ : ∃ i j,normalizer (p i) t≠normalizer (p j) t := by
      obtain ⟨i,j,h⟩ := dif
      refine ⟨i,j,fun he => h ?_⟩
      unfold normalizer at he
      apply (mul_right_cancel₀ (show 1-t≠0 by linarith))
      linarith only [he]
    have logAvg := strictLog w (fun i => normalizer (p i) t) hw hW
      (fun i => normPos _ _ (hp i) tp.le) dZ
    rw [hZ] at logAvg
    have sums : (∑ i,w i*((1-q i)*Real.log t-Real.log (normalizer (p i) t))) =
        (1-Q)*Real.log t-(∑ i,w i*Real.log (normalizer (p i) t)) := by
      unfold Q rate
      simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,mul_one,hW]
    have larger : (1-Q)*Real.log t-(∑ i,w i*Real.log (normalizer (p i) t)) ≤ cost w p q := by
      rw [←sums]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      have f := (binBound (q i) (tilt (p i) t) (hq i) (invTiltInner _ _ (hp i) tp)).1
      linarith [primitive (p i) (q i) t (hp i) tp]
    have eq : binary Q P=(1-Q)*Real.log t-Real.log (normalizer P t) := by
      have y := primitive P Q t pr tp
      rw [tQ,binSelf,zero_add] at y
      exact y
    change binary Q P<cost w p q
    linarith

end LayerKL

open LayerKL

theorem solution {I : Type*} [Fintype I] [Nonempty I] (w p : I → ℝ) (hw : ∀ i,0<w i)
    (hW : (∑ i,w i)=1) (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) :
    budget w p 0=saturates w p ∧ budget w p 1=0 ∧ StrictAntiOn (budget w p) (Set.Icc 0 1) ∧
    (∀ B∈Set.Ioo 0 (saturates w p), ∃! t : ℝ, t∈Set.Ioo 0 1 ∧ budget w p t=B) ∧
    (∀ t∈Set.Ioo 0 1, Valid (fun i => tilt (p i) t) ∧
      ∀ q,Valid q → cost w p q≤budget w p t → rate w q≤rate w (fun i => tilt (p i) t) ∧
        (rate w q=rate w (fun i => tilt (p i) t) ↔ q=(fun i => tilt (p i) t))) ∧
    (∀ q,Valid q → cost w p q≤0 → q=p) ∧
    (Valid (fun _ : I => 1) ∧ cost w p (fun _ => 1)=saturates w p ∧
      rate w (fun _ => 1)=1 ∧ (∀ q,Valid q → rate w q≤1)) ∧
    (∀ q, (∃ i j,p i≠p j) → Valid q → rate w p<rate w q →
      binary (rate w q) (rate w p)<cost w p q) := by
  obtain ⟨sat,zero⟩ := endpoints w p hp
  have dec := costStrict w p hw hp
  refine ⟨sat,zero,dec,?_,?_,?_,?_,fun q d hq h => pooledGap w p q hw hW hp d hq h⟩
  · intro B hB
    have z : B∈Set.Icc (budget w p 1) (budget w p 0) := by rw [sat,zero]; exact ⟨hB.1.le,hB.2.le⟩
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) (budgetContinuous w p hp) z
    have ht₀ : t≠0 := by intro e; rw [e,sat] at eq; exact hB.2.ne' eq
    have ht₁ : t≠1 := by intro e; rw [e,zero] at eq; exact hB.1.ne eq
    refine ⟨t,⟨⟨lt_of_le_of_ne ht.1 ht₀.symm,lt_of_le_of_ne ht.2 ht₁⟩,eq⟩,fun y hy => ?_⟩
    exact dec.injOn ⟨hy.1.1.le,hy.1.2.le⟩ ht (hy.2.trans eq.symm)
  · intro t ht
    exact ⟨fun i => invTiltValid _ _ (hp i) ht.1.le,fun _ hq hc => exactOpt w p _ hw hp ht hq hc⟩
  · intro q hq h
    by_contra hn
    exact ((costNonneg w p q hw hp hq).2 hn).not_ge h
  · refine ⟨fun _ => ⟨by norm_num,le_rfl⟩,by simp [cost,saturates,binOne],by simpa [rate] using hW,?_⟩
    intro q hq
    rw [←hW]
    exact Finset.sum_le_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (hq i).2 (hw i).le)
