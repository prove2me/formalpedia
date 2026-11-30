-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.randomIndexRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:04:32.172735+00:00
-- url     : https://prove2.me/submissions/a92c5890-b363-4d42-b069-f023db44d76e

import Theorems.hex_9c.hex_ea.Thm_Kyprianou_Ch06_WorkerC_randomIndexRegenerationStratum
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Summing over the present renewal count and its future increment gives
killed regeneration from the observed count history and padded contact prefix. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (N : NNReal → Omega → Nat)
    (T : Nat → Omega → WithTop NNReal) (Y : Nat → Omega → NNReal × NNReal)
    (hN : ∀ r, Measurable (N r)) (hT : ∀ j, Measurable (T j))
    (hY : ∀ j, Measurable (Y j))
    (hI : IndepFun (fun w r => N r w) (fun w j => (T j w,Y j w)) P)
    (hMono : ∀ w, Monotone (fun r => N r w))
    (s t : NNReal) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B)
    (hStat : ∀ k, P {w | N (s+t) w-N s w = k} = P {w | N t w = k})
    (hCount : ∀ k (H : Set (Iic s → Nat)), MeasurableSet H →
      P {w | (fun r : Iic s => N r.1 w) ∈ H ∧ N (s+t) w-N s w = k} =
        P {w | (fun r : Iic s => N r.1 w) ∈ H} * P {w | N (s+t) w-N s w = k})
    (hContact : ∀ n k (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))), MeasurableSet D →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D ∧
        Y (n+k) w-Y n w ∈ B} =
        P {w | T n w ≠ ⊤ ∧ (fun j : Fin (n+1) => (T j.val w,Y j.val w)) ∈ D} *
          P {w | T k w ≠ ⊤ ∧ Y k w ∈ B})
    (A : Set ((Iic s → Nat) × (Nat → WithTop NNReal × (NNReal × NNReal))))
    (hA : MeasurableSet A) :
    let obs (w : Omega) :=
      ((fun r : Iic s => N r.1 w),
        fun j : Nat => if j ≤ N s w then (T j w,Y j w) else (⊤,0))
    P {w | T (N (s+t) w) w ≠ ⊤ ∧
      Y (N (s+t) w) w-Y (N s w) w ∈ B ∧ obs w ∈ A} =
      P {w | T (N s w) w ≠ ⊤ ∧ obs w ∈ A} *
        P {w | T (N t w) w ≠ ⊤ ∧ Y (N t w) w ∈ B} := by
  classical
  dsimp only
  let obs (w : Omega) :=
    ((fun r : Iic s => N r.1 w),
      fun j : Nat => if j ≤ N s w then (T j w,Y j w) else (⊤,0))
  let pad (n : Nat) (z : (Iic s → Nat) × (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))) :=
    (z.1,fun j : Nat => if h : j ≤ n then z.2 ⟨j,Nat.lt_succ_of_le h⟩ else (⊤,0))
  have hpad (n : Nat) : Measurable (pad n) := by
    refine measurable_fst.prodMk (measurable_pi_lambda _ fun j => ?_)
    by_cases h : j ≤ n
    · simpa [pad,h,Function.comp_def] using (measurable_pi_apply (⟨j,Nat.lt_succ_of_le h⟩ : Fin (n+1))).comp measurable_snd
    · simpa [pad,h] using (measurable_const : Measurable (fun _ : (Iic s → Nat) × (Fin (n+1) → WithTop NNReal × (NNReal × NNReal)) => ((⊤,0) : WithTop NNReal × (NNReal × NNReal))))
  let E (n : Nat) := {w | N s w = n ∧ T n w ≠ ⊤ ∧ obs w ∈ A}
  let F (k : Nat) := {w | N t w = k ∧ T k w ≠ ⊤ ∧ Y k w ∈ B}
  let G (n k : Nat) := {w | N s w = n ∧ N (s+t) w-N s w = k ∧
    T (n+k) w ≠ ⊤ ∧ Y (n+k) w-Y n w ∈ B ∧ obs w ∈ A}
  have hobs : Measurable obs := by
    refine (measurable_pi_lambda _ (fun r : Iic s => hN r.1)).prodMk ?_
    refine measurable_pi_lambda _ fun j => ?_
    exact ((hT j).prodMk (hY j)).ite (measurableSet_le measurable_const (hN s)) measurable_const
  have hE (n : Nat) : MeasurableSet (E n) :=
    (measurableSet_eq_fun (hN s) measurable_const).inter
      ((measurableSet_eq_fun (hT n) measurable_const).compl.inter (hobs hA))
  have hF (k : Nat) : MeasurableSet (F k) :=
    (measurableSet_eq_fun (hN t) measurable_const).inter
      ((measurableSet_eq_fun (hT k) measurable_const).compl.inter (hY k hB))
  have hG (n k : Nat) : MeasurableSet (G n k) :=
    (measurableSet_eq_fun (hN s) measurable_const).inter
      ((measurableSet_eq_fun ((hN (s+t)).sub (hN s)) measurable_const).inter
        ((measurableSet_eq_fun (hT (n+k)) measurable_const).compl.inter
          ((((hY (n+k)).fst.sub (hY n).fst).prodMk
            ((hY (n+k)).snd.sub (hY n).snd)) hB |>.inter (hobs hA))))
  have hFfact (k : Nat) : P (F k) = P {w | N t w = k} * P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
    have hi := hI.comp (measurable_pi_apply t) (measurable_pi_apply k)
    have hh := hi.measure_inter_preimage_eq_mul {k}
      {z : WithTop NNReal × (NNReal × NNReal) | z.1 ≠ ⊤ ∧ z.2 ∈ B}
      (measurableSet_singleton _) ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter (measurable_snd hB))
    exact hh
  have hfact (n k : Nat) : P (G n k) = P (F k) * P (E n) := by
    have hh := Kyprianou.Ch06.WorkerC.randomIndexRegenerationStratum P N T Y hN hT hY hI
      s t n k B hB (hCount k) (hContact n k) (pad n ⁻¹' A) (hpad n hA)
    have heq : ∀ w, N s w = n → pad n
      ((fun r : Iic s => N r.1 w),fun j : Fin (n+1) => (T j.val w,Y j.val w)) = obs w := by
      intro w hw
      simp [pad,obs,hw]
    have hleft : {w | N s w = n ∧ N (s+t) w-N s w = k ∧ T (n+k) w ≠ ⊤ ∧
      Y (n+k) w-Y n w ∈ B ∧
      ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ pad n ⁻¹' A} = G n k := by
      ext w
      by_cases hw : N s w = n
      · simp [G,hw,heq w hw]
      · simp [G,hw]
    have hright : {w | N s w = n ∧ T n w ≠ ⊤ ∧
      ((fun r : Iic s => N r.1 w),(fun j : Fin (n+1) => (T j.val w,Y j.val w))) ∈ pad n ⁻¹' A} = E n := by
      ext w
      by_cases hw : N s w = n
      · simp [E,hw,heq w hw]
      · simp [E,hw]
    rw [hleft,hright,hStat k,← hFfact k] at hh
    exact hh
  have dE : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact hij (hi.1.symm.trans hj.1)
  have dF : Pairwise (Disjoint on F) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact hij (hi.1.symm.trans hj.1)
  have dG : Pairwise (Disjoint on fun p : Nat × Nat => G p.1 p.2) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    exact hij (Prod.ext (hi.1.symm.trans hj.1) (hi.2.1.symm.trans hj.2.1))
  have eE : (⋃ n, E n) = {w | T (N s w) w ≠ ⊤ ∧ obs w ∈ A} := by
    ext w
    simp only [mem_iUnion,mem_setOf_eq,E]
    constructor
    · rintro ⟨n,hn,hrest⟩
      simpa [hn] using hrest
    · intro hw
      exact ⟨N s w,rfl,hw⟩
  have eF : (⋃ k, F k) = {w | T (N t w) w ≠ ⊤ ∧ Y (N t w) w ∈ B} := by
    ext w
    simp only [mem_iUnion,mem_setOf_eq,F]
    constructor
    · rintro ⟨k,hk,hrest⟩
      simpa [hk] using hrest
    · intro hw
      exact ⟨N t w,rfl,hw⟩
  have eG : (⋃ p : Nat × Nat, G p.1 p.2) =
      {w | T (N (s+t) w) w ≠ ⊤ ∧ Y (N (s+t) w) w-Y (N s w) w ∈ B ∧ obs w ∈ A} := by
    ext w
    simp only [mem_iUnion,mem_setOf_eq,G]
    have hm : N s w ≤ N (s+t) w := hMono w (by simp)
    constructor
    · rintro ⟨⟨n,k⟩,hn,hk,hrest⟩
      dsimp at hn hk hrest
      have he : n+k = N (s+t) w := by omega
      rw [he] at hrest
      simpa [← hn] using hrest
    · intro hw
      refine ⟨(N s w,N (s+t) w-N s w),rfl,rfl,?_⟩
      simpa [Nat.add_sub_of_le hm] using hw
  change P {w | T (N (s+t) w) w ≠ ⊤ ∧
      Y (N (s+t) w) w-Y (N s w) w ∈ B ∧ obs w ∈ A} =
      P {w | T (N s w) w ≠ ⊤ ∧ obs w ∈ A} *
        P {w | T (N t w) w ≠ ⊤ ∧ Y (N t w) w ∈ B}
  rw [← eE,← eF,← eG,measure_iUnion dE hE,measure_iUnion dF hF,
    measure_iUnion dG (fun p => hG p.1 p.2)]
  simp_rw [hfact]
  calc
    _ = ∑' n : Nat, ∑' k : Nat, P (E n) * P (F k) := by
      simp_rw [mul_comm (P (F _))]
      exact ENNReal.tsum_prod (f := fun n k => P (E n) * P (F k))
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
