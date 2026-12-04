-- Prove2me | solution 1 for NodeStableProj.Main.prog_shuffle_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:56:12.836695+00:00
-- url     : https://prove2.me/submissions/0f08e16b-ce84-4ee4-bc9c-e480f89b28bc

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap
section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_istore (h : P[pc]? = some (.istore a b))
    (H : To P t k (mk (pc + 1) R Pt M (Function.update I (Pt a) (Pt b)) cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_psub (h : P[pc]? = some (.psub d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a - Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_toReal (h : P[pc]? = some (.toReal d q))
    (H : To P t k (mk (pc + 1) (Function.update R d (Pt q : ℝ)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_draw (h : P[pc]? = some (.draw d))
    (H : To P t k (mk (pc + 1) (Function.update R d (t cur)) Pt M I (cur + 1)) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_mul (h : P[pc]? = some (.core (.mul d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a * R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pinc (h : P[pc]? = some (.core (.pinc q)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt q + 1)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.ReleaseProg
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

variable {α : Type*} [MeasurableSpace α]

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

/-! ### Lazy sampling on both sides -/


/-! The noise side. -/

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

end

end NodeStableProj.ReleaseProg
end

section
/-! The abstract random choices of the release program: inversion sampling of the truncated
discrete Laplace law and the Fisher–Yates shuffle. -/

namespace NodeStableProj.ReleaseProg5

/-! ### Fisher–Yates -/

lemma fyIdx_lt (m : ℕ) (u : ℝ) (hm : 0 < m) : fyIdx m u < m := by
  unfold fyIdx
  omega

lemma fyIdx_cast (m : ℕ) (u : ℝ) (hm : 0 < m) (hu : 0 ≤ u) :
    (fyIdx m u : ℤ) = min ⌊u * (m : ℝ)⌋ ((m : ℤ) - 1) := by
  unfold fyIdx
  have h : 0 ≤ ⌊u * (m : ℝ)⌋ := Int.floor_nonneg.2 (mul_nonneg hu (Nat.cast_nonneg _))
  omega

lemma fyArr_inj (c : ℕ → ℕ) (i : ℕ) : Function.Injective (fyArr c i) := by
  induction i with
  | zero => intro a b h; exact h
  | succ i ih =>
    intro a b h
    exact (Equiv.swap i (i + c i)).injective (ih h)

lemma fyArr_lt (N : ℕ) (c : ℕ → ℕ) (i : ℕ) (hc : ∀ j < i, j + c j < N) (x : ℕ)
    (hx : x < N) : fyArr c i x < N := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    have h := hc i (by omega)
    refine ih (fun j hj => hc j (by omega)) _ ?_
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- Later swaps do not move the entry at an earlier position. -/
lemma fyArr_stable (c : ℕ → ℕ) (i n : ℕ) (h : i + 1 ≤ n) : fyArr c n i = fyArr c (i + 1) i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have e : Equiv.swap n (n + c n) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    show fyArr c n (Equiv.swap n (n + c n) i) = _
    rw [e, ih]

end NodeStableProj.ReleaseProg5
end

section
/-! Specifications of the blocks of the release program's preamble. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

lemma i_floor {q a : ℕ} (h : P[pc]? = some (.floor q a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q ⌊R a⌋) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

/-! ### The Fisher–Yates loop -/

lemma chc_lt (t : ℕ → unitInterval) (N j : ℕ) (hj : j < N) : j + chc t N j < N := by
  have := fyIdx_lt (N - j) (t (1 + j)) (by omega)
  unfold chc
  omega

lemma qv_eq (t : ℕ → unitInterval) (N j : ℕ) : qv t N j = fyArr (chc t N) j (j + chc t N j) := by
  unfold qv
  show fyArr (chc t N) j (Equiv.swap j (j + chc t N j) j) = _
  rw [Equiv.swap_apply_left]

lemma qv_lt (t : ℕ → unitInterval) (N j : ℕ) (hj : j < N) : qv t N j < N := by
  rw [qv_eq]
  exact fyArr_lt N _ j (fun i hi => chc_lt t N i (by omega)) _ (chc_lt t N j hj)

lemma qv_inj (t : ℕ → unitInterval) (N i j : ℕ) (h : qv t N i = qv t N j) : i = j := by
  rcases le_total i j with c | c
  all_goals
    have e1 : ∀ a n, a < n → fyArr (chc t N) n a = qv t N a := fun a n h =>
      fyArr_stable _ a n h
    have := fyArr_inj (chc t N) (max i j + 1)
      (show fyArr (chc t N) (max i j + 1) i = fyArr (chc t N) (max i j + 1) j by
        rw [e1 i _ (by omega), e1 j _ (by omega), h])
    exact this

lemma fy_spec (hP : At P pc (fyB pc)) (vs : List ℕ) (hnd : vs.Nodup) (n N : ℕ)
    (hn : vs.length = n) (hnN : n ≤ N) (S A : ℤ) (hS : 4 + (N : ℤ) ≤ S) (hA : S + n ≤ A)
    (I0 : ℤ → ℤ) (hv : ∀ j (h : j < vs.length), I0 (S + j) = vs[j]) (K : ℕ) :
    ∀ (i : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), i + K = n → Pt 23 = i → Pt 12 = n →
      Pt 18 = N → Pt 19 = S → Pt 21 = A → Pt 0 = 0 → Pt 31 = 1 →
      FyInv t vs N S A I0 i I →
      To P t (26 * K + 1) (mk pc R Pt M I (1 + i)) (fun st => ∃ R' Pt' I',
        st = mk (pc + 26) R' Pt' M I' (1 + n) ∧
        (∀ r, r ≠ 7 → r ≠ 9 → R' r = R r) ∧
        (∀ r, (r < 23 ∨ 36 < r) → Pt' r = Pt r) ∧ Pt' 31 = Pt 31 ∧ Pt' 32 = Pt 32 ∧
        FyInv t vs N S A I0 n I') := by
  induction K with
  | zero =>
    intro i R Pt I hi h23 h12 h18 h19 h21 h0 h31 inv
    have : i = n := by omega
    subst this
    refine i_pjle_t (k := 0) (hP 0 (by simp [fyB])) (by rw [h12, h23]) (To.done ?_)
    exact ⟨R, Pt, I, rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, inv⟩
  | succ K ih =>
    intro i R Pt I hi h23 h12 h18 h19 h21 h0 h31 inv
    have hin : i < n := by omega
    have hiN : i < N := by omega
    have hiv : i < vs.length := by omega
    set c := chc t N i with hc
    have hcN : i + c < N := chc_lt t N i hiN
    set q := qv t N i with hq
    have hqN : q < N := qv_lt t N i hiN
    refine To.mono (k := (26 * K + 1) + 26) ?_ (by omega)
    refine i_pjle_f (k := (26 * K + 1) + 25) (hP 0 (by simp [fyB]))
      (by rw [h12, h23]; omega) ?_
    refine i_psub (k := (26 * K + 1) + 24) (hP 1 (by simp [fyB])) ?_
    refine i_draw (k := (26 * K + 1) + 23) (hP 2 (by simp [fyB])) ?_
    refine i_toReal (k := (26 * K + 1) + 22) (hP 3 (by simp [fyB])) ?_
    refine i_mul (k := (26 * K + 1) + 21) (hP 4 (by simp [fyB])) ?_
    refine i_floor (k := (26 * K + 1) + 20) (hP 5 (by simp [fyB])) ?_
    set m := N - i with hm
    have hm0 : 0 < m := by omega
    have em : Pt 18 - Pt 23 = (m : ℤ) := by rw [h18, h23, hm]; omega
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, em, Int.cast_natCast]
    generalize hR1 : Function.update (Function.update (Function.update R 7 (t (1 + i) : ℝ)) 9
      (m : ℝ)) 9 ((t (1 + i) : ℝ) * (m : ℝ)) = R1
    have fr1 : ∀ r, r ≠ 7 → r ≠ 9 → R1 r = R r := by
      intro r a b; rw [← hR1]; simp only [Function.update_apply, a, b, if_false]
    set fl : ℤ := ⌊(t (1 + i) : ℝ) * (m : ℝ)⌋ with hfl
    have hcc : (c : ℤ) = min fl ((m : ℤ) - 1) :=
      fyIdx_cast m _ hm0 (t (1 + i)).2.1
    generalize hP1 : Function.update (Function.update Pt 25 (m : ℤ)) 26 fl = P1
    have p125 : P1 25 = m := by rw [← hP1]; simp [Function.update_apply]
    have p126 : P1 26 = fl := by rw [← hP1]; simp [Function.update_apply]
    have p1f : ∀ r, r ≠ 25 → r ≠ 26 → P1 r = Pt r := by
      intro r a b; rw [← hP1, Function.update_of_ne b, Function.update_of_ne a]
    have main : ∀ P2 : ℕ → ℤ, P2 26 = c → (∀ r, r ≠ 25 → r ≠ 26 → P2 r = Pt r) →
          To P t ((26 * K + 1) + 17) (mk (pc + 9) R1 P2 M I (1 + i + 1)) (fun st => ∃ R' Pt' I',
            st = mk (pc + 26) R' Pt' M I' (1 + n) ∧
            (∀ r, r ≠ 7 → r ≠ 9 → R' r = R r) ∧
            (∀ r, (r < 23 ∨ 36 < r) → Pt' r = Pt r) ∧ Pt' 31 = Pt 31 ∧ Pt' 32 = Pt 32 ∧
            FyInv t vs N S A I0 n I') := by
        intro P2 p226 p2f
        have q0 : P2 0 = 0 := by rw [p2f 0 (by omega) (by omega), h0]
        have q19 : P2 19 = S := by rw [p2f 19 (by omega) (by omega), h19]
        have q21 : P2 21 = A := by rw [p2f 21 (by omega) (by omega), h21]
        have q23 : P2 23 = i := by rw [p2f 23 (by omega) (by omega), h23]
        have q31 : P2 31 = 1 := by rw [p2f 31 (by omega) (by omega), h31]
        refine i_padd (k := (26 * K + 1) + 16) (hP 9 (by simp [fyB])) ?_
        refine i_padd (k := (26 * K + 1) + 15) (hP 10 (by simp [fyB])) ?_
        refine i_iload (k := (26 * K + 1) + 14) (hP 11 (by simp [fyB])) ?_
        refine i_iload (k := (26 * K + 1) + 13) (hP 12 (by simp [fyB])) ?_
        refine i_istore (k := (26 * K + 1) + 12) (hP 13 (by simp [fyB])) ?_
        refine i_istore (k := (26 * K + 1) + 11) (hP 14 (by simp [fyB])) ?_
        have vi : I (A + i) = fyArr (chc t N) i i := inv.arr i hiN
        have vj : I (A + i + c) = q := by
          have := inv.arr (i + c) hcN
          have e : A + ((i + c : ℕ) : ℤ) = A + i + c := by push_cast; ring
          rw [e] at this
          rw [this, hq, qv_eq]
        simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, q21, q23, p226,
          vi, vj]
        generalize hP3 : Function.update (Function.update (Function.update (Function.update P2
          24 (A + (i : ℤ))) 27 (A + (i : ℤ) + (c : ℤ))) 28 (fyArr (chc t N) i i : ℤ)) 29 (q : ℤ)
          = P3
        generalize hI1 : Function.update (Function.update I (A + (i : ℤ)) (q : ℤ))
          (A + (i : ℤ) + (c : ℤ)) (fyArr (chc t N) i i : ℤ) = I1
        have p3f : ∀ r, r ≠ 24 → r ≠ 27 → r ≠ 28 → r ≠ 29 → P3 r = P2 r := by
          intro r a b d e; rw [← hP3]; simp only [Function.update_apply, a, b, d, e, if_false]
        have p329 : P3 29 = q := by rw [← hP3]; simp [Function.update_apply]
        have arr1 : ∀ x < N, I1 (A + x) = fyArr (chc t N) (i + 1) x := by
          intro x hx
          show _ = ((fyArr (chc t N) i (Equiv.swap i (i + chc t N i) x) : ℕ) : ℤ)
          rw [← hc, ← hI1]
          by_cases h1 : x = i + c
          · subst h1
            have e : A + ((i + c : ℕ) : ℤ) = A + i + c := by push_cast; ring
            rw [e, Function.update_self, Equiv.swap_apply_right]
          · have n1 : A + (x : ℤ) ≠ A + i + c := by omega
            rw [Function.update_of_ne n1]
            by_cases h2 : x = i
            · subst h2
              rw [Function.update_self, Equiv.swap_apply_left, hq, qv_eq, ← hc]
            · have n2 : A + (x : ℤ) ≠ A + i := by omega
              rw [Function.update_of_ne n2, Equiv.swap_apply_of_ne_of_ne h2 h1]
              exact inv.arr x hx
        have k1 : ∀ z, (z < A ∨ A + N ≤ z) → I1 z = I z := by
          intro z hz
          rw [← hI1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have vS : I1 (S + i) = vs[i] := by
          rw [k1 _ (Or.inl (by omega)), inv.keep _ (Or.inr (by omega)) (Or.inl (by omega))
            (fun v _ => by omega), hv i hiv]
        refine i_padd (k := (26 * K + 1) + 10) (hP 15 (by simp [fyB])) ?_
        refine i_iload (k := (26 * K + 1) + 9) (hP 16 (by simp [fyB])) ?_
        refine i_psub (k := (26 * K + 1) + 8) (hP 17 (by simp [fyB])) ?_
        refine i_psub (k := (26 * K + 1) + 7) (hP 18 (by simp [fyB])) ?_
        refine i_padd (k := (26 * K + 1) + 6) (hP 19 (by simp [fyB])) ?_
        refine i_istore (k := (26 * K + 1) + 5) (hP 20 (by simp [fyB])) ?_
        refine i_pset (k := (26 * K + 1) + 4) (hP 21 (by simp [fyB])) ?_
        refine i_padd (k := (26 * K + 1) + 3) (hP 22 (by simp [fyB])) ?_
        refine i_istore (k := (26 * K + 1) + 2) (hP 23 (by simp [fyB])) ?_
        refine i_pinc (k := (26 * K + 1) + 1) (hP 24 (by simp [fyB])) ?_
        refine i_pjle_t (k := 26 * K + 1) (hP 25 (by simp [fyB])) le_rfl ?_
        have a0 : P3 0 = 0 := by rw [p3f 0 (by omega) (by omega) (by omega) (by omega), q0]
        have a19 : P3 19 = S := by rw [p3f 19 (by omega) (by omega) (by omega) (by omega), q19]
        have a23 : P3 23 = i := by rw [p3f 23 (by omega) (by omega) (by omega) (by omega), q23]
        have a31 : P3 31 = 1 := by rw [p3f 31 (by omega) (by omega) (by omega) (by omega), q31]
        have eneg : (0 : ℤ) - (vs[i] : ℤ) - 1 = -(vs[i] : ℤ) - 1 := by ring
        simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, a0, a19, a23,
          a31, p329, vS, eneg]
        generalize hP4 : Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update P3 30
          (S + (i : ℤ))) 33 (vs[i] : ℤ)) 34 (0 - (vs[i] : ℤ))) 34 (-(vs[i] : ℤ) - 1)) 35
          ((q : ℤ) + 1)) 36 4) 36 (4 + (q : ℤ))) 23 ((i : ℤ) + 1) = P4
        generalize hI2 : Function.update (Function.update I1 (-(vs[i] : ℤ) - 1) ((q : ℤ) + 1))
          (4 + (q : ℤ)) (vs[i] : ℤ) = I2
        have p4f : ∀ r, r ≠ 23 → r ≠ 30 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → P4 r = P3 r := by
          intro r a b d e f g; rw [← hP4]
          simp only [Function.update_apply, a, b, d, e, f, g, if_false]
        have P4all : ∀ r, (r < 23 ∨ 36 < r ∨ r = 31 ∨ r = 32) → P4 r = Pt r := by
          intro r hr
          rw [p4f r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            p3f r (by omega) (by omega) (by omega) (by omega), p2f r (by omega) (by omega)]
        have p423 : P4 23 = ((i + 1 : ℕ) : ℤ) := by rw [← hP4]; simp [Function.update_apply]
        have k2 : ∀ z, z ≠ -(vs[i] : ℤ) - 1 → z ≠ 4 + q → I2 z = I1 z := by
          intro z a b; rw [← hI2, Function.update_of_ne b, Function.update_of_ne a]
        have w4 : I2 (4 + q) = vs[i] := by rw [← hI2, Function.update_self]
        have wneg : I2 (-(vs[i] : ℤ) - 1) = q + 1 := by
          rw [← hI2, Function.update_of_ne (by omega), Function.update_self]
        have inv' : FyInv t vs N S A I0 (i + 1) I2 := by
          refine ⟨fun x hx => ?_, fun j hj hji => ?_, fun x hx h => ?_, fun z h1 h2 h3 => ?_⟩
          · rw [k2 _ (by omega) (by omega)]
            exact arr1 x hx
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hji with h | h
            · have hjN : j < N := by omega
              have hqj := qv_lt t N j hjN
              have ne : qv t N j ≠ q := fun e => by
                have := qv_inj t N j i e; omega
              have nv : vs[j] ≠ vs[i] := fun e => by
                have := (List.Nodup.getElem_inj_iff hnd).1 e; omega
              obtain ⟨d1, d2⟩ := inv.done j hj h
              constructor
              · rw [k2 _ (by omega) (by omega), k1 _ (Or.inl (by omega))]; exact d1
              · rw [k2 _ (by omega) (by omega), k1 _ (Or.inl (by omega))]; exact d2
            · subst h
              exact ⟨wneg, w4⟩
          · have hxq : x ≠ q := h i (by omega)
            rw [k2 _ (by omega) (by omega), k1 _ (Or.inl (by omega))]
            exact inv.zero x hx (fun j hj => h j (by omega))
          · have h3' := h3 vs[i] (List.getElem_mem _)
            rw [k2 z h3' (by omega), k1 z h2]
            exact inv.keep z h1 h2 h3
        refine (ih (i + 1) R1 P4 I2 (by omega) p423 ?_ ?_ ?_ ?_ ?_ ?_ inv').trans
          (k2 := 0) (fun st h => To.done ?_) (by omega)
        · rw [P4all 12 (by omega), h12]
        · rw [P4all 18 (by omega), h18]
        · rw [P4all 19 (by omega), h19]
        · rw [P4all 21 (by omega), h21]
        · rw [P4all 0 (by omega), h0]
        · rw [P4all 31 (by omega), h31]
        obtain ⟨R', Pt', I', rfl, frr, frp, f31, f32, inv''⟩ := h
        refine ⟨R', Pt', I', rfl, fun r a b => by rw [frr r a b, fr1 r a b],
          fun r hr => by rw [frp r hr, P4all r (by omega)],
          by rw [f31, P4all 31 (by omega)], by rw [f32, P4all 32 (by omega)], inv''⟩
    by_cases h : (m : ℤ) ≤ fl
    · refine i_pjle_t (k := (26 * K + 1) + 19) (hP 6 (by simp [fyB]))
        (by rw [p125, p126]; exact h) ?_
      refine i_psub (k := (26 * K + 1) + 18) (hP 8 (by simp [fyB])) ?_
      refine (main _ ?_ ?_).mono (by omega)
      · rw [Function.update_self, p125, p1f 31 (by omega) (by omega), h31]; omega
      · intro r a b; rw [Function.update_of_ne b, p1f r a b]
    · refine i_pjle_f (k := (26 * K + 1) + 19) (hP 6 (by simp [fyB]))
        (by rw [p125, p126]; exact h) ?_
      refine i_pjle_t (k := (26 * K + 1) + 18) (hP 7 (by simp [fyB])) le_rfl ?_
      exact (main P1 (by rw [p126]; omega) p1f).mono (by omega)

end NodeStableProj.ReleaseProg5
end

section
/-! The laws of the random choices read from the tape: the head of the tape, inversion sampling
and the Fisher–Yates indices. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main MeasureTheory
open scoped ENNReal unitInterval

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProg5.fy_spec := @NodeStableProj.ReleaseProg5.fy_spec
