-- Prove2me | solution 1 for NodeStableProj.Main.prog_param_stage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:33:40.240427+00:00
-- url     : https://prove2.me/submissions/3cac0066-f046-4e55-9400-513fd6855791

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

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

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

lemma i_pmul (h : P[pc]? = some (.pmul d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a * Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_toReal (h : P[pc]? = some (.toReal d q))
    (H : To P t k (mk (pc + 1) (Function.update R d (Pt q : ℝ)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_exp (h : P[pc]? = some (.exp d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.exp (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_log (h : P[pc]? = some (.log d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.log (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_const {v : ℝ} (h : P[pc]? = some (.core (.const d v)))
    (H : To P t k (mk (pc + 1) (Function.update R d v) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_add (h : P[pc]? = some (.core (.add d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a + R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_sub (h : P[pc]? = some (.core (.sub d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a - R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_mul (h : P[pc]? = some (.core (.mul d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a * R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_div (h : P[pc]? = some (.core (.div d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a / R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_store (h : P[pc]? = some (.core (.store q i)))
    (H : To P t k (mk (pc + 1) R Pt (Function.update M (Pt q) (R i)) I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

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
/-! Lemma B.1 on an arbitrary encoding: normalise and sort the edge list, then run the program for
the sorted input. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgG
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### Resetting registers -/

lemma reset_spec (rs : List ℕ) : ∀ (pc : ℕ) (Pt : ℕ → ℤ), At P pc (resetB rs) →
    To P t rs.length (mk pc R Pt M I cur) (fun st => ∃ Pt',
      st = mk (pc + rs.length) R Pt' M I cur ∧ ∀ r, Pt' r = if r ∈ rs then 0 else Pt r) := by
  induction rs with
  | nil => intro pc Pt _; exact To.done ⟨Pt, rfl, fun r => by simp⟩
  | cons a rs ih =>
    intro pc Pt hP
    have h1 : At P (pc + 1) (resetB rs) :=
      At.right (a := [c_ (.pset a 0)]) (b := resetB rs) hP rfl
    refine i_pset (hP 0 (by simp [resetB])) ?_
    refine (ih (pc + 1) _ h1).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q, rfl, hQ⟩ := h
    refine ⟨Q, by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1], fun r => ?_⟩
    rw [hQ]
    by_cases h : r ∈ rs
    · simp [h]
    · by_cases h' : r = a
      · subst h'; simp [h]
      · simp [h, h']

end NodeStableProj.ReleaseProgG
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

end NodeStableProj.ReleaseProg5
end

section
/-! Shared facts for the preamble of the release program. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### Positions of the blocks -/

lemma resetR_spec (rs : List ℕ) : ∀ (pc : ℕ) (R : ℕ → ℝ), At P pc (resetRB rs) →
    To P t rs.length (mk pc R Pt M I cur) (fun st => ∃ R',
      st = mk (pc + rs.length) R' Pt M I cur ∧ ∀ r, R' r = if r ∈ rs then 0 else R r) := by
  induction rs with
  | nil => intro pc R _; exact To.done ⟨R, rfl, fun r => by simp⟩
  | cons a rs ih =>
    intro pc R hP
    have h1 : At P (pc + 1) (resetRB rs) :=
      At.right (a := [c_ (.const a 0)]) (b := resetRB rs) hP rfl
    refine i_const (hP 0 (by simp [resetRB])) ?_
    refine (ih (pc + 1) _ h1).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨R', rfl, hR⟩ := h
    refine ⟨R', by rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1], fun r => ?_⟩
    rw [hR]
    by_cases h : r ∈ rs
    · simp [h]
    · by_cases h' : r = a
      · subst h'; simp [h]
      · simp [h, h']

lemma sqrt_exp_log (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x * (1 / 2)) = √x := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]

/-! ### The second part: the padded graph and the parameters -/

lemma ptr_fr {Pt Pt' : ℕ → ℤ} (h : ∀ r, r ∉ ptrU → Pt r = 0) (l : List ℕ)
    (hl : ∀ y ∈ l, y ∈ ptrU) (f : ∀ r, r ∉ l → Pt' r = Pt r) : ∀ r, r ∉ ptrU → Pt' r = 0 := by
  intro r hr
  rw [f r (fun c => hr (hl r c)), h r hr]

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble: the noisy degree bound and the privacy parameter. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

set_option maxHeartbeats 2000000 in
lemma param_part (hP : Parts P) (D n m N : ℕ) (hD : 1 ≤ D) (hN : 1 ≤ N) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (R : ℕ → ℝ) (g1 : Rg ε δ R) (Pt : ℕ → ℤ) (g : PgA D n m N Pt)
    (I : ℤ → ℤ) :
    To P t 100 (mk 140 R Pt (M2 ε δ) I cur) (fun st => ∃ I', st =
        mk 238 (fun _ => 0) (fun _ => 0) (M0f (epsT D ε δ N)) I' cur ∧
        I' = Function.update (Function.update (Function.update (Function.update I
          (4 + N + 2 * m) 0) 2 N) 3 m) 1 (dHat D ε δ N)) := by
  have g0 : Pt 0 = 0 := g.out 0 (by decide)
  have r0 : R 0 = 0 := g1.out 0 (by decide)
  -- the three cells
  have s1 : To P t 9 (mk 140 R Pt (M2 ε δ) I cur) (fun st => ∃ Q,
      st = mk 149 R Q (M2 ε δ) (Function.update (Function.update (Function.update I
        (4 + N + 2 * m) 0) 2 N) 3 m) cur ∧ (∀ r, r ≠ 22 → Q r = Pt r)) := by
    have h := hP.p140
    have e : (4 : ℤ) + N + m + m = 4 + N + 2 * m := by ring
    refine i_pset (h 0 (by simp [cellsB])) ?_
    refine i_padd (h 1 (by simp [cellsB])) ?_
    refine i_padd (h 2 (by simp [cellsB])) ?_
    refine i_padd (h 3 (by simp [cellsB])) ?_
    refine i_istore (h 4 (by simp [cellsB])) ?_
    refine i_pset (h 5 (by simp [cellsB])) ?_
    refine i_istore (h 6 (by simp [cellsB])) ?_
    refine i_pset (h 7 (by simp [cellsB])) ?_
    refine i_istore (h 8 (by simp [cellsB])) (To.done ?_)
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, g.p18, g.p13, g0, e]
    refine ⟨_, rfl, fun r a => ?_⟩
    simp only [Function.update_apply, a, if_false]
  refine s1.trans (k2 := 91) (fun st h => ?_) (by omega)
  obtain ⟨Q1, rfl, f1⟩ := h
  generalize hI1 : Function.update (Function.update (Function.update I
    (4 + N + 2 * m) 0) 2 (N : ℤ)) 3 (m : ℤ) = I1
  set lam := lamN ε δ N with hlam
  set L6 := Real.log (6 / δ) with hL6
  have hL60 : 0 < L6 := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ]; linarith
  have hlam0 : 0 < lam := by
    rw [hlam]
    unfold lamN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : 1 < 18 * (N : ℝ) / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h1 := Real.log_pos this
    have h2 : 0 < √(Real.log (6 / δ)) := Real.sqrt_pos.2 hL60
    positivity
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set Y : ℝ := 9216 * (lam * √(D : ℝ) + lam ^ 2) with hY
  have hY0 : 0 < Y := by
    rw [hY]
    have := Real.sqrt_pos.2 hD0
    positivity
  set Dh := dHat D ε δ N with hDh
  have hDhZ : (Dh : ℤ) = D + ⌈Y⌉ := by
    have h0 : 0 ≤ ⌈Y⌉ := le_of_lt (Int.ceil_pos.2 hY0)
    rw [hDh]
    unfold dHat
    rw [← hlam, ← hY, ← Int.ceil_toNat, Nat.cast_add, Int.toNat_of_nonneg h0]
  have hDh0 : (0 : ℝ) < Dh := by
    have : 1 ≤ Dh := by rw [hDh]; unfold dHat; omega
    have : (1 : ℝ) ≤ Dh := by exact_mod_cast this
    linarith
  have c18 : Q1 18 = N := by rw [f1 18 (by decide), g.p18]
  have c11 : Q1 11 = D := by rw [f1 11 (by decide), g.p11]
  have c0 : Q1 0 = 0 := by rw [f1 0 (by decide), g0]
  have s2 : To P t 30 (mk 149 R Q1 (M2 ε δ) I1 cur) (fun st => ∃ R' Q,
      st = mk 179 R' Q (M2 ε δ) (Function.update I1 1 Dh) cur ∧ R' 10 = L6 ∧ R' 3 = ε / 2 ∧
      (∀ r, r ∉ regsR → R' r = 0) ∧ Q 24 = Dh ∧
      (∀ r, r ≠ 22 → r ≠ 24 → Q r = Q1 r)) := by
    have h := hP.p149
    refine i_toReal (h 0 (by simp [dhB])) ?_
    refine i_log (h 1 (by simp [dhB])) ?_
    refine i_const (h 2 (by simp [dhB])) ?_
    refine i_mul (h 3 (by simp [dhB])) ?_
    refine i_exp (h 4 (by simp [dhB])) ?_
    refine i_pset (h 5 (by simp [dhB])) ?_
    refine i_pmul (h 6 (by simp [dhB])) ?_
    refine i_toReal (h 7 (by simp [dhB])) ?_
    refine i_div (h 8 (by simp [dhB])) ?_
    refine i_log (h 9 (by simp [dhB])) ?_
    refine i_const (h 10 (by simp [dhB])) ?_
    refine i_div (h 11 (by simp [dhB])) ?_
    refine i_log (h 12 (by simp [dhB])) ?_
    refine i_log (h 13 (by simp [dhB])) ?_
    refine i_const (h 14 (by simp [dhB])) ?_
    refine i_mul (h 15 (by simp [dhB])) ?_
    refine i_exp (h 16 (by simp [dhB])) ?_
    refine i_mul (h 17 (by simp [dhB])) ?_
    refine i_div (h 18 (by simp [dhB])) ?_
    refine i_mul (h 19 (by simp [dhB])) ?_
    refine i_mul (h 20 (by simp [dhB])) ?_
    refine i_add (h 21 (by simp [dhB])) ?_
    refine i_const (h 22 (by simp [dhB])) ?_
    refine i_mul (h 23 (by simp [dhB])) ?_
    refine i_sub (h 24 (by simp [dhB])) ?_
    refine i_floor (h 25 (by simp [dhB])) ?_
    refine i_psub (h 26 (by simp [dhB])) ?_
    refine i_padd (h 27 (by simp [dhB])) ?_
    refine i_pset (h 28 (by simp [dhB])) ?_
    refine i_istore (h 29 (by simp [dhB])) (To.done ?_)
    have esD : Real.exp (Real.log (D : ℝ) * (1 / 2)) = √(D : ℝ) := sqrt_exp_log _ hD0
    have esL : Real.exp (Real.log L6 * (1 / 2)) = √L6 := sqrt_exp_log _ hL60
    have e18 : ((18 * (N : ℤ) : ℤ) : ℝ) = 18 * (N : ℝ) := by push_cast; ring
    have elam : Real.log (18 * (N : ℝ) / δ) * √L6 / (ε / 2) = lam := by
      rw [hlam, hL6]; rfl
    have eY : 9216 * (lam * √(D : ℝ) + lam * lam) = Y := by rw [hY]; ring
    have eD : (D : ℤ) + (0 - ⌊(0 : ℝ) - Y⌋) = (Dh : ℤ) := by
      rw [hDhZ, zero_sub, zero_sub, Int.floor_neg, neg_neg]
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c18, c11, c0, r0,
      g1.r2, g1.r3, Int.cast_natCast, esD, ← hL6, esL, e18, elam, eY, eD]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, g1.r3]
    · intro r hr
      have ne : ∀ y ∈ regsR, r ≠ y := fun y hy e => hr (by rw [e]; exact hy)
      simp only [Function.update_apply, ne 7 (by decide), ne 9 (by decide), ne 10 (by decide),
        ne 11 (by decide), ne 12 (by decide), ne 13 (by decide), if_false]
      exact g1.out r hr
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    · intro r a b; simp only [Function.update_apply, a, b, if_false]
  refine s2.trans (k2 := 61) (fun st h => ?_) (by omega)
  obtain ⟨R2, Q2, rfl, r210, r23, rz2, q224, f2⟩ := h
  set et := epsT D ε δ N with het
  have q20 : Q2 0 = 0 := by rw [f2 0 (by decide) (by decide), c0]
  have q231 : Q2 31 = 1 := by
    rw [f2 31 (by decide) (by decide), f1 31 (by decide), g.p31]
  have r20 : R2 0 = 0 := rz2 0 (by decide)
  have eM : Function.update (Function.update (M2 ε δ) 0 et) 1 0 = M0f et := by
    funext z
    unfold M2 M0f
    by_cases h1 : z = 1
    · subst h1; simp
    by_cases h0 : z = 0
    · subst h0; simp
    rw [Function.update_of_ne h1, Function.update_of_ne h0]
    by_cases h : 0 ≤ z
    · rw [if_pos h, if_pos h, List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    · rw [if_neg h, if_neg h]
  have s3 : To P t 10 (mk 179 R2 Q2 (M2 ε δ) (Function.update I1 1 Dh) cur) (fun st => ∃ R',
      st = mk 189 R' Q2 (M0f et) (Function.update I1 1 Dh) cur ∧
      (∀ r, r ∉ regsR → R' r = 0)) := by
    have h := hP.p179
    refine i_toReal (h 0 (by simp [epB])) ?_
    refine i_mul (h 1 (by simp [epB])) ?_
    refine i_log (h 2 (by simp [epB])) ?_
    refine i_const (h 3 (by simp [epB])) ?_
    refine i_mul (h 4 (by simp [epB])) ?_
    refine i_exp (h 5 (by simp [epB])) ?_
    refine i_mul (h 6 (by simp [epB])) ?_
    refine i_div (h 7 (by simp [epB])) ?_
    refine i_store (h 8 (by simp [epB])) ?_
    refine i_store (h 9 (by simp [epB])) (To.done ?_)
    have hpos : 0 < (Dh : ℝ) * L6 := mul_pos hDh0 hL60
    have es : Real.exp (Real.log ((Dh : ℝ) * L6) * (1 / 2)) = √((Dh : ℝ) * L6) :=
      sqrt_exp_log _ hpos
    have ee : 1 / 2 * (ε / 2) / √((Dh : ℝ) * L6) = et := by
      rw [het, hDh, hL6]; rfl
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, q224, r210, r23, r20,
      q20, q231, Int.cast_natCast, es, ee, eM]
    refine ⟨_, rfl, fun r hr => ?_⟩
    have ne : ∀ y ∈ regsR, r ≠ y := fun y hy e => hr (by rw [e]; exact hy)
    simp only [Function.update_apply, ne 7 (by decide), ne 12 (by decide), if_false]
    exact rz2 r hr
  refine s3.trans (k2 := 49) (fun st h => ?_) (by omega)
  obtain ⟨R3, rfl, rz3⟩ := h
  have e13 : regsR.length = 13 := rfl
  refine (resetR_spec regsR 189 R3 hP.p189).trans (k2 := 36) (fun st h => ?_) (by omega)
  obtain ⟨R4, rfl, r4⟩ := h
  have e202 : 189 + regsR.length = 202 := rfl
  rw [e202]
  have e36 : ptrU.length = 36 := rfl
  refine (reset_spec ptrU 202 Q2 hP.p202).trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  obtain ⟨Q4, rfl, q4⟩ := h
  have e238 : 202 + ptrU.length = 238 := rfl
  have ez : R4 = fun _ => 0 := by
    funext r
    rw [r4]
    split
    · rfl
    · next h => exact rz3 r h
  have eq0 : Q4 = fun _ => 0 := by
    funext r
    rw [q4]
    split
    · rfl
    · next h =>
      have o : ∀ r, r ∉ ptrU → Q2 r = 0 := ptr_fr g.out [22, 24] (by decide)
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [f2 r hr.1 hr.2, f1 r hr.1])
      exact o r h
  refine ⟨Function.update I1 1 Dh, ?_, ?_⟩
  · rw [e238, ez, eq0]
  · rw [← hI1]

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

theorem solution : type_of% @NodeStableProj.ReleaseProg5.param_part := @NodeStableProj.ReleaseProg5.param_part
