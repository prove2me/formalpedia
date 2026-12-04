-- Prove2me | solution 1 for NodeStableProj.Main.prog_relabel_stage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:02:31.596921+00:00
-- url     : https://prove2.me/submissions/75488775-41a4-49ad-b548-cc56a578c1b1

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

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pcopy (h : P[pc]? = some (.core (.pcopy q i)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt i)) M I cur) Q) :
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
/-! The relabelling program: replace vertex labels by their ranks, run the program for the vertex
set `[n]` (relocated), translate the output back. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProgE
open NodeStableProj.Main SmaleNinth MeasureTheory
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ}

/-! ### The loops of the preprocessing -/

lemma rew_spec (hP : At P pc (rewB pc)) (N : ℕ) :
    ∀ (c : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 0 = 0 → Pt 31 = 1 → Pt 76 = c → Pt 74 = c + N →
      0 ≤ c → (∀ j : ℕ, j < N → 0 ≤ I (c + j)) →
      To P t (8 * N + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 8) R Pt' M I' cur ∧
        (∀ q, q ≠ 76 → q ≠ 78 → q ≠ 79 → q ≠ 80 → Pt' q = Pt q) ∧
        (∀ j : ℕ, j < N → I' (c + j) = I (-(I (c + j)) - 1)) ∧
        (∀ z, (z < c ∨ c + N ≤ z) → I' z = I z)) := by
  induction N with
  | zero =>
    intro c Pt I _ _ h76 h74 _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [rewB])) (by rw [h74, h76]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ _ => rfl, fun j hj => by omega, fun _ _ => rfl⟩
  | succ N ih =>
    intro c Pt I h0 h31 h76 h74 hc hpos
    push_cast at h74
    have p0 : 0 ≤ I c := by simpa using hpos 0 (by omega)
    refine To.mono (k := (8 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [rewB])) (by rw [h74, h76]; omega) ?_
    refine i_iload (hP 1 (by simp [rewB])) ?_
    refine i_psub (hP 2 (by simp [rewB])) ?_
    refine i_psub (hP 3 (by simp [rewB])) ?_
    refine i_iload (hP 4 (by simp [rewB])) ?_
    refine i_istore (hP 5 (by simp [rewB])) ?_
    refine i_padd (hP 6 (by simp [rewB])) ?_
    refine i_pjle_t (hP 7 (by simp [rewB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h31, h76, zero_sub]
    generalize hQ : Function.update (Function.update (Function.update (Function.update
      (Function.update Pt 79 (I c)) 80 (-I c)) 80 (-I c - 1)) 78 (I (-I c - 1))) 76 (c + 1) = Q
    have low : ∀ q, q ≠ 76 → q ≠ 78 → q ≠ 79 → q ≠ 80 → Q q = Pt q := by
      intro q a b d e
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, e, if_false]
    have w76 : Q 76 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update I c (I (-I c - 1)) = I1
    have k1 : ∀ z, z ≠ c → I1 z = I z := by
      intro z a; rw [← hI1, Function.update_of_ne a]
    have v0 : I1 c = I (-I c - 1) := by rw [← hI1, Function.update_self]
    have e : ∀ j : ℕ, c + 1 + (j : ℤ) = c + ((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
    have hpos' : ∀ j : ℕ, j < N → 0 ≤ I1 (c + 1 + j) := by
      intro j hj
      rw [k1 _ (by omega), e]
      exact hpos _ (by omega)
    refine (ih (c + 1) Q I1
      (by rw [low 0 (by omega) (by omega) (by omega) (by omega)]; exact h0)
      (by rw [low 31 (by omega) (by omega) (by omega) (by omega)]; exact h31) w76
      (by rw [low 74 (by omega) (by omega) (by omega) (by omega), h74]; ring) (by omega)
      hpos').trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a, keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d f => by rw [k q a b d f, low q a b d f], fun j hj => ?_,
      fun z hz => ?_⟩
    · cases j with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [keep c (Or.inl (by omega)), v0]
      | succ j =>
        have h := a j (by omega)
        have hp : 0 ≤ I (c + ((j + 1 : ℕ) : ℤ)) := hpos _ hj
        rw [e, k1 (c + ((j + 1 : ℕ) : ℤ)) (by omega), k1 _ (by omega)] at h
        exact h
    · push_cast at hz
      rw [keep z (by omega), k1 z (by omega)]

lemma clr_spec (hP : At P pc (clrB pc)) (x : List ℕ) :
    ∀ (c : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 0 = 0 → Pt 31 = 1 → Pt 76 = c →
      Pt 73 = c + x.length → 0 ≤ c → (∀ j (h : j < x.length), I (c + j) = x[j]) →
      To P t (7 * x.length + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 7) R Pt' M I' cur ∧
        (∀ q, q ≠ 76 → q ≠ 79 → q ≠ 80 → Pt' q = Pt q) ∧
        (∀ v ∈ x, I' (-(v : ℤ) - 1) = 0) ∧
        (∀ z, (∀ v ∈ x, z ≠ -(v : ℤ) - 1) → I' z = I z)) := by
  induction x with
  | nil =>
    intro c Pt I _ _ h76 h73 _ _
    refine i_pjle_t (k := 0) (hP 0 (by simp [clrB])) (by rw [h73, h76]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun v hv => by simp at hv, fun _ _ => rfl⟩
  | cons v x ih =>
    intro c Pt I h0 h31 h76 h73 hc hx
    have lz : ((v :: x).length : ℤ) = x.length + 1 := by simp
    rw [lz] at h73
    have hI0 : I c = v := by
      have := hx 0 (by simp)
      simpa using this
    refine To.mono (k := (7 * x.length + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) ?_
      (by rw [List.length_cons]; omega)
    refine i_pjle_f (hP 0 (by simp [clrB])) (by rw [h73, h76]; omega) ?_
    refine i_iload (hP 1 (by simp [clrB])) ?_
    refine i_psub (hP 2 (by simp [clrB])) ?_
    refine i_psub (hP 3 (by simp [clrB])) ?_
    refine i_istore (hP 4 (by simp [clrB])) ?_
    refine i_padd (hP 5 (by simp [clrB])) ?_
    refine i_pjle_t (hP 6 (by simp [clrB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h31, h76, hI0,
      zero_sub]
    generalize hQ : Function.update (Function.update (Function.update
      (Function.update Pt 79 (v : ℤ)) 80 (-(v : ℤ))) 80 (-(v : ℤ) - 1)) 76 (c + 1) = Q
    have low : ∀ q, q ≠ 76 → q ≠ 79 → q ≠ 80 → Q q = Pt q := by
      intro q a b d
      rw [← hQ]
      simp only [Function.update_apply, a, b, d, if_false]
    have w76 : Q 76 = c + 1 := by rw [← hQ]; simp [Function.update_apply]
    generalize hI1 : Function.update I (-(v : ℤ) - 1) 0 = I1
    have k1 : ∀ z, z ≠ -(v : ℤ) - 1 → I1 z = I z := by
      intro z a; rw [← hI1, Function.update_of_ne a]
    have v0 : I1 (-(v : ℤ) - 1) = 0 := by rw [← hI1, Function.update_self]
    have hx' : ∀ j (h : j < x.length), I1 (c + 1 + j) = x[j] := by
      intro j hj
      rw [k1 _ (by omega)]
      have := hx (j + 1) (by simpa using hj)
      have e : c + ((j + 1 : ℕ) : ℤ) = c + 1 + j := by push_cast; ring
      rw [e] at this
      simpa using this
    refine (ih (c + 1) Q I1 (by rw [low 0 (by omega) (by omega) (by omega)]; exact h0)
      (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31) w76
      (by rw [low 73 (by omega) (by omega) (by omega), h73]; ring) (by omega) hx').trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q', I', rfl, k, a, keep⟩ := h
    refine ⟨Q', I', rfl, fun q a b d => by rw [k q a b d, low q a b d], fun w hw => ?_,
      fun z hz => ?_⟩
    · by_cases h : w ∈ x
      · exact a w h
      · have e : w = v := by simpa [h] using hw
        subst e
        rw [keep _ (fun u hu => ?_), v0]
        intro h'
        exact h (by rw [show w = u by omega]; exact hu)
    · rw [keep z (fun w hw => hz w (List.mem_cons_of_mem _ hw)),
        k1 z (hz v List.mem_cons_self)]

end NodeStableProj.ReleaseProgE
end

section
/-! The abstract random choices of the release program: inversion sampling of the truncated
discrete Laplace law and the Fisher–Yates shuffle. -/

namespace NodeStableProj.ReleaseProg5

/-! ### Fisher–Yates -/

lemma fyArr_inj (c : ℕ → ℕ) (i : ℕ) : Function.Injective (fyArr c i) := by
  induction i with
  | zero => intro a b h; exact h
  | succ i ih =>
    intro a b h
    exact (Equiv.swap i (i + c i)).injective (ih h)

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

/-! ### Copying a block of cells to a disjoint place -/

lemma mv_spec (hP : At P pc (mvB pc)) (n : ℕ) :
    ∀ (i o : ℤ) (Pt : ℕ → ℤ) (I : ℤ → ℤ), Pt 31 = 1 → Pt 40 = i → Pt 45 = o →
      Pt 41 = i + n → (o + n ≤ i ∨ i + n ≤ o) →
      To P t (6 * n + 1) (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
        st = mk (pc + 6) R Pt' M I' cur ∧
        (∀ r, r ≠ 40 → r ≠ 45 → r ≠ 60 → Pt' r = Pt r) ∧
        (∀ k : ℕ, k < n → I' (o + k) = I (i + k)) ∧
        (∀ z, z < o ∨ o + n ≤ z → I' z = I z)) := by
  induction n with
  | zero =>
    intro i o Pt I h31 h40 h45 h41 hio
    refine i_pjle_t (k := 0) (hP 0 (by simp [mvB])) (by rw [h41, h40]; simp) (To.done ?_)
    exact ⟨Pt, I, rfl, fun _ _ _ _ => rfl, fun k h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro i o Pt I h31 h40 h45 h41 hio
    push_cast at h41 hio
    refine To.mono (k := (6 * n + 1) + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_pjle_f (hP 0 (by simp [mvB])) (by rw [h41, h40]; omega) ?_
    refine i_iload (hP 1 (by simp [mvB])) ?_
    refine i_istore (hP 2 (by simp [mvB])) ?_
    refine i_padd (hP 3 (by simp [mvB])) ?_
    refine i_padd (hP 4 (by simp [mvB])) ?_
    refine i_pjle_t (hP 5 (by simp [mvB])) le_rfl ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h31, h40, h45]
    generalize hQ : Function.update (Function.update (Function.update Pt 60 (I i)) 40 (i + 1))
      45 (o + 1) = Q
    have low : ∀ r, r ≠ 40 → r ≠ 45 → r ≠ 60 → Q r = Pt r := by
      intro r a b c
      rw [← hQ]
      simp only [Function.update_apply, a, b, c, if_false]
    have w40 : Q 40 = i + 1 := by rw [← hQ]; simp [Function.update_apply]
    have w45 : Q 45 = o + 1 := by rw [← hQ]; simp [Function.update_apply]
    refine (ih (i + 1) (o + 1) Q (Function.update I o (I i))
      (by rw [low 31 (by omega) (by omega) (by omega)]; exact h31) w40 w45
      (by rw [low 41 (by omega) (by omega) (by omega), h41]; ring) (by omega)).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    obtain ⟨Q3, I3, rfl, F3, a3, keep3⟩ := h
    refine ⟨Q3, I3, rfl, fun r a b c => by rw [F3 r a b c, low r a b c], fun k hk => ?_,
      fun z hz => ?_⟩
    · cases k with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [keep3 o (Or.inl (by omega)), Function.update_self]
      | succ k =>
        have h := a3 k (by omega)
        have e1 : o + 1 + (k : ℤ) = o + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e1, e2] at h
        rw [h, Function.update_of_ne (by omega)]
    · push_cast at hz
      rw [keep3 z (by omega), Function.update_of_ne (by omega)]

/-! ### The Fisher–Yates loop -/

lemma qv_inj (t : ℕ → unitInterval) (N i j : ℕ) (h : qv t N i = qv t N j) : i = j := by
  rcases le_total i j with c | c
  all_goals
    have e1 : ∀ a n, a < n → fyArr (chc t N) n a = qv t N a := fun a n h =>
      fyArr_stable _ a n h
    have := fyArr_inj (chc t N) (max i j + 1)
      (show fyArr (chc t N) (max i j + 1) i = fyArr (chc t N) (max i j + 1) j by
        rw [e1 i _ (by omega), e1 j _ (by omega), h])
    exact this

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

/-! ### The input -/

lemma in_neg (L : List ℤ) (z : ℤ) (hz : z < 0) : I0f L z = 0 := by
  unfold I0f; rw [if_neg (by omega)]

/-! ### The second part: the padded graph and the parameters -/

lemma ptr_fr {Pt Pt' : ℕ → ℤ} (h : ∀ r, r ∉ ptrU → Pt r = 0) (l : List ℕ)
    (hl : ∀ y ∈ l, y ∈ ptrU) (f : ∀ r, r ∉ l → Pt' r = Pt r) : ∀ r, r ∉ ptrU → Pt' r = 0 := by
  intro r hr
  rw [f r (fun c => hr (hl r c)), h r hr]

lemma neg_ne (vs : List ℕ) (z : ℤ) (hz : 0 ≤ z) : ∀ v ∈ vs, z ≠ -(v : ℤ) - 1 :=
  fun v _ => by omega

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble: rewriting the edges and restoring the memory. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

lemma relab_cells (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ x ∈ natflat es, x ∈ vs) (n m N : ℕ) (hn : vs.length = n) (hm : es.length = m)
    (S A : ℤ) (hS : S = N + 2 * m + 5) (hA : A = S + n + 2 * m) (I2 I3 I4 I5 I6 : ℤ → ℤ)
    (inv : FyInv t vs N S A I2 n I3) (hnf : (natflat es).length = 2 * m)
    (eI3 : ∀ (j : ℕ) (hj : j < (natflat es).length),
      I3 (S + n + j) = ((natflat es)[j] : ℤ))
    (unt : ∀ z : ℤ, z < 4 → (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I3 z = I0f (inL D vs es) z)
    (a4 : ∀ j : ℕ, j < 2 * m → I4 (S + n + j) = I3 (-(I3 (S + n + j)) - 1))
    (keep4 : ∀ z : ℤ, (z < S + n ∨ S + n + ((2 * m : ℕ) : ℤ) ≤ z) → I4 z = I3 z)
    (a5 : ∀ j : ℕ, j < 2 * m → I5 (4 + N + j) = I4 (S + n + j))
    (keep5 : ∀ z : ℤ, (z < 4 + N ∨ 4 + (N : ℤ) + ((2 * m : ℕ) : ℤ) ≤ z) → I5 z = I4 z)
    (a6 : ∀ v ∈ vs, I6 (-(v : ℤ) - 1) = 0)
    (keep6 : ∀ z : ℤ, (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I6 z = I5 z) :
    ∀ z : ℤ, z < 4 + N + 2 * m → (z < 0 → I6 z = 0) ∧ (z = 0 → I6 z = D) ∧
      (∀ x < N, z = 4 + x → 0 ≤ I6 z ∧ (∀ j (h : j < vs.length), x = qv t N j →
        I6 z = vs[j])) ∧
      (∀ j (h : j < (natflat es).length), z = 4 + N + j →
        I6 z = psiT t vs N ((natflat es)[j])) := by
  intro z hz
  set I0 := I0f (inL D vs es) with hI0
  have keep6' : ∀ z : ℤ, 0 ≤ z → I6 z = I5 z := fun z hz => keep6 z (neg_ne _ _ hz)
  have neg0 : ∀ z : ℤ, z < 0 → I0 z = 0 := fun z hz => by rw [hI0]; exact in_neg _ _ hz
  -- cells below `4 + N` keep the value after the shuffle
  have below : ∀ z : ℤ, 0 ≤ z → z < 4 + N → I6 z = I3 z := by
    intro z h1 h2
    rw [keep6' z h1, keep5 z (Or.inl h2), keep4 z (Or.inl (by omega))]
  refine ⟨fun hneg => ?_, fun h0 => ?_, fun x hx hzx => ?_, fun j hj hzj => ?_⟩
  · by_cases h : ∃ v ∈ vs, z = -(v : ℤ) - 1
    · obtain ⟨v, hv, rfl⟩ := h
      exact a6 v hv
    · have h' : ∀ v ∈ vs, z ≠ -(v : ℤ) - 1 := fun v hv e => h ⟨v, hv, e⟩
      rw [keep6 z h', keep5 z (Or.inl (by omega)), keep4 z (Or.inl (by omega)),
        unt z (by omega) h', neg0 z hneg]
  · subst h0
    rw [below 0 le_rfl (by omega), unt 0 (by omega) (fun v _ => by omega), hI0]
    simp [I0f, inL]
  · subst hzx
    rw [below _ (by omega) (by omega)]
    by_cases h : ∃ j < n, x = qv t N j
    · obtain ⟨j, hj, rfl⟩ := h
      have hjv : j < vs.length := by omega
      have d := (inv.done j hjv hj).2
      refine ⟨by rw [d]; omega, fun j' hj' e => ?_⟩
      have := qv_inj t N j j' e
      subst this
      exact d
    · have z0 := inv.zero x hx (fun j hj e => h ⟨j, hj, e⟩)
      exact ⟨by rw [z0], fun j hj e => absurd ⟨j, by omega, e⟩ h⟩
  · subst hzj
    have hj2 : j < 2 * m := by omega
    rw [keep6' _ (by omega), a5 j hj2, a4 j hj2, eI3 j hj]
    have hmem : (natflat es)[j] ∈ vs := hes _ (List.getElem_mem _)
    have hi := List.idxOf_lt_length_iff.2 hmem
    have d := (inv.done _ hi (by omega)).1
    rw [List.getElem_idxOf] at d
    rw [d]
    unfold psiT
    push_cast
    ring

set_option maxHeartbeats 2000000 in
lemma relab_B (hP : Parts P) (D : ℕ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ x ∈ natflat es, x ∈ vs) (n m N : ℕ) (hn : vs.length = n) (hm : es.length = m)
    (S A : ℤ) (hS : S = N + 2 * m + 5) (hA : A = S + n + 2 * m) (I2 I3 : ℤ → ℤ)
    (inv : FyInv t vs N S A I2 n I3) (hnf : (natflat es).length = 2 * m)
    (eI3 : ∀ (j : ℕ) (hj : j < (natflat es).length),
      I3 (S + n + j) = ((natflat es)[j] : ℤ))
    (vS3 : ∀ j (h : j < vs.length), I3 (S + j) = vs[j])
    (unt : ∀ z : ℤ, z < 4 → (∀ v ∈ vs, z ≠ -(v : ℤ) - 1) → I3 z = I0f (inL D vs es) z)
    (R6 : ℕ → ℝ) (Q6 : ℕ → ℤ) (d19 : Q6 19 = S) (d20 : Q6 20 = S + n) (d21 : Q6 21 = A)
    (d18 : Q6 18 = N) (d0 : Q6 0 = 0) (d31 : Q6 31 = 1) (o6 : ∀ r, r ∉ ptrU → Q6 r = 0) :
    To P t ((7 * n + 28 * m + 18) + 1 + 1) (mk 111 R6 Q6 M I3 (1 + n)) (fun st => ∃ Q12 I6,
      st = mk 140 R6 Q12 M I6 (1 + n) ∧ Q12 31 = 1 ∧ Q12 32 = Q6 32 ∧
      (∀ r, r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 18 → Q12 r = Q6 r) ∧
      (∀ r, r ∉ ptrU → Q12 r = 0) ∧
      (∀ z : ℤ, z < 4 + N + 2 * m → (z < 0 → I6 z = 0) ∧ (z = 0 → I6 z = D) ∧
        (∀ x < N, z = 4 + x → 0 ≤ I6 z ∧ (∀ j (h : j < vs.length), x = qv t N j →
          I6 z = vs[j])) ∧
        (∀ j (h : j < (natflat es).length), z = 4 + N + j →
          I6 z = psiT t vs N ((natflat es)[j])))) := by
  set I0 := I0f (inL D vs es) with hI0
  refine To.mono (k := (7 * n + 28 * m + 18) + 1 + 1) ?_ le_rfl
  refine i_pcopy (hP.p111 0 (by simp [preRewB])) ?_
  refine i_pcopy (hP.p111 1 (by simp [preRewB])) ?_
  generalize hQ7 : Function.update (Function.update Q6 76 (Q6 20)) 74
    (Function.update Q6 76 (Q6 20) 21) = Q7
  have f7 : ∀ r, r ≠ 76 → r ≠ 74 → Q7 r = Q6 r := fun r a b => by
    rw [← hQ7, Function.update_of_ne b, Function.update_of_ne a]
  have q776 : Q7 76 = S + n := by rw [← hQ7]; simp [Function.update_apply, d20]
  have q774 : Q7 74 = S + n + ((2 * m : ℕ) : ℤ) := by
    rw [← hQ7]; simp [Function.update_apply, d21, hA]
  refine (rew_spec hP.p113 (2 * m) (S + n) Q7 I3 (by rw [f7 0 (by decide) (by decide), d0])
    (by rw [f7 31 (by decide) (by decide), d31]) q776 q774 (by omega)
    (fun j hj => by rw [eI3 j (by omega)]; omega)).trans
    (k2 := 7 * n + 12 * m + 17) (fun st h => ?_) (by omega)
  obtain ⟨Q8, I4, rfl, f8, a4, keep4⟩ := h
  have o7 : ∀ r, r ∉ ptrU → Q7 r = 0 := ptr_fr o6 [76, 74] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f7 r hr.1 hr.2)
  have o8 : ∀ r, r ∉ ptrU → Q8 r = 0 := ptr_fr o7 [76, 78, 79, 80] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f8 r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)
  have g20 : Q8 20 = S + n := by
    rw [f8 20 (by decide) (by decide) (by decide) (by decide), f7 20 (by decide) (by decide), d20]
  have g21 : Q8 21 = A := by
    rw [f8 21 (by decide) (by decide) (by decide) (by decide), f7 21 (by decide) (by decide), d21]
  have g18 : Q8 18 = N := by
    rw [f8 18 (by decide) (by decide) (by decide) (by decide), f7 18 (by decide) (by decide), d18]
  have e121 : (113 : ℕ) + 8 = 121 := rfl
  rw [e121]
  refine To.mono (k := (7 * n + 12 * m + 13) + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_pcopy (hP.p121 0 (by simp [preMvB])) ?_
  refine i_pcopy (hP.p121 1 (by simp [preMvB])) ?_
  refine i_pset (hP.p121 2 (by simp [preMvB])) ?_
  refine i_padd (hP.p121 3 (by simp [preMvB])) ?_
  generalize hQ9 : Function.update (Function.update (Function.update (Function.update Q8 40
    (Q8 20)) 41 (Function.update Q8 40 (Q8 20) 21)) 45 4) 45
    (Function.update (Function.update (Function.update Q8 40 (Q8 20)) 41
      (Function.update Q8 40 (Q8 20) 21)) 45 4 45 +
     Function.update (Function.update (Function.update Q8 40 (Q8 20)) 41
      (Function.update Q8 40 (Q8 20) 21)) 45 4 18) = Q9
  have f9 : ∀ r, r ≠ 40 → r ≠ 41 → r ≠ 45 → Q9 r = Q8 r := fun r a b c => by
    rw [← hQ9, Function.update_of_ne c, Function.update_of_ne c, Function.update_of_ne b,
      Function.update_of_ne a]
  have q940 : Q9 40 = S + n := by rw [← hQ9]; simp [Function.update_apply, g20]
  have q941 : Q9 41 = S + n + ((2 * m : ℕ) : ℤ) := by
    rw [← hQ9]; simp [Function.update_apply, g21, hA]
  have q945 : Q9 45 = 4 + N := by rw [← hQ9]; simp [Function.update_apply, g18]
  have o9 : ∀ r, r ∉ ptrU → Q9 r = 0 := ptr_fr o8 [40, 41, 45] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f9 r hr.1 hr.2.1 hr.2.2)
  refine (mv_spec hP.p125 (2 * m) (S + n) (4 + N) Q9 I4
    (by rw [f9 31 (by decide) (by decide) (by decide), f8 31 (by decide) (by decide) (by decide)
      (by decide), f7 31 (by decide) (by decide), d31]) q940 q945 q941
    (Or.inl (by omega))).trans (k2 := 7 * n + 12) (fun st h => ?_) (by omega)
  obtain ⟨Q10, I5, rfl, f10, a5, keep5⟩ := h
  have o10 : ∀ r, r ∉ ptrU → Q10 r = 0 := ptr_fr o9 [40, 45, 60] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f10 r hr.1 hr.2.1 hr.2.2)
  have h19 : Q10 19 = S := by
    rw [f10 19 (by decide) (by decide) (by decide), f9 19 (by decide) (by decide) (by decide),
      f8 19 (by decide) (by decide) (by decide) (by decide), f7 19 (by decide) (by decide), d19]
  have h20 : Q10 20 = S + n := by
    rw [f10 20 (by decide) (by decide) (by decide), f9 20 (by decide) (by decide) (by decide), g20]
  have e131 : (125 : ℕ) + 6 = 131 := rfl
  rw [e131]
  refine To.mono (k := (7 * n + 10) + 1 + 1) ?_ (by omega)
  refine i_pcopy (hP.p131 0 (by simp [preClrB])) ?_
  refine i_pcopy (hP.p131 1 (by simp [preClrB])) ?_
  generalize hQ11 : Function.update (Function.update Q10 76 (Q10 19)) 73
    (Function.update Q10 76 (Q10 19) 20) = Q11
  have f11 : ∀ r, r ≠ 76 → r ≠ 73 → Q11 r = Q10 r := fun r a b => by
    rw [← hQ11, Function.update_of_ne b, Function.update_of_ne a]
  have q1176 : Q11 76 = S := by rw [← hQ11]; simp [Function.update_apply, h19]
  have q1173 : Q11 73 = S + vs.length := by
    rw [← hQ11]; simp [Function.update_apply, h20, hn]
  have o11 : ∀ r, r ∉ ptrU → Q11 r = 0 := ptr_fr o10 [76, 73] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f11 r hr.1 hr.2)
  have vI5 : ∀ j (h : j < vs.length), I5 (S + j) = vs[j] := by
    intro j hj
    have h1 : S + (j : ℤ) < S + n := by omega
    have h2 : S + (j : ℤ) < 4 + N ∨ 4 + (N : ℤ) + ((2 * m : ℕ) : ℤ) ≤ S + j := by
      right; push_cast; omega
    have e5 : I5 (S + j) = I4 (S + j) := keep5 (S + j) h2
    have e4 : I4 (S + j) = I3 (S + j) := keep4 (S + j) (Or.inl h1)
    exact e5.trans (e4.trans (vS3 j hj))
  have l0 : Q11 0 = 0 := by
    rw [f11 0 (by decide) (by decide), f10 0 (by decide) (by decide) (by decide),
      f9 0 (by decide) (by decide) (by decide), f8 0 (by decide) (by decide) (by decide)
      (by decide), f7 0 (by decide) (by decide), d0]
  have l31 : Q11 31 = 1 := by
    rw [f11 31 (by decide) (by decide), f10 31 (by decide) (by decide) (by decide),
      f9 31 (by decide) (by decide) (by decide), f8 31 (by decide) (by decide) (by decide) (by decide),
      f7 31 (by decide) (by decide), d31]
  refine (clr_spec hP.p133 vs S Q11 I5 l0 l31 q1176 q1173 (by omega) vI5).trans (k2 := 0)
    (fun st h => To.done ?_) (by omega)
  obtain ⟨Q12, I6, rfl, f12, a6, keep6⟩ := h
  have o12 : ∀ r, r ∉ ptrU → Q12 r = 0 := ptr_fr o11 [76, 79, 80] (by decide)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact f12 r hr.1 hr.2.1 hr.2.2)
  have e12 : ∀ r, r ≠ 40 → r ≠ 41 → r ≠ 45 → r ≠ 60 → r ≠ 73 → r ≠ 74 → r ≠ 76 → r ≠ 78 →
      r ≠ 79 → r ≠ 80 → Q12 r = Q6 r := by
    intro r a b c d e f g h i j
    rw [f12 r g i j, f11 r g e, f10 r a c d, f9 r a b c, f8 r g h i j, f7 r g f]
  refine ⟨Q12, I6, rfl, ?_, ?_, ?_, o12, relab_cells D vs es hes n m N hn hm S A hS hA I2 I3 I4 I5 I6
    inv hnf eI3 unt a4 keep4 a5 keep5 a6 keep6⟩
  · rw [f12 31 (by decide) (by decide) (by decide), l31]
  · exact e12 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · intro r hr
    exact e12 r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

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

theorem solution : type_of% @NodeStableProj.ReleaseProg5.relab_B := @NodeStableProj.ReleaseProg5.relab_B
