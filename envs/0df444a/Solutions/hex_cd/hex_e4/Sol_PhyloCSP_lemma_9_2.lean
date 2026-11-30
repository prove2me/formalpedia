-- Prove2me | solution 1 for PhyloCSP.lemma_9_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:23.416284+00:00
-- url     : https://prove2.me/submissions/529b81c8-78de-4c45-a0d9-2e0d2ea88097

import Mathlib
import Theorems.hex_c3.hex_4c.Thm_PhyloCSP_theorem_7_4
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_22.hex_37.Def_PhyloCSP_RankRelations
import Definitions.hex_a8.hex_24.Def_PhyloCSP_IsConvexOrder

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.L92Aux


open PhyloCSP

def rr (A B : Finset ℚ) : WithTop ℚ := (symmDiff A B).min

lemma rr_comm (A B : Finset ℚ) : rr A B = rr B A := by
  unfold rr; rw [symmDiff_comm]

lemma rr_eq_top_iff (A B : Finset ℚ) : rr A B = ⊤ ↔ A = B := by
  unfold rr
  rw [Finset.min_eq_top, ← Finset.bot_eq_empty, symmDiff_eq_bot]

lemma agree_below {A B : Finset ℚ} {q : ℚ} (hq : (q : WithTop ℚ) < rr A B) :
    (q ∈ A ↔ q ∈ B) := by
  by_contra h
  have hm : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  have := Finset.min_le hm
  exact absurd (lt_of_lt_of_le hq this) (lt_irrefl _)

lemma rr_le_of_mem {A B : Finset ℚ} {q : ℚ} (h : ¬ (q ∈ A ↔ q ∈ B)) :
    rr A B ≤ (q : WithTop ℚ) := by
  have hm : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  exact Finset.min_le hm

lemma rr_ultra (A B E : Finset ℚ) : min (rr A B) (rr B E) ≤ rr A E := by
  unfold rr
  apply Finset.le_min
  intro q hq
  by_contra h
  push Not at h
  have h1 : (q : WithTop ℚ) < rr A B := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : (q : WithTop ℚ) < rr B E := lt_of_lt_of_le h (min_le_right _ _)
  have e1 := agree_below h1
  have e2 := agree_below h2
  rw [Finset.mem_symmDiff] at hq
  tauto

lemma rr_strict {A B E : Finset ℚ} (hAB : A ≠ B) (hBE : B ≠ E) (hAE : A ≠ E) :
    ¬ (rr A B = rr B E ∧ rr B E = rr A E) := by
  rintro ⟨h1, h2⟩
  have hne : rr A B ≠ ⊤ := fun h => hAB ((rr_eq_top_iff A B).1 h)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
  have m1 : q ∈ symmDiff A B := Finset.mem_of_min hq.symm
  have m2 : q ∈ symmDiff B E := Finset.mem_of_min (hq.trans h1).symm
  have m3 : q ∈ symmDiff A E := Finset.mem_of_min (hq.trans (h1.trans h2)).symm
  rw [Finset.mem_symmDiff] at m1 m2 m3
  tauto

lemma rr_lt_eq {A B E : Finset ℚ} (h : rr A B < rr B E) : rr A E = rr A B := by
  have u1 := rr_ultra A B E
  have u2 := rr_ultra A E B
  rw [rr_comm E B] at u2
  rw [min_eq_left h.le] at u1
  rcases lt_or_eq_of_le u1 with h3 | h3
  · exfalso
    have : rr A B < min (rr A E) (rr B E) := lt_min h3 h
    exact absurd (lt_of_lt_of_le this u2) (lt_irrefl _)
  · exact h3.symm

lemma rr_ne_min {x y u : Finset ℚ} (h : rr x y ≠ rr y u) : rr x u = min (rr x y) (rr y u) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [min_eq_left h1.le]; exact rr_lt_eq h1
  · rw [min_eq_right h1.le]
    have : rr u y < rr y x := by rw [rr_comm u y, rr_comm y x]; exact h1
    rw [rr_comm x u, rr_lt_eq this, rr_comm u y]

lemma rr_self (A : Finset ℚ) : rr A A = ⊤ := (rr_eq_top_iff A A).2 rfl

lemma filter_helper (A B E : Finset ℚ) (h4 : rr A B < rr B E) :
    (B.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr B E)).filter
      (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr A B) =
      A.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr A B) := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hB, _⟩, hq⟩
    exact ⟨(agree_below hq).2 hB, hq⟩
  · rintro ⟨hA, hq⟩
    exact ⟨⟨(agree_below hq).1 hA, lt_trans hq h4⟩, hq⟩

lemma fraisse_iff (A B E : Finset ℚ) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ rr A B < rr B E := by
  simp only [fraisseRel, decide_eq_true_eq]
  simp only [VtxLt, leafJoin]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, _⟩ := h
    exact ⟨h1, h2, h3, h4.1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hAE : rr A E = rr A B := rr_lt_eq h4
    refine ⟨h1, h2, h3, ⟨h4, ?_⟩, ?_⟩
    · exact filter_helper A B E h4
    · have e : (symmDiff A E).min = (symmDiff A B).min := hAE
      simp only [e]

/-! ## Part 2: cones through thresholds -/

/-- the underlying finite set of a leaf -/
def zs (x : Z) : Finset ℚ := x

/-- `rr` on leaves. -/
def rz (a b : Z) : WithTop ℚ := rr (zs a) (zs b)

lemma fraisse_iffZ (A B E : Z) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ rz A B < rz B E := fraisse_iff A B E
lemma rz_comm (A B : Z) : rz A B = rz B A := rr_comm A B
lemma rz_self (A : Z) : rz A A = ⊤ := rr_self A
lemma rz_eq_top_iff (A B : Z) : rz A B = ⊤ ↔ A = B := rr_eq_top_iff A B
lemma rz_lt_eq {A B E : Z} (h : rz A B < rz B E) : rz A E = rz A B := rr_lt_eq h

/-- the leaf obtained from `x` by flipping the coordinate `s`; it branches off at depth `s`. -/
def fl (x : Z) (s : ℚ) : Z := (symmDiff (zs x) {s} : Finset ℚ)

lemma rz_fl (x : Z) (s : ℚ) : rz x (fl x s) = s := by
  show rr (zs x) (symmDiff (zs x) {s}) = s
  unfold rr
  rw [symmDiff_symmDiff_cancel_left, Finset.min_singleton]
/-! ## Part 2: `(Z, fraisseRel)` is a binary tree structure -/

lemma extend_tuple {n : ℕ} (k k' : Fin n → Z) (hk : Function.Injective k)
    (hk' : Function.Injective k')
    (hC : ∀ a b c, fraisseRel (k' a) (k' b) (k' c) = fraisseRel (k a) (k b) (k c)) :
    ∃ g ∈ AutF, ∀ t, g (k t) = k' t := by
  classical
  let Y1 : Finset Z := Finset.univ.image k
  let Y2 : Finset Z := Finset.univ.image k'
  have mem1 : ∀ y : ↥Y1, ∃ t, k t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  have mem2 : ∀ y : ↥Y2, ∃ t, k' t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  let p1 : ↥Y1 → Fin n := fun y => Classical.choose (mem1 y)
  let p2 : ↥Y2 → Fin n := fun y => Classical.choose (mem2 y)
  have hp1 : ∀ y, k (p1 y) = y := fun y => Classical.choose_spec (mem1 y)
  have hp2 : ∀ y, k' (p2 y) = y := fun y => Classical.choose_spec (mem2 y)
  have hp1k : ∀ t (h : k t ∈ Y1), p1 ⟨k t, h⟩ = t := fun t h => hk (hp1 _)
  have hp2k : ∀ t (h : k' t ∈ Y2), p2 ⟨k' t, h⟩ = t := fun t h => hk' (hp2 _)
  let f : ↥Y1 ≃ ↥Y2 :=
    { toFun := fun y => ⟨k' (p1 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y => ⟨k (p2 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp2k, hp1]
      right_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp1k, hp2] }
  have hf : ∀ a b c : ↥Y1, fraisseRel ↑(f a) ↑(f b) ↑(f c) = fraisseRel ↑a ↑b ↑c := by
    intro a b c
    show fraisseRel (k' (p1 a)) (k' (p1 b)) (k' (p1 c)) = fraisseRel ↑a ↑b ↑c
    rw [hC, hp1, hp1, hp1]
  obtain ⟨g, hg, hgy⟩ := theorem_7_4.1.2.2.2.2 Y1 Y2 f hf
  refine ⟨g, hg, fun t => ?_⟩
  have := hgy ⟨k t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [this]; show k' (p1 _) = k' t; rw [hp1k]



lemma C_iff {a x b : Z} (hxb : x ≠ b) : fraisseRel a x b = true ↔ rz a x < rz x b := by
  rw [fraisse_iffZ]
  constructor
  · exact fun h => h.2.2.2
  · intro h
    refine ⟨?_, ?_, hxb, h⟩
    · rintro rfl; rw [rz_self] at h; exact absurd h (not_lt.mpr le_top)
    · rintro rfl; rw [rz_comm] at h; exact lt_irrefl _ h

lemma C_symm {a x y : Z} (h : fraisseRel a x y = true) : fraisseRel a y x = true := by
  rw [fraisse_iffZ] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, h1, Ne.symm h3, ?_⟩
  have e := rz_lt_eq h4
  calc rz a y = rz a x := e
    _ < rz x y := h4
    _ = rz y x := rz_comm x y


lemma ne_of_rr_ne_top {x y : Z} (h : rz x y ≠ ⊤) : x ≠ y := by
  rintro rfl; exact h (rz_self _)

lemma exists_below (u v w : WithTop ℚ) (hu : u ≠ ⊤) (hv : v ≠ ⊤) (hw : w ≠ ⊤) :
    ∃ s : ℚ, (s : WithTop ℚ) < u ∧ (s : WithTop ℚ) < v ∧ (s : WithTop ℚ) < w := by
  obtain ⟨u', rfl⟩ := WithTop.ne_top_iff_exists.1 hu
  obtain ⟨v', rfl⟩ := WithTop.ne_top_iff_exists.1 hv
  obtain ⟨w', rfl⟩ := WithTop.ne_top_iff_exists.1 hw
  refine ⟨min u' (min v' w') - 1, ?_, ?_, ?_⟩ <;> norm_cast
  · have := min_le_left u' (min v' w'); linarith
  · have := min_le_left v' w'; have := min_le_right u' (min v' w'); linarith
  · have := min_le_right v' w'; have := min_le_right u' (min v' w'); linarith

/-- the event that no leaf outside the cone of `x ∨ b` separates `x` and `y`. -/
def S (x y b : Z) : Set (Z → Z → Bool) :=
  {o | ∀ a, fraisseRel a x b = true → (o a x = true ↔ o a y = true)}

lemma measurableSet_S (x y b : Z) : MeasurableSet (S x y b) := by
  have : S x y b = ⋂ a, {o : Z → Z → Bool | fraisseRel a x b = true → (o a x = true ↔ o a y = true)} := by
    ext o; simp [S]
  rw [this]
  refine MeasurableSet.iInter (fun a => ?_)
  by_cases hC : fraisseRel a x b = true
  · simp only [hC, true_implies]
    have hm : Measurable (fun o : Z → Z → Bool => (o a x, o a y)) :=
      ((measurable_pi_apply x).comp (measurable_pi_apply a)).prodMk
        ((measurable_pi_apply y).comp (measurable_pi_apply a))
    have : {o : Z → Z → Bool | (o a x = true ↔ o a y = true)} =
        (fun o : Z → Z → Bool => (o a x, o a y)) ⁻¹' {p : Bool × Bool | (p.1 = true ↔ p.2 = true)} := rfl
    rw [this]
    exact hm (Set.toFinite _).measurableSet
  · simp [hC]

lemma S_mono {x y b b' : Z} (hxb : x ≠ b) (hxb' : x ≠ b') (h : rz x b' ≤ rz x b) :
    S x y b ⊆ S x y b' := by
  intro o ho a ha
  rw [C_iff hxb'] at ha
  exact ho a ((C_iff hxb).2 (lt_of_lt_of_le ha h))

lemma simRel_iff {o : Z → Z → Bool} {x y : Z} (hxy : x ≠ y) : simRel o x y ↔ o ∈ S x y y := by
  unfold simRel S
  simp [hxy]

section Prob

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
  (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt)
include hmeas hinv

omit [IsProbabilityMeasure P] in
lemma eq_measure {x y b b' : Z} (hxy : x ≠ y) (hb : fraisseRel b x y = true)
    (hb' : fraisseRel b' x y = true) : (P.map lt) (S x y b) = (P.map lt) (S x y b') := by
  classical
  have hbx : b ≠ x := ((fraisse_iffZ _ _ _).1 hb).1
  have hby : b ≠ y := ((fraisse_iffZ _ _ _).1 hb).2.1
  have hbx' : b' ≠ x := ((fraisse_iffZ _ _ _).1 hb').1
  have hby' : b' ≠ y := ((fraisse_iffZ _ _ _).1 hb').2.1
  have hr : rz b x < rz x y := ((fraisse_iffZ _ _ _).1 hb).2.2.2
  have hr' : rz b' x < rz x y := ((fraisse_iffZ _ _ _).1 hb').2.2.2
  -- rz pattern of the triple (x, y, c)
  let code : Fin 3 → Fin 3 → ℕ := fun i j => if i = j then 2 else if (i = 2 ∨ j = 2) then 0 else 1
  let φ : WithTop ℚ → ℕ → WithTop ℚ := fun t n => if n = 0 then t else if n = 1 then rz x y else ⊤
  have hxyt : rz x y ≠ ⊤ := fun h => hxy ((rz_eq_top_iff _ _).1 h)
  have pat : ∀ c : Z, c ≠ x → c ≠ y → rz c x < rz x y → ∀ i j : Fin 3,
      rz (![x, y, c] i) (![x, y, c] j) = φ (rz c x) (code i j) := by
    intro c hcx hcy hcr i j
    have hcy' : rz c y = rz c x := rz_lt_eq hcr
    fin_cases i <;> fin_cases j <;> simp [code, φ, rz_self, rz_comm x c, rz_comm y c, hcy', rz_comm y x]
  have mono : ∀ t : WithTop ℚ, t < rz x y → StrictMono (fun n : Fin 3 => φ t n) := by
    intro t ht
    refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
    fin_cases i
    · simpa [φ] using ht
    · simpa [φ] using hxyt.lt_top
  have mono' : ∀ t : WithTop ℚ, t < rz x y → ∀ m n : ℕ, m < 3 → n < 3 →
      (φ t m < φ t n ↔ m < n) := by
    intro t ht m n hm hn
    have := (mono t ht).lt_iff_lt (a := ⟨m, hm⟩) (b := ⟨n, hn⟩)
    simpa using this
  have code_lt : ∀ i j, code i j < 3 := by intro i j; simp only [code]; split_ifs <;> omega
  have inj : ∀ c : Z, c ≠ x → c ≠ y → Function.Injective ![x, y, c] := by
    intro c hcx hcy i j hij
    fin_cases i <;> fin_cases j <;> (try simp at hij) <;>
      first | rfl | exact absurd hij hxy | exact absurd hij.symm hxy | exact absurd hij hcx |
        exact absurd hij.symm hcx | exact absurd hij hcy | exact absurd hij.symm hcy
  obtain ⟨g, hg, hgt⟩ := extend_tuple ![x, y, b] ![x, y, b'] (inj b hbx hby) (inj b' hbx' hby')
    (by
      intro i j l
      apply Bool.eq_iff_iff.2
      rw [fraisse_iffZ, fraisse_iffZ, (inj b' hbx' hby').ne_iff, (inj b' hbx' hby').ne_iff,
        (inj b' hbx' hby').ne_iff, (inj b hbx hby).ne_iff, (inj b hbx hby).ne_iff,
        (inj b hbx hby).ne_iff, pat b' hbx' hby' hr', pat b' hbx' hby' hr', pat b hbx hby hr,
        pat b hbx hby hr, mono' _ hr' _ _ (code_lt _ _) (code_lt _ _),
        mono' _ hr _ _ (code_lt _ _) (code_lt _ _)])
  have gx : g x = x := hgt 0
  have gy : g y = y := hgt 1
  have gb : g b = b' := hgt 2
  let ψ : (Z → Z → Bool) → (Z → Z → Bool) := fun o a c => o (g a) (g c)
  have mψ : Measurable ψ := measurable_pi_lambda _ (fun a => measurable_pi_lambda _
    (fun c => (measurable_pi_apply (g c)).comp (measurable_pi_apply (g a))))
  have hmap : (P.map lt).map ψ = P.map lt := by
    rw [Measure.map_map mψ hmeas]; exact hinv g hg
  have hgC : ∀ a b c, fraisseRel (g a) (g b) (g c) = fraisseRel a b c := hg
  have hpre : ψ ⁻¹' (S x y b) = S x y b' := by
    ext o
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq, ψ]
    constructor
    · intro h a' ha'
      have hC : fraisseRel (g.symm a') x b = true := by
        rw [← hgC, Equiv.apply_symm_apply, gx, gb]; exact ha'
      have := h _ hC
      rwa [Equiv.apply_symm_apply, gx, gy] at this
    · intro h a ha
      rw [gx, gy]
      apply h
      rw [← gx, ← gb, hgC]; exact ha
  calc (P.map lt) (S x y b) = ((P.map lt).map ψ) (S x y b) := by rw [hmap]
    _ = (P.map lt) (ψ ⁻¹' S x y b) := Measure.map_apply mψ (measurableSet_S _ _ _)
    _ = _ := by rw [hpre]

lemma null_diff {x y b : Z} (hxy : x ≠ y) (hb : fraisseRel b x y = true) :
    (P.map lt) (S x y b \ S x y y) = 0 := by
  have hxb : x ≠ b := Ne.symm ((fraisse_iffZ _ _ _).1 hb).1
  have hsub : S x y b \ S x y y ⊆
      ⋃ s : {s : ℚ // (s : WithTop ℚ) < rz x y}, (S x y b \ S x y (fl x s)) := by
    rintro o ⟨hob, hoy⟩
    simp only [S, Set.mem_setOf_eq, not_forall] at hoy
    obtain ⟨a, ha, hna⟩ := hoy
    have hlt : rz a x < rz x y := ((fraisse_iffZ _ _ _).1 ha).2.2.2
    have hax : a ≠ x := ((fraisse_iffZ _ _ _).1 ha).1
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1 (fun h => hax ((rz_eq_top_iff a x).1 h))
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (fun h => hxy ((rz_eq_top_iff x y).1 h))
    have hdr : d < r := by rw [← hd, ← hr] at hlt; exact_mod_cast hlt
    obtain ⟨s, hds, hsr⟩ := exists_rat_btwn hdr
    refine Set.mem_iUnion.2 ⟨⟨s, by rw [← hr]; exact_mod_cast hsr⟩, hob, ?_⟩
    intro hos; apply hna; apply hos a
    have hxs : x ≠ fl x s := fun h => by
      have := rz_fl x s; rw [← h, rz_self] at this; exact WithTop.top_ne_coe this
    rw [C_iff hxs, rz_fl, ← hd]; exact_mod_cast hds
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨s, hs⟩ => ?_)
  have hxb' : x ≠ fl x s := fun h => by
    have := rz_fl x s; rw [← h, rz_self] at this; exact WithTop.top_ne_coe this
  have hb'C : fraisseRel (fl x s) x y = true := by
    rw [C_iff hxy, rz_comm, rz_fl]; exact hs
  rcases le_or_gt (rz x (fl x s)) (rz x b) with h | h
  · rw [Set.diff_eq_empty.2 (S_mono hxb hxb' h)]; exact measure_empty
  · have hsub2 := S_mono (y := y) hxb' hxb h.le
    rw [measure_diff hsub2 (measurableSet_S _ _ _).nullMeasurableSet (measure_ne_top _ _),
      eq_measure P lt hmeas hinv hxy hb hb'C, tsub_self]

lemma good : ∀ᵐ ω ∂P, ∀ x y b : Z, x ≠ y → fraisseRel b x y = true →
    lt ω ∈ S x y b → lt ω ∈ S x y y := by
  rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y; rw [ae_all_iff]; intro b
  by_cases h : x ≠ y ∧ fraisseRel b x y = true
  · have hnull := null_diff P lt hmeas hinv h.1 h.2
    rw [Measure.map_apply hmeas ((measurableSet_S _ _ _).diff (measurableSet_S _ _ _))] at hnull
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [Set.mem_setOf_eq, _root_.not_imp] at hω
    exact ⟨hω.2.2.1, hω.2.2.2⟩
  · exact Filter.Eventually.of_forall (fun ω h1 h2 _ => absurd ⟨h1, h2⟩ h)

end Prob


lemma det (o : Z → Z → Bool) (ho : IsStrictTotalOrder Z (fun a b => o a b = true))
    (hG : ∀ x y b : Z, x ≠ y → fraisseRel b x y = true → o ∈ S x y b → o ∈ S x y y) :
    Equivalence (simRel o) ∧
      (∀ x y z : Z, simRel o x y → o x z = true → o z y = true → simRel o x z) ∧
      (∀ a b c : Z, a ≠ b → a ≠ c → b ≠ c → simRel o a b → simRel o a c →
        fraisseRel a b c = true → ¬ Between (fun u v => o u v = true) a b c) := by
  haveI := ho
  have hirr : ∀ a, ¬ o a a = true := fun a => irrefl_of (fun a b => o a b = true) a
  have htr : ∀ a b c, o a b = true → o b c = true → o a c = true :=
    fun a b c => trans_of (fun a b => o a b = true)
  have hasymm : ∀ a b, o a b = true → o b a = true → False :=
    fun a b h1 h2 => hirr a (htr a b a h1 h2)
  have htot : ∀ a b, a ≠ b → o a b = true ∨ o b a = true := fun a b hab => by
    rcases trichotomous_of (fun a b => o a b = true) a b with h | h | h
    · exact Or.inl h
    · exact absurd h hab
    · exact Or.inr h
  have hsymm : ∀ x y, simRel o x y → simRel o y x := by
    intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (fun a ha => (h a (C_symm ha)).symm)
  have bridge : ∀ x z : Z, x ≠ z → ∀ s : ℚ, (s : WithTop ℚ) < rz x z →
      (∀ a, rz a x < s → (o a x = true ↔ o a z = true)) → simRel o x z := by
    intro x z hxz s hs H
    have hxs : x ≠ fl x s := fun h => by
      have := rz_fl x s; rw [← h, rz_self] at this; exact WithTop.top_ne_coe this
    have hC : fraisseRel (fl x s) x z = true := by rw [C_iff hxz, rz_comm, rz_fl]; exact hs
    refine (simRel_iff hxz).2 (hG x z (fl x s) hxz hC ?_)
    intro a ha
    rw [C_iff hxs, rz_fl] at ha
    exact H a ha
  have ntop : ∀ x y : Z, x ≠ y → rz x y ≠ ⊤ := fun x y h h' => h ((rz_eq_top_iff x y).1 h')
  have htrans : ∀ x y z, simRel o x y → simRel o y z → simRel o x z := by
    intro x y z hxy hyz
    by_cases e1 : x = y
    · subst e1; exact hyz
    by_cases e2 : y = z
    · subst e2; exact hxy
    by_cases e3 : x = z
    · exact Or.inl e3
    rcases hxy with h | hxy'
    · exact absurd h e1
    rcases hyz with h | hyz'
    · exact absurd h e2
    obtain ⟨s, s1, s2, s3⟩ := exists_below _ _ _ (ntop x y e1) (ntop x z e3) (ntop y z e2)
    refine bridge x z e3 s s2 (fun a ha => ?_)
    have c1 : rz a x < rz x y := lt_trans ha s1
    have i1 := hxy' a ((C_iff e1).2 c1)
    have c2 : rz a y < rz y z := by rw [rz_lt_eq c1]; exact lt_trans ha s3
    have i2 := hyz' a ((C_iff e2).2 c2)
    exact i1.trans i2
  refine ⟨⟨fun x => Or.inl rfl, fun h => hsymm _ _ h, fun h1 h2 => htrans _ _ _ h1 h2⟩, ?_, ?_⟩
  · intro x y z hxy hxz hzy
    by_cases e1 : x = y
    · subst e1; exact absurd (hasymm _ _ hxz hzy) id
    by_cases e2 : z = x
    · exact Or.inl e2.symm
    by_cases e3 : z = y
    · subst e3; exact absurd hzy (hirr _)
    rcases hxy with h | hxy'
    · exact absurd h e1
    obtain ⟨s, s1, s2, _⟩ := exists_below _ _ _ (ntop x y e1) (ntop x z (Ne.symm e2)) (ntop x y e1)
    refine bridge x z (Ne.symm e2) s s2 (fun a ha => ?_)
    have hay : a ≠ y := by
      rintro rfl; rw [rz_comm] at ha; exact lt_irrefl _ (lt_trans ha s1)
    have haz : a ≠ z := by
      rintro rfl; rw [rz_comm] at ha; exact lt_irrefl _ (lt_trans ha s2)
    have hax : a ≠ x := by
      rintro rfl; rw [rz_self] at ha; exact absurd ha (not_lt.mpr le_top)
    have hiff := hxy' a ((C_iff e1).2 (lt_trans ha s1))
    constructor
    · intro h; exact htr _ _ _ h hxz
    · intro h
      by_contra hn
      have h1 : o x a = true := (htot a x hax).resolve_left hn
      have h2 : ¬ o a y = true := fun h' => hn (hiff.2 h')
      have h3 : o y a = true := (htot a y hay).resolve_left h2
      exact hasymm _ _ h (htr _ _ _ hzy h3)
  · intro a b c hab hac hbc h1 h2 hC
    have hbc' := htrans _ _ _ (hsymm _ _ h1) h2
    rcases hbc' with h | hbc'
    · exact absurd h hbc
    have hiff := hbc' a hC
    rintro (⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact hasymm _ _ k1 (hiff.2 k2)
    · exact hasymm _ _ k1 (hiff.1 k2)

end PhyloCSP.L92Aux

open PhyloCSP PhyloCSP.L92Aux in
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt) :
    ∀ᵐ ω ∂P,
      Equivalence (simRel (lt ω)) ∧
      (∀ x y z : Z, simRel (lt ω) x y → lt ω x z = true → lt ω z y = true →
        simRel (lt ω) x z) ∧
      (∀ a b c : Z, a ≠ b → a ≠ c → b ≠ c → simRel (lt ω) a b → simRel (lt ω) a c →
        fraisseRel a b c = true → ¬ Between (fun u v => lt ω u v = true) a b c) := by
  filter_upwards [good P lt hmeas hinv] with ω hω
  exact det (lt ω) (horder ω) hω
