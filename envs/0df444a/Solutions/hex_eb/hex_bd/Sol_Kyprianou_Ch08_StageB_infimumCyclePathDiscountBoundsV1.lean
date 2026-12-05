-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumCyclePathDiscountBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:58:40.941578+00:00
-- url     : https://prove2.me/submissions/f2e02f58-202c-4b41-95c1-cd5368986744

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_b1.hex_69.Thm_Kyprianou_Ch08_StageB_infimumReflectionResetsAtNewMinimumV1
import Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
import Theorems.hex_97.hex_ea.Thm_Kyprianou_Ch08_StageB_strictUpperClockAfterRestartV1
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic.Linarith

open Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem cycleDiscountAntitone (q : ℝ) (hq : 0 ≤ q) :
    Antitone (discountedAt q : ℝ≥0∞ → ℝ) := by
  intro s t h
  cases s with
  | top =>
    have hT : t = ⊤ := top_unique h
    simp [hT, discountedAt]
  | coe s =>
    cases t with
    | top => exact (Real.exp_pos _).le
    | coe t =>
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp h)) (neg_nonpos.mpr hq))

private theorem cycleDiscountAdd (q : ℝ) (r : ℝ≥0) (v : ℝ≥0∞) :
    discountedAt q ((r : ℝ≥0∞)+v) = discountedAt q r * discountedAt q v := by
  cases v using ENNReal.recTopCoe with
  | top =>
    change discountedAt q ((r : WithTop ℝ≥0) + ⊤) =
      discountedAt q r * discountedAt q (⊤ : WithTop ℝ≥0)
    have hd : discountedAt q (⊤ : WithTop ℝ≥0) = 0 := rfl
    rw [WithTop.add_top, hd, mul_zero]
  | coe v =>
    rw [← ENNReal.coe_add]
    change Real.exp (-q * ((r+v : ℝ≥0) : ℝ)) =
      Real.exp (-q * (r : ℝ)) * Real.exp (-q * (v : ℝ))
    rw [NNReal.coe_add, mul_add, Real.exp_add]

theorem solution (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hRc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (q x a ε b : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (ha : 0 < a)
    (hε : 0 < ε) (hxb : x ≤ b) :
    let X := fun t (_ : Unit) => f t
    let Y := fun t (_ : Unit) => x+ε+f t
    let u := tauPlus Y (b+ε) ()
    let v := tauMinus Y 0 ()
    let r := v.untopD 0
    let C := if u < v then discountedAt q u else if v < u then discountedAt q v *
      discountedAt q (reflectedInfExit (fun t (_ : Unit) => f (r+t)-f r) 0 a ())
      else 0
    let R := discountedAt q (reflectedInfExit X x a ())
    (a ≤ b → C ≤ R) ∧ (b+ε ≤ a → R ≤ C) := by
  let X := fun t (_ : Unit) => f t
  let F : ℝ≥0 → ℝ := fun t => reflectAtInf X x t ()
  let Y := fun t (_ : Unit) => x+ε+f t
  let u := tauPlus Y (b+ε) ()
  let v := tauMinus Y 0 ()
  let T := reflectedInfExit X x a ()
  let G (r t : ℝ≥0) : ℝ := reflectAtInf (fun s (_ : Unit) => f (r+s)-f r) 0 t ()
  let S (r : ℝ≥0) : ℝ≥0∞ := reflectedInfExit (fun s (_ : Unit) => f (r+s)-f r) 0 a ()
  let C := if u < v then discountedAt q u else if v < u then discountedAt q v *
    discountedAt q (S (v.untopD 0)) else 0
  change (a ≤ b → C ≤ discountedAt q T) ∧ (b+ε ≤ a → discountedAt q T ≤ C)
  have hU := strictUpperClockWeakContactOfRightContinuityV1 (fun t => x+ε+f t)
    (fun t => continuousWithinAt_const.add (hRc t)) (b+ε)
  let N : ℝ≥0 → ℝ := fun t => -(x+ε+f t)
  have hV := strictUpperClockWeakContactOfRightContinuityV1 N
    (fun t => (continuousWithinAt_const.add (hRc t)).neg) 0
  have hvEq : tauPlus (fun s (_ : Unit) => N s) 0 () = v := by
    change tauPlus (fun s (_ : Unit) => N s) 0 () = tauMinus Y 0 ()
    unfold tauPlus tauMinus
    congr 1
    ext z
    simp only [mem_ofPred_eq, N, Y, neg_pos]
  dsimp only at hU hV
  rw [hvEq] at hV
  have hPreU (t : ℝ≥0) (h : (t : ℝ≥0∞) < u) : f t+x ≤ b := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht | ht
    · simpa only [← ht, h0, zero_add] using hxb
    · have hb := hU.2.1 t ht h
      linarith only [hb]
  have hPreV (t : ℝ≥0) (h : (t : ℝ≥0∞) < v) : -(x+ε) ≤ f t := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht | ht
    · rw [← ht, h0]
      linarith only [hx, hε]
    · have hv := hV.2.1 t ht h
      dsimp [N] at hv
      linarith only [hv]
  have hRefL (t : ℝ≥0) : f t+x ≤ F t := by
    change f t+x ≤ f t - min (runningInf X t ()) (-x)
    linarith only [min_le_right (runningInf X t ()) (-x)]
  have hRefU (t : ℝ≥0) (ht : (t : ℝ≥0∞) < v) : F t ≤ f t+x+ε := by
    have hi : -(x+ε) ≤ runningInf X t () := by
      change -(x+ε) ≤ sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}
      refine le_csInf ⟨f 0, 0, zero_le, rfl⟩ ?_
      rintro z ⟨s, hs, rfl⟩
      exact hPreV s ((WithTop.coe_le_coe.mpr hs).trans_lt ht)
    change f t - min (runningInf X t ()) (-x) ≤ f t+x+ε
    linarith only [le_min hi (show -(x+ε) ≤ -x by linarith only [hε])]
  have hBefore (z : ℝ≥0∞) (hz : ∀ t : ℝ≥0, (t : ℝ≥0∞) < z → F t ≤ a) : z ≤ T := by
    apply le_sInf
    rintro _ ⟨t, _, rfl, hft⟩
    exact le_of_not_gt (fun h => (not_lt_of_ge (hz t h)) hft)
  rcases lt_trichotomy u v with huv | huv | hvu
  · have hC : C = discountedAt q u := by simp [C, huv]
    rw [hC]
    constructor
    · intro hab
      apply cycleDiscountAntitone q hq
      apply le_sInf
      rintro _ ⟨t, ht, rfl, hut⟩
      have hf : a < F t := by
        change b+ε < x+ε+f t at hut
        have hh := hRefL t
        linarith only [hh, hab, hut]
      exact sInf_le ⟨t, ht, rfl, hf⟩
    · intro hba
      apply cycleDiscountAntitone q hq
      apply hBefore
      intro t ht
      have hh := hRefU t (ht.trans huv)
      have hU' := hPreU t ht
      linarith only [hh, hU', hba]
  · have hC : C = 0 := by simp [C, huv]
    rw [hC]
    refine ⟨fun _ => (cycleDiscountAntitone q hq (le_top : T ≤ ⊤)), ?_⟩
    intro hba
    have huTop : u = ⊤ := by
      by_contra hn
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hn
      have h1 := hU.2.2 r hr.symm
      have h2 := hV.2.2 r (huv.symm.trans hr.symm)
      dsimp [N] at h2
      linarith only [h1, h2, hx, hε, hxb]
    have hvTop : v = ⊤ := huv.symm.trans huTop
    have hT : T = ⊤ := top_unique (hBefore ⊤ fun t ht => by
      have htv : (t : WithTop ℝ≥0) < v := by rw [hvTop]; exact WithTop.coe_lt_top t
      have htu : (t : WithTop ℝ≥0) < u := by rw [huTop]; exact WithTop.coe_lt_top t
      have h1 := hRefU t htv
      have h2 := hPreU t htu
      linarith only [h1, h2, hba])
    simp [hT, discountedAt]
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hvu)
    have hContact := hV.2.2 r hr.symm
    dsimp [N] at hContact
    have hNew (s : ℝ≥0) (hs : s ≤ r) : f r ≤ f s := by
      rcases lt_or_eq_of_le hs with hsr | rfl
      · have hLower := hPreV s (hr ▸ WithTop.coe_lt_coe.mpr hsr)
        linarith only [hLower, hContact]
      · exact le_rfl
    have hShift (s : ℝ≥0) : F (r+s) = G r s :=
      infimumReflectionResetsAtNewMinimumV1 f x r hB hNew (by linarith only [hContact, hε]) s
    have hAfter : T ≤ (r : ℝ≥0∞) + S r ∧
        ((∀ t : ℝ≥0, t ≤ r → F t ≤ a) → (r : ℝ≥0∞) + S r ≤ T) :=
      strictUpperClockAfterRestartV1 F (G r) a r hShift
    have hC : C = discountedAt q ((r : ℝ≥0∞)+S r) := by
      rw [cycleDiscountAdd]
      dsimp only [C]
      rw [if_neg (not_lt_of_ge hvu.le), if_pos hvu, ← hr, WithTop.untopD_coe]
    rw [hC]
    refine ⟨fun _ => cycleDiscountAntitone q hq hAfter.1, ?_⟩
    intro hba
    apply cycleDiscountAntitone q hq
    apply hAfter.2
    intro t htr
    rcases lt_or_eq_of_le htr with hh | he
    · have htv : (t : ℝ≥0∞) < v := hr ▸ WithTop.coe_lt_coe.mpr hh
      have h1 := hRefU t htv
      have h2 := hPreU t (htv.trans hvu)
      linarith only [h1, h2, hba]
    · subst t
      have hR0 : F r = 0 := by
        have hI : runningInf X r () = f r := by
          let A : Set ℝ := {z : ℝ | ∃ s : ℝ≥0, s ≤ r ∧ z = f s}
          have hMem : f r ∈ A := ⟨r, le_rfl, rfl⟩
          have hNE : A.Nonempty := ⟨f r, hMem⟩
          change sInf A = f r
          refine le_antisymm (csInf_le (hB r) hMem) (le_csInf hNE ?_)
          rintro y ⟨s, hs, rfl⟩
          exact hNew s hs
        change f r - min (runningInf X r ()) (-x) = 0
        rw [hI, min_eq_left (by linarith only [hContact, hε])]
        exact sub_self _
      rw [hR0]
      exact ha.le
