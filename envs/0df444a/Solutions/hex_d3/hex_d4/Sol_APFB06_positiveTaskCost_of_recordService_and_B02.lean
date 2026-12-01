-- Prove2me | solution 1 for APFB06.positiveTaskCost_of_recordService_and_B02
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-01T01:48:15.888968+00:00
-- url     : https://prove2.me/submissions/e5db814e-fdf2-4f3c-b011-57b4567b3d01

import Definitions.hex_78.hex_6d.Def_APFB06_RecordServiceAndBill
import Definitions.hex_ed.hex_1b.Def_APFB06_PhysicalDomain
import Definitions.hex_f9.hex_a6.Def_APF_B02_DeclaredInput_r2_whole_proposed
import Definitions.hex_fc.hex_16.Def_APF_B03_DeclaredInput_r2

/-! On the original raw distinctions, whole B02 supplies descent and a serving
protocol. Its actual protocol and support cross the quotient by taskEquiv.
B06 supplies a context-wide strictly positive lower bound on all such bills. -/
set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source
open APFB06

theorem solution
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (Delta : (g : Context) → (Raw g → Bool) → Prop)
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      {d : Raw g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      {d : Raw g → Bool // Delta g d} → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hB02 : APFB02.B02SourceMeaning_r2_whole (Cont step resource calibration C) Delta
      (fun g (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize) :
    let profile := Cont step resource calibration C
    let descend := fun g d => (hB02.1 g d).1
    let D := fun g => physicalDomain (profile g) (Delta g) (descend g)
    let equiv := fun g => taskEquiv (profile g) (Delta g) (descend g)
    ∀ (J : (g : Context) → Finset (Task (profile g) (D g)) → Set {p // p ∈ protocols g})
      (actualJoint : Set (Sigma fun g => OriginalAlignment (profile g) (D g))),
      RecordServiceAndBill step resource calibration C D protocols J actualJoint keptFrag
        (fun g p s t => sufficient g p s (equiv g t))
        (fun g p t s => usesToRealize g p (equiv g t) s) (fun _ _ => True) epsilon →
      APFB03.B03TaskCost (fun g (p : {q // q ∈ protocols g}) => resource g p.val) calibration
        (fun g (p : {q // q ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
        sufficient usesToRealize := by
  intro profile descend D equiv J actualJoint hB06 g d
  let kept (p : {q // q ∈ protocols g}) := keptByFragments keptFrag g p.val.2
  let maintained (p : {q // q ∈ protocols g}) := (↑(kept p) : Set (Record g))
  let t := (equiv g).symm d
  have ht : equiv g t = d := (equiv g).apply_symm_apply d
  obtain ⟨heps, hbill⟩ := hB06.1.2 g
  obtain ⟨⟨recordOf, hdraw⟩, q0, hnull⟩ := hB06.2 g
  obtain ⟨_, _, p, s, hsub, hs, hu⟩ := hB02.1 g d
  apply lt_of_lt_of_le heps
  apply le_csInf
  · refine ⟨_, p, ?_, rfl⟩
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact ⟨s, hsub, hs, hu⟩
  · rintro c ⟨q, hq, rfl⟩
    obtain ⟨s', hsub', hs', hu'⟩ := hq d (Finset.mem_singleton_self d)
    have hrec : recordOf t ⊆ maintained q := by
      apply (hdraw q t).mp
      refine ⟨s', hsub', ?_, ?_⟩
      · change sufficient g q s' (equiv g t)
        rwa [ht]
      · change usesToRealize g q (equiv g t) s'
        rwa [ht]
    have hkept : (kept q).Nonempty := by
      by_contra hempty
      have hz : kept q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      have hn : maintained q ⊆ maintained q0 := by
        intro r hr
        change r ∈ kept q at hr
        rw [hz] at hr
        exact False.elim (Finset.notMem_empty r hr)
      exact hnull t trivial ((hdraw q0 t).mpr (hrec.trans hn))
    have hc : (1 : ℝ) ≤ ((kept q).card : ℝ) := by
      exact_mod_cast (Finset.one_le_card.mpr hkept)
    change _ ≤ (calibration g (resource g q.val) : ℝ)
    rw [hbill q.val]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc heps.le
