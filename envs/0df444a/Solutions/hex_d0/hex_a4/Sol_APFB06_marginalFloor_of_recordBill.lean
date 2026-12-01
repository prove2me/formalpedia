-- Prove2me | solution 1 for APFB06.marginalFloor_of_recordBill
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-01T01:38:08.20016+00:00
-- url     : https://prove2.me/submissions/750aed7d-e82e-4a3a-b007-f231a31192f6

import Definitions.hex_85.hex_8b.Def_APFB06_RecordBill
import Definitions.hex_ba.hex_bb.Def_APF_B05_DeclaredInput_r2
import Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput
import Mathlib.Tactic.Linarith

/-! B05 on the original tested domain, as a consequence of B06's process bill.
The least-record-count argument is from APFPaper1.Source.marginalFloor_of_bill.
The same protocol, whole-word resource, calibration and maintained support
are used by both the bill and the published family cost. -/
set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source
open APFB06

theorem solution
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hB06 : OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon) :
    APFB05.MarginalFloor (fun g (p : {p // p ∈ protocols g}) => resource g p.val)
      calibration
      (fun g (p : {p // p ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize (fun _ _ => True) (fun g => (C g : ℝ)) epsilon := by
  intro g
  obtain ⟨heps, hbill⟩ := hB06.2 g
  refine ⟨heps, ?_⟩
  intro S d _ hS hT hnov
  let kept (p : {w // w ∈ protocols g}) := keptByFragments keptFrag g p.val.2
  let maintained (p : {w // w ∈ protocols g}) := (↑(kept p) : Set (Record g))
  let whole (p : {w // w ∈ protocols g}) := resource g p.val
  let cost := familyCost whole (calibration g) maintained (sufficient g) (usesToRealize g)
  let serves (p : {w // w ∈ protocols g}) (F : Finset (Task (Cont step resource calibration C g) (D g))) :=
    ∀ e ∈ F, ∃ u : Set (Record g),
      u ⊆ maintained p ∧ sufficient g p u e ∧ usesToRealize g p e u
  have least (F) (hF : familyFeasible maintained (sufficient g) (usesToRealize g) F) :
      ∃ p, serves p F ∧ (∀ q, serves q F → (kept p).card ≤ (kept q).card) ∧
        cost F = epsilon g * ((kept p).card : ℝ) := by
    classical
    have hex : ∃ n : ℕ, ∃ p, serves p F ∧ (kept p).card = n := by
      obtain ⟨p,hp⟩ := hF
      exact ⟨_, p, hp, rfl⟩
    obtain ⟨p,hp,hpn⟩ := Nat.find_spec hex
    have hmin (q) (hq : serves q F) : (kept p).card ≤ (kept q).card := by
      rw [hpn]
      exact Nat.find_min' hex ⟨q,hq,rfl⟩
    refine ⟨p,hp,hmin,?_⟩
    unfold cost familyCost
    apply IsLeast.csInf_eq
    refine ⟨⟨p,hp,hbill p.val⟩, ?_⟩
    rintro _ ⟨q,hq,rfl⟩
    change _ ≤ (calibration g (resource g q.val) : ℝ)
    rw [hbill q.val]
    apply mul_le_mul_of_nonneg_left _ heps.le
    exact_mod_cast hmin q hq
  obtain ⟨p,hp,hmin,hcostS⟩ := least S hS.1
  obtain ⟨q,hq,_,hcostT⟩ := least (insert d S) hT.1
  have hqS : serves q S := fun e he => hq e (Finset.mem_insert_of_mem he)
  have hlt : (kept p).card < (kept q).card := by
    apply Nat.lt_of_le_of_ne (hmin q hqS)
    intro heq
    obtain ⟨eta, heta, hnovel⟩ := hnov
    apply hnovel q hqS
    · change (calibration g (resource g q.val) : ℝ) ≤ cost S + eta
      rw [hcostS, hbill q.val]
      change epsilon g * ((kept q).card : ℝ) ≤ epsilon g * ((kept p).card : ℝ) + eta
      rw [heq]
      linarith
    · obtain ⟨u, hsub, hsuff, _⟩ := hq d (Finset.mem_insert_self d S)
      exact ⟨u, hsub, hsuff⟩
  have hcount : ((kept p).card : ℝ) + 1 ≤ ((kept q).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hprice := mul_le_mul_of_nonneg_left hcount heps.le
  change epsilon g ≤ cost (insert d S) - cost S
  rw [hcostS, hcostT]
  linarith [mul_add (epsilon g) ((kept p).card : ℝ) 1]
