-- Prove2me | solution 1 for APFB06.original_occupant_carries_typed_K1
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-02T03:31:49.800535+00:00
-- url     : https://prove2.me/submissions/8fbf4a1c-3c01-431c-ada7-5746aa19f4c5

import Definitions.hex_50.hex_97.Def_APFB06_OccupantScoreClauses
import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace APFOccupantScore
section
set_option autoImplicit false

namespace APFPaper5.K1

universe u

variable {ι : Type u} [Fintype ι]

theorem tableForm_symm (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (x y : ι → ℝ) :
    tableForm G x y = tableForm G y x := by
  unfold tableForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [hG i j]; ring

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

universe u

variable {ι : Type u} [Fintype ι]

theorem tableForm_isBilinear (G : ι → ι → ℝ) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e e' p; unfold tableForm
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro r e p; unfold tableForm
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · intro e p p'; unfold tableForm
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro r e p; unfold tableForm
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

universe u v

variable {ι : Type u} [Fintype ι] {W : Type v} [Fintype W]

omit [Fintype ι] in

theorem atomTable_symm (w : W → ℝ) (mark : ι → W → Bool) (i j : ι) :
    atomTable w mark i j = atomTable w mark j i := by
  unfold atomTable
  exact Finset.sum_congr rfl (fun a _ => by ring)

theorem atomTable_form (w : W → ℝ) (mark : ι → W → Bool) (x : ι → ℝ) :
    tableForm (atomTable w mark) x x = ∑ a, w a * (∑ i, x i * ind (mark i a)) ^ 2 := by
  unfold tableForm atomTable
  have h : ∀ i j, x i * (∑ a, w a * (ind (mark i a) * ind (mark j a))) * x j =
      ∑ a, w a * ((x i * ind (mark i a)) * (x j * ind (mark j a))) := by
    intro i j
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  simp only [h]
  calc ∑ i, ∑ j, ∑ a, w a * ((x i * ind (mark i a)) * (x j * ind (mark j a)))
      = ∑ i, ∑ a, ∑ j, w a * ((x i * ind (mark i a)) * (x j * ind (mark j a))) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ j, w a * ((x i * ind (mark i a)) * (x j * ind (mark j a))) :=
        Finset.sum_comm
    _ = ∑ a, w a * (∑ i, x i * ind (mark i a)) ^ 2 := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])

theorem atomTable_nonneg (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (mark : ι → W → Bool) (x : ι → ℝ) :
    0 ≤ tableForm (atomTable w mark) x x := by
  rw [atomTable_form]
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (sq_nonneg _))

theorem atomTable_faithful [DecidableEq ι] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (mark : ι → W → Bool)
    (hsingle : ∀ i, ∃ a, 0 < w a ∧ ∀ j, mark j a = decide (j = i))
    (x : ι → ℝ) (hx : tableForm (atomTable w mark) x x = 0) : x = 0 := by
  rw [atomTable_form] at hx
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hw a) (sq_nonneg _))).mp hx
  funext i
  obtain ⟨a, hpos, ha⟩ := hsingle i
  have h0 := hall a (Finset.mem_univ a)
  have hsq : (∑ j, x j * ind (mark j a)) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hpos)
    · exact h
  have hs : ∑ j, x j * ind (mark j a) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hsq
  have hval : ∑ j, x j * ind (mark j a) = x i := by
    have hterm : ∀ j, x j * ind (mark j a) = if j = i then x j else 0 := by
      intro j
      rw [ha j]
      by_cases hji : j = i <;> simp [ind, hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hval] at hs
  exact hs

theorem record_book_table_satisfies_K1 [DecidableEq ι] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (mark : ι → W → Bool)
    (hsingle : ∀ i, ∃ a, 0 < w a ∧ ∀ j, mark j a = decide (j = i)) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm (atomTable w mark)) ∧
      FaithfulNonnegDiagonal (tableForm (atomTable w mark)) (LinearEquiv.refl ℝ (ι → ℝ)) :=
  ⟨tableForm_isBilinear _,
    fun x => atomTable_nonneg w hw mark x,
    fun x hx => atomTable_faithful w hw mark hsingle x hx⟩

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

section Table

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tableForm_markClass (G : ι → ι → ℝ) (i j : ι) :
    tableForm G (markClass i) (markClass j) = G i j := by
  unfold tableForm markClass
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem table_linearizes (G : ι → ι → ℝ) :
    Linearizes (VP := ι → ℝ) (VE := ι → ℝ) (fun e p : ι => G e p) markClass markClass
      (tableForm G) :=
  fun e p => tableForm_markClass G e p

omit [DecidableEq ι] in

theorem nondegenerate_of_faithful_identity (G : ι → ι → ℝ)
    (h : FaithfulNonnegDiagonal (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ))) :
    IsNondegenerate (VP := ι → ℝ) (VE := ι → ℝ) (tableForm G) :=
  ⟨fun e he => h.2 e (he e), fun p hp => h.2 p (hp p)⟩

omit [DecidableEq ι] in

theorem orientationForm_zero_of_symm (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (x y : ι → ℝ) :
    orientationForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0 := by
  unfold orientationForm
  have h : tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) x) y =
      tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) y) x := tableForm_symm G hG x y
  rw [h]
  ring

omit [DecidableEq ι] in

theorem ledgerForm_eq_of_symm (G : ι → ι → ℝ) (hG : ∀ i j, G i j = G j i) (x y : ι → ℝ) :
    ledgerForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = tableForm G x y := by
  unfold ledgerForm
  have h : tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) y) x =
      tableForm G ((LinearEquiv.refl ℝ (ι → ℝ)) x) y := tableForm_symm G hG y x
  rw [h]
  show (tableForm G x y + tableForm G x y) / 2 = tableForm G x y
  ring

end Table

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

variable {D P R Record : Type*}

def SourceHasOwnPaidRecord {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D] (w : Record → ℝ)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (dist : ι → D) : Prop :=
  ∀ i, ∃ a, 0 < w a ∧ a ∈ sourceNeeds maintained sufficient usesToRealize {dist i} ∧
    a ∉ sourceNeeds maintained sufficient usesToRealize ((Finset.univ.erase i).image dist)

end APFPaper5.K1
end

section
set_option autoImplicit false

open APFPaper5.K1

namespace APFPaper1.Source

section

variable {D P R Record : Type*}

variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

def KeepingDraws : Prop :=
  ∀ (p : P) (S : Finset D), sourceNeeds maintained sufficient usesToRealize S ⊆ maintained p →
    SourceServes maintained sufficient usesToRealize p S

def EveryRecordIsDrawn (tested : D → Prop) : Prop :=
  ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    SourceServes maintained sufficient usesToRealize p S ∧
    r ∈ sourceNeeds maintained sufficient usesToRealize S

end

end APFPaper1.Source
end

section
set_option autoImplicit false

namespace APFPaper1.Source

section

variable {D P Record : Type*}

variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

def OneRecordEach : Prop :=
  ∃ recordOf : D → Set Record, ∀ (p : P) (d : D),
    (∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ↔
      recordOf d ⊆ maintained p

end

end APFPaper1.Source
end

section
set_option autoImplicit false

namespace APFLoFAshby.RecordFamily

def Part {D : Type*} (tested : D → Prop) (S0 : Finset D) :=
  {S : Finset D // S ⊆ S0 ∧ ∀ d ∈ S, tested d}

def records {D P Record : Type*}
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop)
    {tested : D → Prop} {S0 : Finset D} (S : Part tested S0) : Set Record :=
  APFPaper5.K1.sourceNeeds maintained sufficient usesToRealize S.val

end APFLoFAshby.RecordFamily
end

section
set_option autoImplicit false

open APFPaper5.K1

namespace APFPaper5.K1

variable {D P Record : Type*}

theorem sourceNeeds_mono (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) {S T : Finset D} (h : S ⊆ T) :
    sourceNeeds maintained sufficient usesToRealize S ⊆
      sourceNeeds maintained sufficient usesToRealize T := by
  intro a ha p hp
  exact ha p (fun d hd => hp d (h hd))

end APFPaper5.K1

namespace APFPaper1.Source

variable {D P Record : Type*}

variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

theorem keepingDraws_of_oneRecordEach
    (h : OneRecordEach maintained sufficient usesToRealize) :
    KeepingDraws maintained sufficient usesToRealize := by
  obtain ⟨recordOf, hrec⟩ := h
  intro p S hsub d hd
  refine (hrec p d).mpr (fun a ha => hsub ?_)
  show ∀ q : P, SourceServes maintained sufficient usesToRealize q S → a ∈ maintained q
  intro q hq
  exact (hrec q d).mp (hq d hd) ha

end APFPaper1.Source

namespace APFPaper1.Source

variable {D P Record : Type*}

variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

theorem exact_keeper_of_drawsExactly (tested : D → Prop)
    (hdrawn : EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (q : P) (S : Finset D)
    (hq : DrawsExactly maintained sufficient usesToRealize tested q S) :
    maintained q = sourceNeeds maintained sufficient usesToRealize S := by
  apply Set.Subset.antisymm
  · intro r hr
    obtain ⟨T, _, htested, hserve, hneed⟩ := hdrawn q r hr
    have hsub : T ⊆ S := fun d hd => hq.2 d (htested d hd) (hserve d hd)
    exact sourceNeeds_mono maintained sufficient usesToRealize hsub hneed
  · intro a ha
    exact ha q hq.1

end APFPaper1.Source
end

section
set_option autoImplicit false

open _root_.APFOccupantScore.APFPaper1.Source APFPaper5.K1

namespace APFLoFAshby.RecordFamily

variable {D P Record : Type*}

variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop) (tested : D → Prop) (S0 : Finset D)

theorem records_realized
    (hdrawn : EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (hparts : EveryPartDrawnAlone maintained sufficient usesToRealize tested S0)
    (S : Part tested S0) :
    ∃ q : P, DrawsExactly maintained sufficient usesToRealize tested q S.val ∧
      maintained q = records maintained sufficient usesToRealize S := by
  obtain ⟨q, hq⟩ := hparts S.val S.property.1
  exact ⟨q, hq, exact_keeper_of_drawsExactly maintained sufficient usesToRealize
    tested hdrawn q S.val hq⟩

theorem records_subset_iff
    (hone : OneRecordEach maintained sufficient usesToRealize)
    (hdrawn : EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (hparts : EveryPartDrawnAlone maintained sufficient usesToRealize tested S0)
    (S T : Part tested S0) :
    records maintained sufficient usesToRealize S ⊆
      records maintained sufficient usesToRealize T ↔ S.val ⊆ T.val := by
  constructor
  · intro hST
    obtain ⟨q, hq, hrecords⟩ := records_realized maintained sufficient usesToRealize
      tested S0 hdrawn hparts T
    have hs : SourceServes maintained sufficient usesToRealize q S.val :=
      keepingDraws_of_oneRecordEach maintained sufficient usesToRealize hone q S.val
        (hST.trans hrecords.symm.subset)
    intro d hd
    exact hq.2 d (S.property.2 d hd) (hs d hd)
  · exact sourceNeeds_mono maintained sufficient usesToRealize

end APFLoFAshby.RecordFamily
end

section
set_option autoImplicit false

open _root_.APFOccupantScore.APFPaper1.Source APFPaper5.K1

namespace APFLoFAshby.RecordKernel

variable {D P Record : Type*} [DecidableEq D]
  (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (uses : P → D → Set Record → Prop) (tested : D → Prop) (S0 : Finset D)
  (hone : OneRecordEach maintained sufficient uses)
  (hdrawn : EveryRecordIsDrawn maintained sufficient uses tested)
  (hparts : EveryPartDrawnAlone maintained sufficient uses tested S0)

include hone hdrawn hparts

omit [DecidableEq D] in

theorem private_record_against (S : Finset D) (hS : S ⊆ S0)
    (htS : ∀ d ∈ S, tested d) (d : D) (hd : d ∈ S0) (htd : tested d)
    (hnot : d ∉ S) :
    ∃ a, a ∈ sourceNeeds maintained sufficient uses {d} ∧
      a ∉ sourceNeeds maintained sufficient uses S := by
  classical
  by_contra h
  have hs : sourceNeeds maintained sufficient uses {d} ⊆
      sourceNeeds maintained sufficient uses S := by
    intro a ha
    by_contra hn
    exact h ⟨a, ha, hn⟩
  let one : RecordFamily.Part tested S0 :=
    ⟨{d}, Finset.singleton_subset_iff.mpr hd, by simpa using htd⟩
  let rest : RecordFamily.Part tested S0 := ⟨S, hS, htS⟩
  have href := (RecordFamily.records_subset_iff maintained sufficient uses tested S0
    hone hdrawn hparts one rest).mp hs
  exact hnot (href (Finset.mem_singleton_self d))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem indexed_private_record (dist : ι → D) (hinj : Function.Injective dist)
    (hin : ∀ i, dist i ∈ S0) (htest : ∀ i, tested (dist i)) (i : ι) :
    ∃ a, a ∈ sourceNeeds maintained sufficient uses {dist i} ∧
      a ∉ sourceNeeds maintained sufficient uses ((Finset.univ.erase i).image dist) := by
  apply private_record_against maintained sufficient uses tested S0 hone hdrawn hparts
  · intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact hin j
  · intro d hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact htest j
  · exact hin i
  · exact htest i
  · intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (hinj heq)

theorem own_paid_record (dist : ι → D) (hinj : Function.Injective dist)
    (hin : ∀ i, dist i ∈ S0) (htest : ∀ i, tested (dist i))
    (w : Record → ℝ)
    (hpos : ∀ a ∈ sourceNeeds maintained sufficient uses (Finset.univ.image dist), 0 < w a) :
    SourceHasOwnPaidRecord w maintained sufficient uses dist := by
  intro i
  obtain ⟨a, ha, hnot⟩ := indexed_private_record maintained sufficient uses tested S0
    hone hdrawn hparts dist hinj hin htest i
  refine ⟨a, hpos a ?_, ha, hnot⟩
  exact sourceNeeds_mono maintained sufficient uses
    (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)) ha

end APFLoFAshby.RecordKernel
end

section
set_option autoImplicit false

namespace APFPaper5.K1

section AnyRule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [Fintype W]

theorem partyScore_meets_K1_of_own_record (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (keeps : Finset ι → W → Bool)
    (hown : ∀ i, ∃ a, 0 < w a ∧ PartyTo keeps i a ∧ ∀ j, PartyTo keeps j a → j = i) :
    IsBilinear (VP := ι → ℝ) (VE := ι → ℝ) (tableForm (partyScore w keeps)) ∧
      FaithfulNonnegDiagonal (tableForm (partyScore w keeps)) (LinearEquiv.refl ℝ (ι → ℝ)) := by
  have hsingle : ∀ i, ∃ a, 0 < w a ∧ ∀ j, partyMark keeps j a = decide (j = i) := by
    intro i
    obtain ⟨a, hpos, hi, honly⟩ := hown i
    refine ⟨a, hpos, fun j => ?_⟩
    unfold partyMark
    by_cases hji : j = i
    · rw [hji, @decide_eq_true _ (Classical.propDecidable _) hi]
      exact (decide_eq_true rfl).symm
    · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h => hji (honly j h))]
      exact (decide_eq_false hji).symm
  have h : partyScore w keeps = atomTable w (partyMark keeps) := rfl
  rw [h]
  exact record_book_table_satisfies_K1 w hw (partyMark keeps) hsingle

end AnyRule

end APFPaper5.K1
end

section
set_option autoImplicit false

namespace APFPaper5.K1

variable {D P Record : Type*}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq D]

theorem source_own_record_of_alone_not_rest (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (dist : ι → D) (i : ι) (a : Record)
    (halone : a ∈ sourceNeeds maintained sufficient usesToRealize {dist i})
    (hrest : a ∉ sourceNeeds maintained sufficient usesToRealize ((Finset.univ.erase i).image dist)) :
    PartyTo (sourceKeeps maintained sufficient usesToRealize dist) i a ∧
      ∀ j, PartyTo (sourceKeeps maintained sufficient usesToRealize dist) j a → j = i := by
  constructor
  · refine ⟨∅, ?_, ?_⟩
    · unfold sourceKeeps
      apply @decide_eq_true _ (Classical.propDecidable _)
      have h : (insert i (∅ : Finset ι)).image dist = {dist i} := by simp
      rw [h]
      exact halone
    · unfold sourceKeeps
      apply @decide_eq_false _ (Classical.propDecidable _)
      intro h
      exact hrest (sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.image_subset_image (Finset.empty_subset _)) h)
  · rintro j ⟨S, h1, h2⟩
    unfold sourceKeeps at h1 h2
    have h1' : a ∈ sourceNeeds maintained sufficient usesToRealize ((insert j S).image dist) :=
      @of_decide_eq_true _ (Classical.propDecidable _) h1
    have h2' : a ∉ sourceNeeds maintained sufficient usesToRealize (S.image dist) :=
      @of_decide_eq_false _ (Classical.propDecidable _) h2
    by_contra hji
    by_cases hiS : i ∈ S
    · exact h2' (sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem dist hiS)) halone)
    · have hsub : insert j S ⊆ Finset.univ.erase i := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · exact Finset.mem_erase.mpr ⟨by rw [h]; exact hji, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hiS (e ▸ h), Finset.mem_univ _⟩
      exact hrest (sourceNeeds_mono maintained sufficient usesToRealize
        (Finset.image_subset_image hsub) h1')

end APFPaper5.K1
end

section
set_option autoImplicit false

open _root_.APFOccupantScore.APFPaper1.Source APFPaper5.K1

namespace APFLoFAshby.RecordKernel

variable {D P Record ι : Type*} [DecidableEq D] [Fintype ι] [DecidableEq ι]

variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (uses : P → D → Set Record → Prop) (tested : D → Prop) (S0 : Finset D)
  (hone : OneRecordEach maintained sufficient uses)
  (hdrawn : EveryRecordIsDrawn maintained sufficient uses tested)
  (hparts : EveryPartDrawnAlone maintained sufficient uses tested S0)
  (dist : ι → D) (hinj : Function.Injective dist)
  (hin : ∀ i, dist i ∈ S0) (htest : ∀ i, tested (dist i))

include hone hdrawn hparts hinj hin htest

theorem scoped_score_meets_K1 (K : Finset Record)
    (hcover : sourceNeeds maintained sufficient uses (Finset.univ.image dist) ⊆ (↑K : Set Record))
    (w : Record → ℝ) (hw : ∀ a ∈ K, 0 ≤ w a)
    (hpos : ∀ a ∈ sourceNeeds maintained sufficient uses (Finset.univ.image dist), 0 < w a) :
    IsBilinear (tableForm (scopedScore K w maintained sufficient uses dist)) ∧
      FaithfulNonnegDiagonal (tableForm (scopedScore K w maintained sufficient uses dist))
        (LinearEquiv.refl ℝ (ι → ℝ)) := by
  apply partyScore_meets_K1_of_own_record (fun a : ↥K => w a.val)
    (fun a => hw a.val a.property) (scopedKeeping K maintained sufficient uses dist)
  intro i
  obtain ⟨a, hposA, ha, hnot⟩ := own_paid_record maintained sufficient uses tested S0
    hone hdrawn hparts dist hinj hin htest w hpos i
  have hfull : a ∈ sourceNeeds maintained sufficient uses (Finset.univ.image dist) :=
    sourceNeeds_mono maintained sufficient uses
      (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)) ha
  have hp := source_own_record_of_alone_not_rest maintained sufficient uses dist i a ha hnot
  refine ⟨⟨a, hcover hfull⟩, hposA, hp.1, ?_⟩
  intro j hj
  exact hp.2 j hj

omit hone hinj in

theorem exact_finite_carrier (kept : P → Finset Record)
    (hkept : ∀ p, maintained p = (↑(kept p) : Set Record)) :
    ∃ q : P, DrawsExactly maintained sufficient uses tested q (Finset.univ.image dist) ∧
      maintained q = (↑(kept q) : Set Record) ∧
      (↑(kept q) : Set Record) = sourceNeeds maintained sufficient uses (Finset.univ.image dist) := by
  let part : RecordFamily.Part tested S0 := ⟨Finset.univ.image dist, by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact hin i, by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact htest i⟩
  obtain ⟨q, hq, heq⟩ := RecordFamily.records_realized maintained sufficient uses tested S0
    hdrawn hparts part
  exact ⟨q, hq, hkept q, (hkept q).symm.trans heq⟩

end APFLoFAshby.RecordKernel
end

section
set_option autoImplicit false

open APFPaper5.K1

namespace APFLoFAshby.RecordKernel

variable {D P Record ι : Type*} [DecidableEq D] [Fintype ι] [DecidableEq ι]
  (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (uses : P → D → Set Record → Prop) (dist : ι → D)

theorem party_mem_full (i : ι) (a : Record)
    (h : PartyTo (sourceKeeps maintained sufficient uses dist) i a) :
    a ∈ sourceNeeds maintained sufficient uses (Finset.univ.image dist) := by
  obtain ⟨S, hy, _⟩ := h
  have hmem : a ∈ sourceNeeds maintained sufficient uses ((insert i S).image dist) :=
    @of_decide_eq_true _ (Classical.propDecidable _) hy
  exact sourceNeeds_mono maintained sufficient uses
    (Finset.image_subset_image (Finset.subset_univ _)) hmem

theorem scoped_score_eq_sum (K : Finset Record) (w : Record → ℝ) (i j : ι) :
    scopedScore K w maintained sufficient uses dist i j =
      ∑ a ∈ K, w a * (ind (partyMark (sourceKeeps maintained sufficient uses dist) i a) *
        ind (partyMark (sourceKeeps maintained sufficient uses dist) j a)) := by
  unfold scopedScore partyScore atomTable
  change (∑ a : ↥K, w a.val *
    (ind (partyMark (sourceKeeps maintained sufficient uses dist) i a.val) *
     ind (partyMark (sourceKeeps maintained sufficient uses dist) j a.val))) = _
  exact Finset.sum_coe_sort K (fun a : Record => w a *
    (ind (partyMark (sourceKeeps maintained sufficient uses dist) i a) *
     ind (partyMark (sourceKeeps maintained sufficient uses dist) j a)))

end APFLoFAshby.RecordKernel
end

set_option autoImplicit false
open APFPaper1.Continuation _root_.APFOccupantScore.APFPaper1.Source APFB06 APFB01 APFPaper5.K1
open APFLoFAshby.RecordKernel
namespace APFLoFAshby.CurrentOccupantScore

/-- Two finite enclosures of the same original source needs give the same
existing score. No finite universe of all records, weight sign or source law is
needed: all party contributions are already in the original full needs. -/
theorem scoped_score_eq_of_covers
    {D P Record ι : Type*} [DecidableEq D] [Fintype ι] [DecidableEq ι]
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (uses : P → D → Set Record → Prop) (dist : ι → D)
    (K L : Finset Record)
    (hK : sourceNeeds maintained sufficient uses (Finset.univ.image dist) ⊆ (↑K : Set Record))
    (hL : sourceNeeds maintained sufficient uses (Finset.univ.image dist) ⊆ (↑L : Set Record))
    (w : Record → ℝ) :
    scopedScore K w maintained sufficient uses dist =
      scopedScore L w maintained sufficient uses dist := by
  classical
  funext i j
  rw [scoped_score_eq_sum, scoped_score_eq_sum]
  let term := fun a : Record => w a *
    (ind (partyMark (sourceKeeps maintained sufficient uses dist) i a) *
     ind (partyMark (sourceKeeps maintained sufficient uses dist) j a))
  change (∑ a ∈ K, term a) = ∑ a ∈ L, term a
  have extend : ∀ M : Finset Record,
      sourceNeeds maintained sufficient uses (Finset.univ.image dist) ⊆ (↑M : Set Record) →
      M ⊆ K ∪ L → (∑ a ∈ M, term a) = ∑ a ∈ K ∪ L, term a := by
    intro M hM hsub
    apply Finset.sum_subset hsub
    intro a _ hnot
    have hp : ¬ PartyTo (sourceKeeps maintained sufficient uses dist) i a :=
      fun h => hnot (hM (party_mem_full maintained sufficient uses dist i a h))
    simp [term, partyMark, hp, ind]
  exact (extend K hK Finset.subset_union_left).trans
    (extend L hL Finset.subset_union_right).symm

variable {Context : Type*} {Frag : Context → Context → Type*}
variable {Raw R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)
variable (hB06 : OccupantScoreClauses step resource calibration C D protocols J
  actualJoint keptFrag sufficient usesToRealize tested epsilon)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

include hB06 in
/-- Same original actual occurrence and whole p, with the whole bill preserved.
The score uses any finite injective tested list inside its carried family.
The exact subfamily drawer q is ONLY a comparison witness for score equality;
it does not replace p, the full carried task, J, resource or admission.
No all-tested or nonempty-tested-family claim follows from this theorem. -/
theorem original_occupant_carries_source_score :
    ∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
        (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
      ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
        let kept := fun q : {q // q ∈ protocols o.1} =>
          keptByFragments keptFrag o.1 q.val.2
        let maintained := fun q => (↑(kept q) : Set (Record o.1))
        (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
        DrawsExactly maintained (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
        EveryPartDrawnAlone maintained (sufficient o.1) (usesToRealize o.1)
          (tested o.1) o.2.carried ∧
        0 < epsilon o.1 ∧
        calibration o.1 (resource o.1 p.val) ≤ C o.1 ∧
        (calibration o.1 (resource o.1 p.val) : ℝ) =
          epsilon o.1 * ((kept p).card : ℝ) ∧
        ∀ dist : ι → Task (Cont step resource calibration C o.1) (D o.1),
          Function.Injective dist → (∀ i, dist i ∈ o.2.carried) →
          (∀ i, tested o.1 (dist i)) →
          IsBilinear (tableForm
            (scopedScore (kept p) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist)) ∧
          FaithfulNonnegDiagonal (tableForm
            (scopedScore (kept p) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist))
            (LinearEquiv.refl ℝ (ι → ℝ)) ∧
          ∃ q : {q // q ∈ protocols o.1},
            DrawsExactly maintained (sufficient o.1) (usesToRealize o.1)
              (tested o.1) q (Finset.univ.image dist) ∧
            (↑(kept q) : Set (Record o.1)) =
              sourceNeeds maintained (sufficient o.1) (usesToRealize o.1)
                (Finset.univ.image dist) ∧
            scopedScore (kept p) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist =
            scopedScore (kept q) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist := by
  obtain ⟨o, ho, hn, hcost, p, hJ, hadm, hdraw, hparts⟩ := hB06.1
  obtain ⟨hone, hdrawn⟩ := hB06.2.1 o.1
  obtain ⟨heps, hbill⟩ := hB06.2.2 o.1
  have hbudget : calibration o.1 (resource o.1 p.val) ≤ C o.1 := by
    obtain ⟨x, hx⟩ := hadm
    exact hx.2
  refine ⟨o, ho, hn, hcost, p, hJ, hadm, hdraw, hparts, heps, hbudget,
    hbill p.val, ?_⟩
  intro dist hinj hin htest
  let kept := fun q : {q // q ∈ protocols o.1} => keptByFragments keptFrag o.1 q.val.2
  let maintained := fun q => (↑(kept q) : Set (Record o.1))
  have hcover : sourceNeeds maintained (sufficient o.1) (usesToRealize o.1)
      (Finset.univ.image dist) ⊆ (↑(kept p) : Set (Record o.1)) := by
    intro r hr
    apply hr p
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact hdraw.1 (dist i) (hin i)
  obtain ⟨hbil, hfaith⟩ := scoped_score_meets_K1 maintained (sufficient o.1)
    (usesToRealize o.1) (tested o.1) o.2.carried hone hdrawn hparts dist hinj hin htest
    (kept p) hcover (fun _ => epsilon o.1) (fun _ _ => heps.le) (fun _ _ => heps)
  obtain ⟨q, hq, _, hqneeds⟩ := exact_finite_carrier maintained (sufficient o.1)
    (usesToRealize o.1) (tested o.1) o.2.carried hdrawn hparts dist hin htest
    kept (fun _ => rfl)
  exact ⟨hbil, hfaith, q, hq, hqneeds,
    scoped_score_eq_of_covers maintained (sufficient o.1) (usesToRealize o.1)
      dist (kept p) (kept q) hcover hqneeds.symm.subset (fun _ => epsilon o.1)⟩

end APFLoFAshby.CurrentOccupantScore


set_option autoImplicit false
open APFPaper1.Continuation _root_.APFOccupantScore.APFPaper1.Source APFB06 APFB01 APFPaper5.K1
open APFLoFAshby.RecordKernel
namespace APFLoFAshby.CurrentOccupantK1

variable {Context : Type*} {Frag : Context → Context → Type*}
variable {Raw R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)
variable (hB06 : OccupantScoreClauses step resource calibration C D protocols J
  actualJoint keptFrag sufficient usesToRealize tested epsilon)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

include hB06 in
/-- The original whole occupant's existing score satisfies the author-ruled
class-level K1 properties. Every original task/J/admission/cost/bill clause and
the comparison q are retained from the upstream theorem without reconstruction.
The role exchange is identity and K1 supplies no orientation. -/
theorem original_occupant_carries_typed_K1 :
    ∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
        (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
      ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
        let kept := fun q : {q // q ∈ protocols o.1} =>
          keptByFragments keptFrag o.1 q.val.2
        let maintained := fun q => (↑(kept q) : Set (Record o.1))
        (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
        DrawsExactly maintained (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
        EveryPartDrawnAlone maintained (sufficient o.1) (usesToRealize o.1)
          (tested o.1) o.2.carried ∧
        0 < epsilon o.1 ∧
        calibration o.1 (resource o.1 p.val) ≤ C o.1 ∧
        (calibration o.1 (resource o.1 p.val) : ℝ) =
          epsilon o.1 * ((kept p).card : ℝ) ∧
        ∀ dist : ι → Task (Cont step resource calibration C o.1) (D o.1),
          Function.Injective dist → (∀ i, dist i ∈ o.2.carried) →
          (∀ i, tested o.1 (dist i)) →
          let G := scopedScore (kept p) (fun _ => epsilon o.1) maintained
            (sufficient o.1) (usesToRealize o.1) dist
          (∀ i j : ι, G i j = G j i) ∧
          Linearizes G markClass markClass (tableForm G) ∧
          IsBilinear (tableForm G) ∧
          IsNondegenerate (tableForm G) ∧
          FaithfulNonnegDiagonal (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) ∧
          (∀ x y : ι → ℝ,
            orientationForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0) ∧
          (∀ x y : ι → ℝ,
            ledgerForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y =
              tableForm G x y) ∧
          ∃ q : {q // q ∈ protocols o.1},
            DrawsExactly maintained (sufficient o.1) (usesToRealize o.1)
              (tested o.1) q (Finset.univ.image dist) ∧
            (↑(kept q) : Set (Record o.1)) =
              sourceNeeds maintained (sufficient o.1) (usesToRealize o.1)
                (Finset.univ.image dist) ∧
            scopedScore (kept p) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist =
            scopedScore (kept q) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist := by
  obtain ⟨o, ho, hn, hcost, p, hJ, hadm, hdraw, hparts, heps, hbudget, hbill, hscore⟩ :=
    APFLoFAshby.CurrentOccupantScore.original_occupant_carries_source_score
      step resource calibration C D protocols J actualJoint keptFrag
      sufficient usesToRealize tested epsilon hB06 (ι := ι)
  refine ⟨o, ho, hn, hcost, p, hJ, hadm, hdraw, hparts, heps, hbudget, hbill, ?_⟩
  intro dist hinj hin htest
  obtain ⟨hbil, hfaith, q, hq, hqneeds, heq⟩ := hscore dist hinj hin htest
  let kept := fun q : {q // q ∈ protocols o.1} => keptByFragments keptFrag o.1 q.val.2
  let maintained := fun q => (↑(kept q) : Set (Record o.1))
  let G := scopedScore (kept p) (fun _ => epsilon o.1) maintained
    (sufficient o.1) (usesToRealize o.1) dist
  have hsymm : ∀ i j : ι, G i j = G j i := by
    intro i j
    exact atomTable_symm (fun a : ↥(kept p) => epsilon o.1)
      (partyMark (scopedKeeping (kept p) maintained (sufficient o.1)
        (usesToRealize o.1) dist)) i j
  exact ⟨hsymm, table_linearizes G, hbil,
    nondegenerate_of_faithful_identity G hfaith, hfaith,
    orientationForm_zero_of_symm G hsymm, ledgerForm_eq_of_symm G hsymm,
    q, hq, hqneeds, heq⟩

end APFLoFAshby.CurrentOccupantK1

end APFOccupantScore

open APFOccupantScore APFOccupantScore.APFPaper1.Source APFOccupantScore.APFLoFAshby.RecordKernel APFOccupantScore.APFPaper5.K1 APFPaper1.Continuation APFB01 APFB06
set_option autoImplicit false
variable {Context : Type*} {Frag : Context → Context → Type*}
variable {Raw R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) →
  Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint :
  Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)
variable (hB06 : OccupantScoreClauses step resource calibration C D protocols J
  actualJoint keptFrag sufficient usesToRealize tested epsilon)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
include hB06
theorem solution :
    ∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
      o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
      originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
        (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
      ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
        let kept := fun q : {q // q ∈ protocols o.1} =>
          keptByFragments keptFrag o.1 q.val.2
        let maintained := fun q => (↑(kept q) : Set (Record o.1))
        (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
        DrawsExactly maintained (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
        EveryPartDrawnAlone maintained (sufficient o.1) (usesToRealize o.1)
          (tested o.1) o.2.carried ∧
        0 < epsilon o.1 ∧
        calibration o.1 (resource o.1 p.val) ≤ C o.1 ∧
        (calibration o.1 (resource o.1 p.val) : ℝ) =
          epsilon o.1 * ((kept p).card : ℝ) ∧
        ∀ dist : ι → Task (Cont step resource calibration C o.1) (D o.1),
          Function.Injective dist → (∀ i, dist i ∈ o.2.carried) →
          (∀ i, tested o.1 (dist i)) →
          let G := scopedScore (kept p) (fun _ => epsilon o.1) maintained
            (sufficient o.1) (usesToRealize o.1) dist
          (∀ i j : ι, G i j = G j i) ∧
          Linearizes G markClass markClass (tableForm G) ∧
          IsBilinear (tableForm G) ∧
          IsNondegenerate (tableForm G) ∧
          FaithfulNonnegDiagonal (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) ∧
          (∀ x y : ι → ℝ,
            orientationForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y = 0) ∧
          (∀ x y : ι → ℝ,
            ledgerForm (tableForm G) (LinearEquiv.refl ℝ (ι → ℝ)) x y =
              tableForm G x y) ∧
          ∃ q : {q // q ∈ protocols o.1},
            DrawsExactly maintained (sufficient o.1) (usesToRealize o.1)
              (tested o.1) q (Finset.univ.image dist) ∧
            (↑(kept q) : Set (Record o.1)) =
              sourceNeeds maintained (sufficient o.1) (usesToRealize o.1)
                (Finset.univ.image dist) ∧
            scopedScore (kept p) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist =
            scopedScore (kept q) (fun _ => epsilon o.1) maintained
              (sufficient o.1) (usesToRealize o.1) dist := by
  exact APFOccupantScore.APFLoFAshby.CurrentOccupantK1.original_occupant_carries_typed_K1 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon hB06
