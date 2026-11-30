-- Prove2me | solution 1 for APFPaper5.K2.recorded_states_triangle
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-11-16T16:05:43.926951+00:00
-- url     : https://prove2.me/submissions/46419fa7-6013-4bad-9b15-86a0e32ab119

import Definitions.hex_d9.hex_b0.Def_APFPaper5_K2_recorded_classes_Vocabulary
/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K2_recorded_classes
title: What is recorded: the class of a state is the list of records its held family keeps; its cost is the ledger's; any three such classes obey the record ledger's bound, so a turned mark is not among them
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-15 13:52 HST, "Seems like this is ok as it's about records which are not ever in
 superposition?", and 13:54 HST, "Yes" (RULING_C_for_what_is_recorded_2026-11-15): C for what is recorded;
 records are never in superposition; the unrecorded part is left to K3.
source: Def_APFPaper5_K2_StateClass (keptClass, recordForm); Thm_APFPaper5_K2_state_class_candidates
 (keptClass_cost); Thm_APFPaper5_K1_record_tables_and_turns (atomTable_triangle, turnTable). Paper 1
 Supplement v9.28:1829-1843 (a structural alignment: a carrier and the finite family of distinctions each
 reading 1 on it).
consumes_inputs: none.
definitions:
 - heldFamily: among listed distinctions, those that read true on the state.
 - recordedClass: the list of records the held family keeps.
theorems:
 - (mem_heldFamily) a distinction is in the held family exactly when it is listed and reads true.
 - (recordedClass_cost) the weighted overlap of the recorded class with itself is the cost of the records the
   held family keeps.
 - (keptClass_triangle, recorded_states_triangle) for costs that are never negative, the classes of any three
   held families, and so of any three states, obey the record ledger's bound.
 - (no_three_recorded_classes_have_turnTable) so no three recorded classes have the table of a mark, its
   turn and its double turn, for any turn strictly between none and the quarter turn.
reading: "records are never in superposition" is, as typed, that a recorded class is a list of records. A
 turned mark is then not a recorded class. Nothing here says what it is.
not claimed: anything about what a state holds that is not recorded; any action of a hold or a test on
 recorded classes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.hex_f9.hex_ab.Def_APFPaper5_K2_StateClass
import Theorems.hex_ac.hex_b5.Thm_APFPaper5_K2_atomTable_eq_recordForm
import Theorems.hex_36.hex_33.Thm_APFPaper5_K2_tableForm_atomTable_eq_recordForm
import Theorems.hex_11.hex_84.Thm_APFPaper5_K2_activeClass_after_hold_of_no_turn
import Theorems.hex_92.hex_36.Thm_APFPaper5_K2_activeClass_after_turn
import Theorems.hex_04.hex_88.Thm_APFPaper5_K2_activeClass_cost
import Theorems.hex_0a.hex_b5.Thm_APFPaper5_K2_shared_record_counts_four
import Theorems.hex_cb.hex_1c.Thm_APFPaper5_K2_sideClass_after_hold
import Theorems.hex_3a.hex_d2.Thm_APFPaper5_K2_opposite_sides_cancel
import Theorems.hex_25.hex_52.Thm_APFPaper5_K2_keptClass_cost
import Theorems.hex_40.hex_27.Thm_APFPaper5_K2_keptClass_union_of_disjoint
import Definitions.hex_ac.hex_f3.Def_APFPaper5_K1_record_tables_and_turns_Vocabulary
import Theorems.hex_90.hex_84.Thm_APFPaper5_K1_atomTable_triangle
import Theorems.hex_89.hex_6b.Thm_APFPaper5_K1_atomTable_le_diag
import Theorems.hex_34.hex_8c.Thm_APFPaper5_K1_sourcePartyScore_triangle
import Theorems.hex_63.hex_12.Thm_APFPaper5_K1_turnTable_symm
import Theorems.hex_76.hex_c9.Thm_APFPaper5_K1_turnTable_breaks_triangle
import Theorems.hex_5a.hex_ad.Thm_APFPaper5_K1_no_record_ledger_has_turnTable
import Theorems.hex_39.hex_9b.Thm_APFPaper5_K1_no_three_distinctions_have_turnTable
import Theorems.hex_03.hex_74.Thm_APFPaper5_K1_turnTable_half_form
import Theorems.hex_f9.hex_fe.Thm_APFPaper5_K1_turnTable_half_nonneg
import Theorems.hex_b5.hex_f3.Thm_APFPaper5_K1_turnTable_half_faithful
import Theorems.hex_7f.hex_dc.Thm_APFPaper5_K1_ownTable_eq
import Theorems.hex_ee.hex_da.Thm_APFPaper5_K1_turnClass_negative
import Theorems.hex_f6.hex_4f.Thm_APFPaper5_K1_turnTable_on_classes

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2

universe uX uD uW
variable {X : Type uX} {D : Type uD} {W : Type uW}





theorem mem_heldFamily (reads : D → X → Bool) (S : Finset D) (x : X) (d : D) :
    d ∈ heldFamily reads S x ↔ d ∈ S ∧ reads d x = true :=
  Finset.mem_filter

/-- The cost of what is recorded of a state is the cost of the records its held family keeps. -/
theorem recordedClass_cost [Fintype W] (w : W → ℝ) (keeps : Finset D → W → Bool)
    (reads : D → X → Bool) (S : Finset D) (x : X) :
    recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S x) =
      keptCost w keeps (heldFamily reads S x) :=
  keptClass_cost w keeps (heldFamily reads S x)

/-- The classes of any three held families obey the record ledger's bound. -/
theorem keptClass_triangle [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (keeps : Finset D → W → Bool) (S T U : Finset D) :
    recordForm w (keptClass keeps S) (keptClass keeps T) +
        recordForm w (keptClass keeps S) (keptClass keeps U) -
        recordForm w (keptClass keeps T) (keptClass keeps U) ≤
      recordForm w (keptClass keeps S) (keptClass keeps S) :=
  atomTable_triangle w hw (fun (F : Finset D) (a : W) => keeps F a) S T U

/-- So do the recorded classes of any three states. -/
theorem recorded_states_triangle [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (keeps : Finset D → W → Bool) (reads : D → X → Bool) (S : Finset D) (x y z : X) :
    recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S y) +
        recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S z) -
        recordForm w (recordedClass keeps reads S y) (recordedClass keeps reads S z) ≤
      recordForm w (recordedClass keeps reads S x) (recordedClass keeps reads S x) :=
  keptClass_triangle w hw keeps _ _ _

/-- No three recorded classes have the table of a mark, its turn and its double turn. -/
theorem no_three_recorded_classes_have_turnTable [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (keeps : Finset D → W → Bool) (F : Fin 3 → Finset D) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ¬ ∀ i j, recordForm w (keptClass keeps (F i)) (keptClass keeps (F j)) = turnTable t i j :=
  no_record_ledger_has_turnTable w hw (fun (i : Fin 3) (a : W) => keeps (F i) a) t h0 h1

end APFPaper5.K2


universe apfNative_uX apfNative_uD apfNative_uW
theorem solution :
∀ {X : Type apfNative_uX} {D : Type apfNative_uD} {W : Type apfNative_uW} [inst : Fintype.{apfNative_uW} W]
  (w : W → Real)
  (hw :
    ∀ (a : W),
      @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (w a))
  (keeps : Finset.{apfNative_uD} D → W → Bool) (reads : D → X → Bool) (S : Finset.{apfNative_uD} D) (x y z : X),
  @LE.le.{0} Real Real.instLE
    (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real Real.instSub)
      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
        (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S y))
        (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)
          (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S z)))
      (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
        (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S y)
        (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S z)))
    (@APFPaper5.K2.recordForm.{apfNative_uW} W inst w
      (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)
      (@APFPaper5.K2.recordedClass.{apfNative_uX, apfNative_uD, apfNative_uW} X D W keeps reads S x)) := by
  exact @APFPaper5.K2.recorded_states_triangle
