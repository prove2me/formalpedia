-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.Code.equal_match_count_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T18:13:10.474521+00:00
-- url     : https://prove2.me/submissions/c2a45212-bcc8-4659-97df-3567a5d6b3ce

import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode

open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Code
theorem h49_gap {N : ℕ} (f : Fin N → ℕ) (hf : StrictMono f) :
    ∀ (k : ℕ) (a b : Fin N), b.val = a.val + k → f a + k ≤ f b := by
  intro k
  induction k with
  | zero => intro a b h; rw [show a = b from Fin.ext (by omega)]; simp
  | succ k ih =>
    intro a b h
    have hc : a.val + k < N := by omega
    have h1 := ih a ⟨a.val + k, hc⟩ rfl
    have h2 : f ⟨a.val + k, hc⟩ < f b := hf (Fin.mk_lt_of_lt_val (by omega))
    omega

theorem h49_step {N P : ℕ} (hP : 0 < P) (f : Fin N → ℕ) (hf : StrictMono f) (a b : Fin N)
    (hab : a < b) (hmod : a.val % P = b.val % P) : f a / P < f b / P := by
  have hb : a.val + P ≤ b.val := by
    have e1 := Nat.div_add_mod a.val P
    have e2 := Nat.div_add_mod b.val P
    have hlt : a.val / P < b.val / P := by
      by_contra hcon
      push_neg at hcon
      have : P * (b.val / P) ≤ P * (a.val / P) := Nat.mul_le_mul_left _ hcon
      have : (b:ℕ) < a := by omega
      exact absurd hab (not_lt.2 (le_of_lt this))
    have : P * (a.val / P) + P ≤ P * (b.val / P) := by
      have := Nat.mul_le_mul_left P hlt
      rw [Nat.mul_succ] at this; exact this
    omega
  have := h49_gap f hf (b.val - a.val) a b (by omega)
  have h3 : f a + P ≤ f b := by omega
  calc f a / P < f a / P + 1 := Nat.lt_succ_self _
    _ = (f a + P) / P := (Nat.add_div_right _ hP).symm
    _ ≤ f b / P := Nat.div_le_div_right h3

theorem solution {N P L : ℕ} (hP : 0 < P)
    (f g : Fin N → ℕ) (hf : StrictMono f) (hg : StrictMono g)
    (hL : ∀ s : Finset (Fin N),
      StrictMonoOn (fun i => f i / P) (s : Set (Fin N)) →
      StrictMonoOn (fun i => g i / P) (s : Set (Fin N)) → s.card ≤ L) :
    N ≤ P * L := by
  classical
  have hcard : N = ∑ r ∈ Finset.range P, (Finset.univ.filter fun i : Fin N => i.val % P = r).card := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := Finset.range P) (f := fun i : Fin N => i.val % P)
      (fun i _ => Finset.mem_range.2 (Nat.mod_lt _ hP))
    simpa using this
  rw [hcard]
  calc ∑ r ∈ Finset.range P, (Finset.univ.filter fun i : Fin N => i.val % P = r).card
      ≤ ∑ _r ∈ Finset.range P, L := by
        refine Finset.sum_le_sum fun r _ => hL _ ?_ ?_
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
          exact h49_step hP f hf a b hab (ha.trans hb.symm)
        · intro a ha b hb hab
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
          exact h49_step hP g hg a b hab (ha.trans hb.symm)
    _ = P * L := by simp

