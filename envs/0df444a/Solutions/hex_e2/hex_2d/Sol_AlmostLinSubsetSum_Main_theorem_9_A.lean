-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.theorem_9_A
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T09:48:11.534648+00:00
-- url     : https://prove2.me/submissions/fab16a59-5712-4ae0-8964-f3f8c56edcd4

/-
    The Chang–Freiman formalization and its supporting modules are from the following
    Apache License 2.0 source revisions, with proof compatibility changes for Lean 4.33.1.
      gdahia/ChangFreimanRuzsa b5f21d2bef58a5609ab4b1720fd2d27c78461da3
      gdahia/SumOfSetsInSeveralDimensions 9a655a95e167081b5a01ad5505b13c59933457e4
      TauCetiProject/TauCeti 1f9b4414105d86e487a4ac4c3d3397076a44d0d2
      YaelDillies/apap cfce977a6d11d6175c450547e7593773e37ba36e
      leanprover-community/add-combi 1b6b09fb20c7f06fe77b84c579c6b73a20ddbd34
    The Kneser proof is from Mantas Bakšys and Yaël Dillies at Apache License 2.0,
    preserved in veljjanoski/erdos338-palomar a699263d0f7cdce0e5b3026bce86eab30973d0f8.
    The source modules retain their copyright and author notices.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
import Definitions.hex_4f.hex_0b.Def_AlmostLinSubsetSum_Main_GAP
import Mathlib
set_option autoImplicit true

section
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/
/- Copied unchanged from https://github.com/YaelDillies/misc-yd, file
`MiscYD/AddCombi/Kneser/MulStab.lean` at commit `f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba`
(Apache-2.0). -/





/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/


open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}

local notation s " +ₛ " N => Finset.image ((↑) : α → α ⧸ N) s
local notation s " +ˢ " N => Set.image ((↑) : α → α ⧸ N) s

section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}

@[to_additive]
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/
@[to_additive /-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/]
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[to_additive (attr := simp)]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

@[to_additive]
lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _

@[to_additive]
lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[to_additive (attr := simp)]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]

@[to_additive]
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

@[to_additive]
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

@[to_additive]
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[to_additive (attr := simp)]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[to_additive (attr := simp)]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]

@[to_additive]
lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[to_additive (attr := simp)]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

@[to_additive] protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab

@[to_additive]
lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[to_additive (attr := simp)]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

@[to_additive (attr := simp)]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]

@[to_additive]
lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab

@[to_additive]
lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[to_additive (attr := simp)]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]

@[to_additive]
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]

@[to_additive]
lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2

@[to_additive]
lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[to_additive (attr := simp)]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]

@[to_additive]
lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}

@[to_additive]
lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha

@[to_additive]
lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[to_additive (attr := simp)]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

@[to_additive (attr := simp)]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]

@[to_additive]
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset

@[to_additive]
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]

@[to_additive]
lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[to_additive (attr := simp)]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

@[to_additive (attr := simp)]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

@[to_additive]
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

@[to_additive]
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' (s +ˢ stabilizer α (t : Set α)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in
@[to_additive]
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' (s +ˢ stabilizer α (s : Set α)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]

@[to_additive]
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h

@[to_additive]
lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb

@[to_additive]
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _

@[to_additive]
lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s

@[to_additive]
lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStab`. -/
@[to_additive (attr := implicit_reducible)
/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.addStab`. -/]
private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩

@[to_additive]
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/
@[to_additive /-- A version of Lagrange's theorem. -/]
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #(s +ₛ stabilizer α (t : Set α)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (s +ˢ stabilizer α (t : Set α))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

@[to_additive]
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((s * t) +ₛ stabilizer α (↑(s * t) : Set α)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    ↑(s * t) +ˢ stabilizer α (↑(s * t) : Set α)
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/
@[to_additive /-- A version of Lagrange's theorem. -/]
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #((s +ₛ stabilizer α (↑(s * t) : Set α)) * (t +ₛ stabilizer α (↑(s * t) : Set α))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    ((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)))
  have image_coe_mul :
    ((↑(s * t) : Set α) +ˢ stabilizer α (↑(s * t) : Set α)) =
      (s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)))) =
      ((s * t).mulStab ×
        ↥((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : (s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α)) =
    ↑((s +ₛ stabilizer α (↑(s * t) : Set α)) * (t +ₛ stabilizer α (↑(s * t) : Set α))) := by simp
  have h3 :
    Fintype.card ((s +ˢ stabilizer α (↑(s * t) : Set α)) * (t +ˢ stabilizer α (↑(s * t) : Set α))) =
      Fintype.card ((s +ₛ stabilizer α (↑(s * t) : Set α)) *
        (t +ₛ stabilizer α (↑(s * t) : Set α))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]

@[to_additive]
lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #(t +ₛ s) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]

@[to_additive]
lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : (t.mulStab +ₛ s) = (t +ₛ s).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)

end Finset

end
section
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/
/- Copied from https://github.com/YaelDillies/misc-yd, file `MiscYD/AddCombi/Kneser/Kneser.lean` at
commit `f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba` (Apache-2.0). Changes: the import of `MulStab`
points to its copy in this project, and the case name `ind` of `Nat.strong_induction_on` is `h`
in the Mathlib version used here. -/





/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/


open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/-! ### Auxiliary results -/

@[to_additive]
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

@[to_additive]
lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

@[to_additive]
lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

@[to_additive]
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst

@[to_additive]
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

@[to_additive]
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

set_option linter.dupNamespace false in
@[to_additive]
private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
@[to_additive /-- **Kneser's addition theorem**: A lower bound on the size of `s + t` in terms of
its stabilizer. -/]
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStab) = #(s * t).mulStab * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

/-- The strict version of **Kneser's multiplication theorem**. If the LHS of `Finset.mul_kneser`
does not equal the RHS, then it is in fact much smaller. -/
@[to_additive /-- The strict version of **Kneser's addition theorem**. If the LHS of
`Finset.add_kneser` does not equal the RHS, then it is in fact much smaller. -/]
lemma mul_strict_kneser (h : #(s * (s * t).mulStab) + #(t * (s * t).mulStab) <
      #(s * t) + #(s * t).mulStab) :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
    card_mulStab_dvd_card _

end Finset

end

#print axioms Finset.add_kneser


set_option maxHeartbeats 0

set_option maxRecDepth 8192

private def Submodule.prodEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (S : Submodule R M) (T : Submodule R N) : S.prod T ≃ₗ[R] S × T where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Source module: ChangFreimanRuzsa.GAP.Basic -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/










/-!
# Generalized arithmetic progressions

A generalized arithmetic progression (GAP) in an additive monoid `G` is given by an `origin : G`
and a finitely supported `bound : G →₀ ℕ`. Its points are `origin + ∑ v, c v • v` with
`c ≤ bound`. The steps are the elements `v` with `bound v ≠ 0`, and the length of the step `v` is
`bound v + 1`. The sum of two progressions adds the origins and the bounds, so that the points of
`P + Q` are the sums of a point of `P` and a point of `Q`.

Numbering the steps as `P.step i` for `i : Fin P.dim`, with lengths
`P.length i = P.bound (P.step i) + 1 ≥ 2`, gives the usual description of the points of `P` as
`P.origin + ∑ i, w i • P.step i` with `w i < P.length i`.

A progression `P` is `2`-proper when `P + P` is proper, as in Bilu's condition `F₂` and in Tao and
Vu. Green and Tao call a progression with numbered steps `s i` and lengths `ℓ i` `2`-proper when
the points `2 • origin + ∑ i, w i • s i` with `w i < 2 * ℓ i` are distinct. The points of `P + P`
are those with `w i ≤ 2 * ℓ i - 2`, so the condition of Green and Tao is stronger. The progression
`{0, 1}` in `ZMod 3` is `2`-proper but not `2`-proper in the sense of Green and Tao.

## Main definitions

* `GAP G`: a generalized arithmetic progression in `G`, not necessarily proper.
* `GAP.toFinset`, `GAP.dim`: its set of points and its number of steps.
* `GAP.Proper`: the points `origin + ∑ v, c v • v` with `c ≤ bound` are distinct.
* `gapMap`: the point `origin + ∑ i, w i • step i` of the progression with numbered steps `step i`
  and lengths `length i`, for coordinates `w i < length i`.
* `GAP.ofSteps`: the GAP with prescribed origin, numbered steps and lengths.
* `GAP.step` and `GAP.length`: the numbered steps and lengths of a GAP.
* `GAP.size`: the number `∏ v ∈ P.bound.support, (P.bound v + 1)` of coefficient vectors.
* `GAP.map` and `GAP.shift`: images of a GAP under additive homomorphisms and translations.
* `stepsHom`, `stepHom` and `symBox`: the homomorphism from `ℤ ^ d` to `G` given by the steps,
  and the symmetric box of differences of coefficient vectors.

## Main statements

* `GAP.toFinset_add`: the points of `P + Q` are the sums of a point of `P` and a point of `Q`.
* `GAP.proper_iff_card_eq_size`: a GAP `P` is proper if and only if it has `P.size` elements.
* `GAP.proper_iff_injective` and `GAP.proper_add_self_iff_injective`: properness and
  `2`-properness in terms of the numbered steps and lengths.
-/



namespace ChangFreimanRuzsa

open scoped Pointwise

noncomputable section

/-- The point `origin + ∑ i, w i • step i` of the generalized arithmetic progression with numbered
steps `step i` and lengths `length i`, for coordinates `w i < length i`. -/
def gapMap {G : Type*} [AddCommMonoid G] {d : ℕ} (origin : G) (step : Fin d → G)
    (length : Fin d → ℕ) (w : (i : Fin d) → Fin (length i)) : G := origin + ∑ i, (w i : ℕ) • step i

/-- A generalized arithmetic progression, not necessarily proper: the set of the points
`origin + ∑ v, c v • v` with `c ≤ bound`. -/
structure GAP (G : Type*) [AddCommMonoid G] where
  /-- The base point. -/
  origin : G
  /-- The bound on the coefficient of each step. -/
  bound : G →₀ ℕ

namespace GAP

variable {G : Type*} [AddCommMonoid G]

/-- The point `origin + ∑ v, c v • v`. -/
def eval (P : GAP G) (c : G →₀ ℕ) : G := P.origin + c.sum fun v n ↦ n • v

/-- The set of points of a progression. -/
def toFinset [DecidableEq G] (P : GAP G) : Finset G := (Finset.Iic P.bound).image P.eval

/-- The dimension of a progression: the number of its steps. -/
def dim (P : GAP G) : ℕ := P.bound.support.card

/-- A progression is proper if the points `origin + ∑ v, c v • v` with `c ≤ bound` are
distinct. -/
def Proper (P : GAP G) : Prop := Set.InjOn P.eval (Set.Iic P.bound)

/-- The sum of two progressions adds the origins and the bounds. -/
instance : Add (GAP G) where
  add P Q := ⟨P.origin + Q.origin, P.bound + Q.bound⟩

end GAP

/-! ## Decompositions of finitely supported functions -/

section Decomposition

variable {ι : Type*}

/-- A function `c ≤ a + b` with values in `ℕ` is the sum of functions `c₁ ≤ a` and `c₂ ≤ b`. -/
lemma exists_add_eq_of_le_add {a b c : ι →₀ ℕ} (h : c ≤ a + b) :
    ∃ c₁ ≤ a, ∃ c₂ ≤ b, c₁ + c₂ = c := by
  refine ⟨c ⊓ a, inf_le_right, c - c ⊓ a, ?_, add_tsub_cancel_of_le inf_le_left⟩
  rw [Finsupp.le_def] at h ⊢
  intro v
  grind [Finsupp.inf_apply, Finsupp.tsub_apply, Finsupp.add_apply, h v]

/-- A function below `Finsupp.single v m` is `Finsupp.single v n` for some `n`. -/
lemma eq_single_of_le_single {c : ι →₀ ℕ} {v : ι} {m : ℕ} (h : c ≤ Finsupp.single v m) :
    c = Finsupp.single v (c v) := by
  classical
  ext u
  grind [Finsupp.le_def.1 h u]

/-- The functions below `∑ i, Finsupp.single (s i) (n i)` are the functions
`∑ i, Finsupp.single (s i) (w i)` with `w ≤ n`. -/
lemma le_sum_single_iff {d : ℕ} {s : Fin d → ι} {n : Fin d → ℕ} {c : ι →₀ ℕ} :
    c ≤ ∑ i, Finsupp.single (s i) (n i) ↔
      ∃ w : Fin d → ℕ, (∀ i, w i ≤ n i) ∧ ∑ i, Finsupp.single (s i) (w i) = c := by
  constructor
  · intro h
    induction d generalizing c with
    | zero =>
      refine ⟨0, fun i ↦ i.elim0, ?_⟩
      simp_all
    | succ d ih =>
      rw [Fin.sum_univ_succ] at h
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_add_eq_of_le_add h
      obtain ⟨w, hw, rfl⟩ := ih hc₂
      refine ⟨Fin.cons (c₁ (s 0)) w, ?_, ?_⟩
      · intro i
        cases i using Fin.cases
        · simpa using Finsupp.le_def.1 hc₁ (s 0)
        · simpa using hw _
      · conv_rhs => rw [eq_single_of_le_single hc₁]
        simp [Fin.sum_univ_succ]
  · rintro ⟨w, hw, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    exact Finsupp.single_mono (hw i)

end Decomposition

/-- The points `gapMap origin step length w` are the points `origin + ∑ i, c i • step i` with
natural numbers `c i < length i`. -/
lemma mem_image_gapMap_iff {G : Type*} [DecidableEq G] [AddCommMonoid G] {d : ℕ} {origin : G}
    {step : Fin d → G} {length : Fin d → ℕ} {x : G} :
    x ∈ Finset.univ.image (gapMap origin step length) ↔
      ∃ c : Fin d → ℕ, (∀ i, c i < length i) ∧ origin + ∑ i, c i • step i = x := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, -, rfl⟩
    exact ⟨fun i ↦ w i, fun i ↦ (w i).isLt, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i ↦ ⟨c i, hc i⟩, Finset.mem_univ _, rfl⟩

instance {G : Type*} [DecidableEq G] [AddCommMonoid G] : CoeOut (GAP G) (Finset G) where
  coe P := P.toFinset

namespace GAP

variable {G : Type*} [AddCommMonoid G]

/-! ## Points and sums -/

lemma ext {P Q : GAP G} (horigin : P.origin = Q.origin) (hbound : P.bound = Q.bound) : P = Q := by
  cases P
  cases Q
  congr

@[simp] lemma origin_add (P Q : GAP G) : (P + Q).origin = P.origin + Q.origin := rfl

@[simp] lemma bound_add (P Q : GAP G) : (P + Q).bound = P.bound + Q.bound := rfl

lemma eval_eq_linearCombination (P : GAP G) (c : G →₀ ℕ) :
    P.eval c = P.origin + Finsupp.linearCombination ℕ id c := by
  rw [eval, Finsupp.linearCombination_apply]
  rfl

@[simp] lemma eval_zero (P : GAP G) : P.eval 0 = P.origin := by
  simp [eval]

lemma eval_add (P Q : GAP G) (c₁ c₂ : G →₀ ℕ) :
    (P + Q).eval (c₁ + c₂) = P.eval c₁ + Q.eval c₂ := by
  simp only [eval_eq_linearCombination, map_add, origin_add]
  exact add_add_add_comm _ _ _ _

lemma eval_sum_single (P : GAP G) {d : ℕ} (s : Fin d → G) (w : Fin d → ℕ) :
    P.eval (∑ i, Finsupp.single (s i) (w i)) = P.origin + ∑ i, w i • s i := by
  simp [eval_eq_linearCombination, map_sum]

section Carrier

variable [DecidableEq G]

lemma mem_toFinset {P : GAP G} {x : G} : x ∈ P.toFinset ↔ ∃ c ≤ P.bound, P.eval c = x := by
  simp [toFinset]

lemma eval_mem_toFinset (P : GAP G) {c : G →₀ ℕ} (hc : c ≤ P.bound) : P.eval c ∈ P.toFinset :=
  mem_toFinset.2 ⟨c, hc, rfl⟩

lemma origin_mem (P : GAP G) : P.origin ∈ P.toFinset := by
  simpa using P.eval_mem_toFinset (c := 0) zero_le

lemma nonempty (P : GAP G) : P.toFinset.Nonempty :=
  ⟨_, P.origin_mem⟩

/-- The points of `P + Q` are the sums of a point of `P` and a point of `Q`. -/
lemma toFinset_add (P Q : GAP G) : (P + Q).toFinset = P.toFinset + Q.toFinset := by
  ext x
  simp only [mem_toFinset, Finset.mem_add, bound_add]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_add_eq_of_le_add hc
    exact ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, (eval_add P Q c₁ c₂).symm⟩
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, rfl⟩
    exact ⟨c₁ + c₂, add_le_add hc₁ hc₂, eval_add P Q c₁ c₂⟩

end Carrier

lemma dim_add_le (P Q : GAP G) : (P + Q).dim ≤ P.dim + Q.dim := by
  classical
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

/-! ## Progressions with numbered steps -/

/-- The GAP with the given origin, numbered steps `step i` and lengths `length i`, whose bound is
`∑ i, Finsupp.single (step i) (length i - 1)`. Equal steps are merged, and steps of length `1` do
not contribute. -/
def ofSteps {d : ℕ} (origin : G) (step : Fin d → G) (length : Fin d → ℕ) : GAP G :=
  ⟨origin, ∑ i, Finsupp.single (step i) (length i - 1)⟩

section OfSteps

variable {d : ℕ} {origin : G} {step : Fin d → G} {length : Fin d → ℕ}

lemma toFinset_ofSteps [DecidableEq G] (hl : ∀ i, 0 < length i) :
    (ofSteps origin step length).toFinset = Finset.univ.image (gapMap origin step length) := by
  ext x
  simp only [mem_toFinset, ofSteps, le_sum_single_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fun i ↦ ⟨w i, by grind [hw i, hl i]⟩, ?_⟩
    rw [eval_sum_single]
    rfl
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨fun i ↦ w i, fun i ↦ by grind [(w i).isLt], rfl⟩, ?_⟩
    rw [eval_sum_single]
    rfl

lemma proper_ofSteps (hl : ∀ i, 0 < length i) (h : Function.Injective (gapMap origin step length)) :
    (ofSteps origin step length).Proper := by
  intro c hc c' hc' he
  obtain ⟨w, hw, rfl⟩ := le_sum_single_iff.1 (Set.mem_Iic.1 hc)
  obtain ⟨w', hw', rfl⟩ := le_sum_single_iff.1 (Set.mem_Iic.1 hc')
  rw [eval_sum_single, eval_sum_single] at he
  obtain rfl : w = w' := by
    funext i
    simpa [Fin.ext_iff] using congr_fun (@h (fun i ↦ ⟨w i, by grind [hw i, hl i]⟩)
      (fun i ↦ ⟨w' i, by grind [hw' i, hl i]⟩) he) i
  rfl

/-- A GAP with distinct numbered steps is proper if and only if its points
`origin + ∑ i, w i • step i` with `w i < length i` are distinct. -/
lemma proper_ofSteps_iff (hs : Function.Injective step) (hl : ∀ i, 0 < length i) :
    (ofSteps origin step length).Proper ↔ Function.Injective (gapMap origin step length) := by
  classical
  refine ⟨?_, proper_ofSteps hl⟩
  intro h w₁ w₂ hw
  have heq := h (le_sum_single_iff.2 ⟨fun i ↦ w₁ i, fun i ↦ by grind [(w₁ i).isLt], rfl⟩)
    (le_sum_single_iff.2 ⟨fun i ↦ w₂ i, fun i ↦ by grind [(w₂ i).isLt], rfl⟩)
    (by rwa [eval_sum_single, eval_sum_single])
  funext i
  exact Fin.ext (by simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, hs.eq_iff] using
    DFunLike.congr_fun heq (step i))

lemma dim_ofSteps_le : (ofSteps origin step length).dim ≤ d := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.image step)
    (Finsupp.support_finsetSum.trans ?_)).trans (Finset.card_image_le.trans_eq (Finset.card_fin d))
  intro v hv
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_singleton.1
    (Finsupp.support_single_subset hi)).symm⟩

/-- A GAP with `d` distinct numbered steps, all of length at least `2`, has dimension `d`. -/
lemma dim_ofSteps (hs : Function.Injective step) (hl : ∀ i, 1 < length i) :
    (ofSteps origin step length).dim = d := by
  classical
  refine (congrArg Finset.card ?_).trans ((Finset.card_image_of_injective _ hs).trans
    (Finset.card_fin d))
  ext v
  simp only [ofSteps, Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra! hv
    apply h
    apply Finset.sum_eq_zero
    intro i _
    simp [hv i]
  · rintro ⟨j, rfl⟩
    simp only [hs.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    grind [hl j]

lemma card_toFinset_ofSteps_le [DecidableEq G] (hl : ∀ i, 0 < length i) :
    (ofSteps origin step length).toFinset.card ≤ ∏ i, length i := by
  rw [toFinset_ofSteps hl]
  exact Finset.card_image_le.trans (by simp)

end OfSteps

/-- The steps of a GAP, numbered: the elements `v` with `P.bound v ≠ 0`. -/
def step (P : GAP G) (i : Fin P.dim) : G := P.bound.support.equivFin.symm i

/-- The length `P.bound v + 1` of the `i`-th step `v` of a GAP. -/
def length (P : GAP G) (i : Fin P.dim) : ℕ := P.bound (P.step i) + 1

lemma step_injective (P : GAP G) : Function.Injective P.step :=
  Subtype.val_injective.comp P.bound.support.equivFin.symm.injective

lemma step_mem_support (P : GAP G) (i : Fin P.dim) : P.step i ∈ P.bound.support :=
  (P.bound.support.equivFin.symm i).prop

lemma one_lt_length (P : GAP G) (i : Fin P.dim) : 1 < P.length i :=
  Nat.succ_lt_succ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (P.step_mem_support i)))

lemma length_pos (P : GAP G) (i : Fin P.dim) : 0 < P.length i :=
  Nat.succ_pos _

lemma bound_ofSteps_step_length (P : GAP G) (origin : G) :
    (ofSteps origin P.step P.length).bound = P.bound := by
  simp only [ofSteps, length, Nat.add_sub_cancel]
  conv_rhs => rw [← Finsupp.sum_single P.bound]
  rw [Finsupp.sum, ← Finset.sum_coe_sort (s := P.bound.support),
    ← P.bound.support.equivFin.symm.sum_comp]
  rfl

lemma ofSteps_step_length (P : GAP G) : ofSteps P.origin P.step P.length = P :=
  ext rfl (P.bound_ofSteps_step_length P.origin)

lemma toFinset_eq [DecidableEq G] (P : GAP G) :
    P.toFinset = Finset.univ.image (gapMap P.origin P.step P.length) := by
  conv_lhs => rw [← P.ofSteps_step_length]
  exact toFinset_ofSteps P.length_pos

/-- A GAP is proper if and only if its points `P.origin + ∑ i, w i • P.step i` with
`w i < P.length i` are distinct. -/
lemma proper_iff_injective (P : GAP G) :
    P.Proper ↔ Function.Injective (gapMap P.origin P.step P.length) := by
  conv_lhs => rw [← P.ofSteps_step_length]
  exact proper_ofSteps_iff P.step_injective P.length_pos

/-- An element `x` lies in a GAP `P` if and only if `x = P.origin + ∑ i, c i • P.step i` for some
natural numbers `c i < P.length i`. -/
lemma mem_toFinset_iff [DecidableEq G] (P : GAP G) {x : G} :
    x ∈ P.toFinset ↔ ∃ c : Fin P.dim → ℕ, (∀ i, c i < P.length i) ∧
      P.origin + ∑ i, c i • P.step i = x := by
  rw [P.toFinset_eq]
  exact mem_image_gapMap_iff

/-! ## The size of a progression -/

/-- The number `∏ v ∈ P.bound.support, (P.bound v + 1)` of coefficient vectors `c ≤ P.bound` of a
GAP. -/
def size (P : GAP G) : ℕ := ∏ v ∈ P.bound.support, (P.bound v + 1)

lemma size_eq_card_Iic [DecidableEq G] (P : GAP G) : P.size = (Finset.Iic P.bound).card := by
  simp [size, Finsupp.card_Iic]

lemma size_eq_prod_length (P : GAP G) : P.size = ∏ i, P.length i := by
  rw [size, ← Finset.prod_coe_sort (s := P.bound.support),
    ← P.bound.support.equivFin.symm.prod_comp]
  rfl

section Size

variable [DecidableEq G]

lemma card_le_size (P : GAP G) : P.toFinset.card ≤ P.size :=
  Finset.card_image_le.trans_eq P.size_eq_card_Iic.symm

/-- A GAP `P` is proper if and only if it has `P.size` elements. This is the definition of
properness of Chang and of Green. -/
lemma proper_iff_card_eq_size (P : GAP G) : P.Proper ↔ P.toFinset.card = P.size := by
  rw [size_eq_card_Iic, toFinset, Finset.card_image_iff, Finset.coe_Iic]
  rfl

lemma card_eq_size {P : GAP G} (h : P.Proper) : P.toFinset.card = P.size :=
  P.proper_iff_card_eq_size.1 h

/-- A GAP `P` is proper if and only if it has `∏ i, P.length i` elements. -/
lemma proper_iff_card_eq_prod_length (P : GAP G) :
    P.Proper ↔ P.toFinset.card = ∏ i, P.length i := by
  rw [proper_iff_card_eq_size, size_eq_prod_length]

lemma card_eq_prod_length (P : GAP G) (h : P.Proper) : P.toFinset.card = ∏ i, P.length i :=
  P.proper_iff_card_eq_prod_length.1 h

lemma card_le_prod_length (P : GAP G) : P.toFinset.card ≤ ∏ i, P.length i :=
  P.size_eq_prod_length ▸ P.card_le_size

end Size

lemma size_add_le (P Q : GAP G) : (P + Q).size ≤ P.size * Q.size := by
  classical
  rw [size_eq_card_Iic, size_eq_card_Iic, size_eq_card_Iic]
  refine (Finset.card_le_card ?_).trans Finset.card_add_le
  intro c hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_add_eq_of_le_add (Finset.mem_Iic.1 hc)
  exact Finset.add_mem_add (Finset.mem_Iic.2 hc₁) (Finset.mem_Iic.2 hc₂)

/-- The sum of a GAP `P` and a GAP with the same bound has at most `2 ^ P.dim` times as many
coefficient vectors as `P`. -/
lemma size_add_le_of_bound_eq {P Q : GAP G} (h : Q.bound = P.bound) :
    (P + Q).size ≤ 2 ^ P.dim * P.size := by
  classical
  rw [size, bound_add, h, Finsupp.support_add_eq_union, Finset.union_self, dim, size,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro v _
  change (P.bound v + P.bound v) + 1 ≤ 2 * (P.bound v + 1)
  omega

/-! ## Two-proper progressions -/

/-- The sum of a GAP `P` and a GAP with the same bound is the GAP with the steps of `P` and the
lengths `2 * P.length i - 1`. -/
lemma add_eq_ofSteps {P Q : GAP G} (h : Q.bound = P.bound) :
    P + Q = ofSteps (P.origin + Q.origin) P.step fun i ↦ 2 * P.length i - 1 := by
  refine ext rfl ?_
  rw [bound_add, h, ← P.bound_ofSteps_step_length 0]
  simp only [ofSteps, ← Finset.sum_add_distrib, ← Finsupp.single_add]
  congr with i
  grind [P.length_pos i]

/-- A GAP is `2`-proper if and only if the points `2 • P.origin + ∑ i, w i • P.step i` with
`w i < 2 * P.length i - 1` are distinct. -/
lemma proper_add_self_iff_injective (P : GAP G) : (P + P).Proper ↔
    Function.Injective (gapMap (P.origin + P.origin) P.step fun i ↦ 2 * P.length i - 1) := by
  rw [add_eq_ofSteps rfl]
  exact proper_ofSteps_iff P.step_injective fun i ↦ by grind [P.length_pos i]

lemma Proper.of_add_self {P : GAP G} (h : (P + P).Proper) : P.Proper := by
  intro c hc c' hc' he
  refine h (le_add_right (Set.mem_Iic.1 hc)) (le_add_right (Set.mem_Iic.1 hc')) ?_
  rw [← add_zero c, ← add_zero c', eval_add, eval_add, he]

/-! ## Images and translates -/

/-- The image of a GAP under an additive homomorphism `f`: the GAP with origin `f P.origin`, steps
`f (P.step i)` and the same lengths. -/
def map {H : Type*} [AddCommMonoid H] (f : G →+ H) (P : GAP G) : GAP H :=
  ofSteps (f P.origin) (fun i ↦ f (P.step i)) P.length

lemma toFinset_map [DecidableEq G] {H : Type*} [DecidableEq H] [AddCommMonoid H] (f : G →+ H)
    (P : GAP G) : (P.map f).toFinset = P.toFinset.image f := by
  rw [map, toFinset_ofSteps P.length_pos, P.toFinset_eq, Finset.image_image]
  congr with w
  simp [gapMap, map_sum]

lemma dim_map_le {H : Type*} [AddCommMonoid H] (f : G →+ H) (P : GAP G) :
    (P.map f).dim ≤ P.dim :=
  dim_ofSteps_le

lemma card_map_le [DecidableEq G] {H : Type*} [DecidableEq H] [AddCommMonoid H] (f : G →+ H)
    (P : GAP G) : (P.map f).toFinset.card ≤ P.toFinset.card := by
  rw [toFinset_map]
  exact Finset.card_image_le

/-- Translate a GAP by a constant. -/
def shift (P : GAP G) (c : G) : GAP G := ⟨P.origin + c, P.bound⟩

lemma toFinset_shift [DecidableEq G] (P : GAP G) (c : G) :
    (P.shift c).toFinset = P.toFinset.image (· + c) := by
  rw [toFinset, toFinset, Finset.image_image]
  congr 1
  funext x
  simp [shift, eval, add_right_comm]

@[simp] lemma dim_shift (P : GAP G) (c : G) : (P.shift c).dim = P.dim := rfl

end GAP

/-! ## The step homomorphism and the symmetric coefficient box

Both are defined for a GAP in an abelian group, where coefficients may be taken in `ℤ`.
-/

section Steps

variable {G : Type*} [AddCommGroup G]

/-- The homomorphism `(Fin d → ℤ) →+ G` attached to a family of steps: the integer linear
combination `Fintype.linearCombination ℤ step`. -/
def stepsHom {d : ℕ} (step : Fin d → G) : (Fin d → ℤ) →+ G :=
  (Fintype.linearCombination ℤ step).toAddMonoidHom

lemma stepsHom_apply {d : ℕ} (step : Fin d → G) (v : Fin d → ℤ) :
    stepsHom step v = ∑ i, v i • step i :=
  Fintype.linearCombination_apply ℤ step v

/-- On nonnegative coefficients the step homomorphism agrees with the `ℕ`-linear combination. -/
lemma stepsHom_natCast {d : ℕ} (step : Fin d → G) (w : (i : Fin d) → ℕ) :
    stepsHom step (fun i ↦ (w i : ℤ)) = ∑ i, w i • step i := by
  simp [stepsHom_apply]

end Steps

variable {G : Type*} [AddCommGroup G]

/-- The homomorphism `(Fin P.dim → ℤ) →+ G` given by the steps of a GAP. -/
def stepHom (P : GAP G) : (Fin P.dim → ℤ) →+ G := stepsHom P.step

/-- The symmetric box of differences of coefficient vectors of a GAP. -/
def symBox (P : GAP G) : Finset (Fin P.dim → ℤ) :=
  Finset.Icc (fun i ↦ -((P.length i : ℤ) - 1)) fun i ↦ (P.length i : ℤ) - 1

lemma mem_symBox {P : GAP G} {v : Fin P.dim → ℤ} :
    v ∈ symBox P ↔ ∀ i, |v i| < P.length i := by
  simp only [symBox, Finset.mem_Icc, Pi.le_def, abs_lt, ← forall_and]
  apply forall_congr'
  intro i
  grind

end

end ChangFreimanRuzsa
end

/- Source module: SumOfSetsInSeveralDimensions.AffineDim -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/








/-!
# Affine dimension of a finite set

The affine dimension of a finite set `S ⊆ ℝ^D` is the dimension of the direction of its affine
span. The direction of the affine span of `S` is the vector span of `S`, the subspace spanned by
the differences of the points of `S`.

## Main definitions

* `Finset.affineDim S`: the affine dimension of `S`.

## Main statements

* `Finset.affineDim_eq_finrank_vectorSpan`: `S.affineDim` is the dimension of `vectorSpan ℝ S`.
* `Finset.affineDim_eq_finrank_span_sub`: `S.affineDim` is the dimension of the span of `S - S`.
* `Finset.affineDim_mono`: the affine dimension is monotone.
* `Finset.affineDim_vadd_finset`, `Finset.affineDim_image_add_left`,
  `Finset.affineDim_image_add_right`, `Finset.affineDim_image_sub`: it is invariant under
  translation.
* `Finset.affineDim_add_one_le_card`: a nonempty set of affine dimension `d` has at least `d + 1`
  points.
-/



namespace Finset

open scoped Pointwise

variable {D : ℕ}

/-- The affine dimension of a finite set `S ⊆ ℝ^D`: the dimension of the direction of the affine
span of `S`. -/
noncomputable def affineDim (S : Finset (Fin D → ℝ)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ (S : Set (Fin D → ℝ))).direction

/-- The affine dimension of `S` is the dimension of the vector span of `S`. -/
lemma affineDim_eq_finrank_vectorSpan (S : Finset (Fin D → ℝ)) :
    S.affineDim = Module.finrank ℝ (vectorSpan ℝ (S : Set (Fin D → ℝ))) := by
  rw [affineDim, direction_affineSpan]

/-- The affine dimension of `S` is the dimension of the span of `S - S`. -/
lemma affineDim_eq_finrank_span_sub (S : Finset (Fin D → ℝ)) :
    S.affineDim = Module.finrank ℝ (Submodule.span ℝ (↑S - ↑S : Set (Fin D → ℝ))) := by
  rw [affineDim_eq_finrank_vectorSpan, vectorSpan_def]
  rfl

/-- Affine dimension is monotone under inclusion of finite sets. -/
lemma affineDim_mono {S T : Finset (Fin D → ℝ)}
    (hST : S ⊆ T) : S.affineDim ≤ T.affineDim := by
  unfold affineDim
  apply Submodule.finrank_mono
  apply AffineSubspace.direction_le
  apply affineSpan_mono
  simpa using hST

/-- The affine dimension of a subset of `ℝ^D` is at most `D`. -/
lemma affineDim_le (S : Finset (Fin D → ℝ)) : S.affineDim ≤ D :=
  (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)

@[simp]
lemma affineDim_empty : (∅ : Finset (Fin D → ℝ)).affineDim = 0 := by
  simp [affineDim_eq_finrank_vectorSpan]

@[simp]
lemma affineDim_singleton (x : Fin D → ℝ) : ({x} : Finset (Fin D → ℝ)).affineDim = 0 := by
  simp [affineDim_eq_finrank_vectorSpan]

/-- The affine dimension is invariant under translation. -/
@[simp]
lemma affineDim_vadd_finset (c : Fin D → ℝ) (S : Finset (Fin D → ℝ)) :
    (c +ᵥ S).affineDim = S.affineDim := by
  rw [affineDim_eq_finrank_vectorSpan, coe_vadd_finset, vectorSpan_vadd,
    affineDim_eq_finrank_vectorSpan]

/-- The affine dimension of `c + S` is that of `S`. -/
lemma affineDim_image_add_left (c : Fin D → ℝ) (S : Finset (Fin D → ℝ)) :
    (S.image (c + ·)).affineDim = S.affineDim :=
  affineDim_vadd_finset c S

/-- The affine dimension of `S + c` is that of `S`. -/
lemma affineDim_image_add_right (c : Fin D → ℝ) (S : Finset (Fin D → ℝ)) :
    (S.image (· + c)).affineDim = S.affineDim := by
  simp only [add_comm _ c, affineDim_image_add_left]

/-- The affine dimension of `S - c` is that of `S`. -/
lemma affineDim_image_sub (S : Finset (Fin D → ℝ)) (c : Fin D → ℝ) :
    (S.image fun x ↦ x - c).affineDim = S.affineDim := by
  simp only [sub_eq_add_neg, affineDim_image_add_right]

/-- A nonempty finite set of affine dimension `d` contains at least `d + 1` points. -/
lemma affineDim_add_one_le_card {S : Finset (Fin D → ℝ)} (hS : S.Nonempty) :
    S.affineDim + 1 ≤ #S := by
  have : Nonempty (S : Set (Fin D → ℝ)) := hS.to_set.to_subtype
  have h := finrank_vectorSpan_range_add_one_le ℝ ((↑) : ↥(S : Set (Fin D → ℝ)) → Fin D → ℝ)
  rw [Subtype.range_coe, ← affineDim_eq_finrank_vectorSpan] at h
  simpa using h

/-- The affine dimension of a finite set is at most its number of points. -/
lemma affineDim_le_card (S : Finset (Fin D → ℝ)) : S.affineDim ≤ #S := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp
  · grind [affineDim_add_one_le_card hS]

end Finset
end

/- Source module: SumOfSetsInSeveralDimensions.FreimanDimension -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/





/-!
# The Freiman dimension

The Freiman dimension of a finite subset `X` of an abelian group is the largest `d ≤ |X|` such that
`X` is Freiman isomorphic of order `2` to a subset of `ℚ^d` that is not contained in a proper
affine subspace. The affine dimension of the image is the `Finset.affineDim` of its inclusion in
`ℝ^d`.

## Main definitions

* `rationalVectorToReal`: the coordinatewise inclusion of `ℚ^d` into `ℝ^d`.
* `freimanModelDim X d`: `X` is Freiman isomorphic to a subset of `ℚ^d` of affine dimension `d`.
* `freimanDim X`: the Freiman dimension of `X`.

## Main statements

* `le_freimanDim_of_model`: if `d ≤ |X|` and `freimanModelDim X d`, then `d ≤ freimanDim X`.
-/



namespace SumOfSetsInSeveralDimensions

open Finset

/-- The coordinatewise inclusion of rational vectors into real vectors. -/
def rationalVectorToReal {d : ℕ} (v : Fin d → ℚ) : Fin d → ℝ := fun i ↦ (v i : ℝ)

/-- The set `X` has a Freiman model of dimension `d`: there is a Freiman isomorphism of order `2`
from `X` onto a subset of `ℚ^d` of affine dimension `d`. -/
def freimanModelDim {G : Type*} [DecidableEq G] [AddCommMonoid G] (X : Finset G) (d : ℕ) : Prop :=
  ∃ f : G → (Fin d → ℚ), IsAddFreimanIso 2 (X : Set G) (X.image f : Set (Fin d → ℚ)) f ∧
    ((X.image f).image rationalVectorToReal).affineDim = d

/-- The Freiman dimension of `X`: the largest `d ≤ |X|` such that `X` has a Freiman model of
dimension `d`. -/
noncomputable def freimanDim {G : Type*} [DecidableEq G] [AddCommMonoid G] (X : Finset G) : ℕ := by
  classical
  exact Nat.findGreatest (freimanModelDim X) #X

/-- A Freiman model of `X` of dimension `d ≤ |X|` shows that `d ≤ freimanDim X`. -/
lemma le_freimanDim_of_model {G : Type*} [DecidableEq G] [AddCommMonoid G] {X : Finset G} {d : ℕ}
    (hd : d ≤ #X) (hmodel : freimanModelDim X d) : d ≤ freimanDim X := by
  classical
  exact Nat.le_findGreatest hd hmodel

end SumOfSetsInSeveralDimensions
end

/- Source module: APAP.Mathlib.Algebra.Module.AddChar -/
section
namespace AddChar
variable {R M N : Type*} [CommMonoid M] [Semiring R] [AddCommMonoid N] [Module R N]

/-- Interpret a character of the `R`-module `N` as a homomorphism from `N` to character of `R`,
via precomposition by scalar multiplication. -/
@[simps]
def toAddMonoidHomAddChar (γ : AddChar N M) : N →+ AddChar R M where
  toFun x := {
    toFun r := γ (r • x)
    map_zero_eq_one' := by simp
    map_add_eq_mul' r s := by simp [add_smul, map_add_eq_mul]
  }
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [map_add_eq_mul, smul_add]

end AddChar
end

/- Source module: APAP.Mathlib.Data.ZMod.Basic -/
section
namespace ZMod
variable {M : Type*} {q : ℕ}

-- FIXME: The LHS has type `Fin (q + 1)`. See
@[simp↓] lemma val_mk (n : ℕ) (hn) : val (n := q + 1) (⟨n, hn⟩ : ZMod (q + 1)) = n := rfl

-- FIXME: The LHS has type `Fin (q + 1)`. See
@[simp] lemma mk_eq_natCast (n : ℕ) (hn) : ⟨n, hn⟩ = (n : ZMod (q + 1)) :=
  (Fin.natCast_eq_mk _).symm

end ZMod
end

/- Source module: APAP.Mathlib.Algebra.Module.ZMod -/
section
namespace AddChar
variable {R M : Type*} [Semiring R] {q : ℕ} [AddCommMonoid M] [Module (ZMod q) M] {γ : AddChar M R}
  {r : ZMod q} {x : M}

variable (γ r x) in
lemma map_zmod_smul [NeZero q] : γ (r • x) = γ x ^ r.val := by
  obtain _ | q := q
  · simp_all
  obtain ⟨n, hn⟩ := r
  simp [Nat.cast_smul_eq_nsmul, map_nsmul_eq_pow]

end AddChar
end

/- Source module: APAP.Mathlib.LinearAlgebra.Dimension.Finrank -/
section
noncomputable def Submodule.finrank {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Submodule R M) : ℕ := Module.finrank R s
end

/- Source module: APAP.Mathlib.LinearAlgebra.FiniteDimensional.Lemmas -/
section
open scoped Finset

variable {K V ι : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {s : Finset ι} {f : ι → V →ₗ[K] K}

namespace Module

lemma codim_iInf_ker_le_fintypeCard [Fintype ι] :
    finrank K V - (⨅ i, (f i).ker).finrank ≤ Fintype.card ι := by
  let F : V →ₗ[K] (ι → K) := {
    toFun x i := f i x
    map_add' x y := by ext i; simp
    map_smul' c x := by ext i; simp
  }
  have hker : F.ker = ⨅ i, (f i).ker := by ext x; simp [F, funext_iff]
  grw [← hker, ← F.finrank_range_add_finrank_ker, Submodule.finrank_le]
  simp [Submodule.finrank]

lemma codim_biInf_ker_le_finsetCard : finrank K V - (⨅ i ∈ s, (f i).ker).finrank ≤ #s := by
  simpa [iInf_subtype] using codim_iInf_ker_le_fintypeCard (ι := s) (f := fun i ↦ f i)

end Module
end

/- Source module: APAP.Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality -/
section
open scoped Finset BigOperators

namespace AddChar
variable {ι G : Type*} {q : ℕ} [AddCommGroup G]

section
variable {Δ : Set (AddChar G ℂ)} {ψ : AddChar G ℂ} {x : G}

lemma map_eq_one_of_mem_closure (hψ : ψ ∈ AddSubgroup.closure Δ) (hx : ∀ γ ∈ Δ, γ x = 1) :
    ψ x = 1 := (doubleDualEmb x).toAddMonoidHom.ker.closure_le.2 (hx · <| by simpa using ·) hψ

variable [Finite G]

@[simp] lemma map_doubleDualEquiv_symm (χ : AddChar (AddChar G ℂ) ℂ) (ψ : AddChar G ℂ) :
    ψ (doubleDualEquiv.symm χ) = χ ψ :=
  congr($(doubleDualEmb_doubleDualEquiv_symm_apply χ) ψ)

lemma mem_closure_iff : ψ ∈ AddSubgroup.closure Δ ↔ ∀ x, (∀ γ ∈ Δ, γ x = 1) → ψ x = 1 where
  mp hψ x hx := map_eq_one_of_mem_closure hψ hx
  mpr hψ := by
    contrapose! hψ
    let H : AddSubgroup (AddChar G ℂ) := AddSubgroup.closure Δ
    have hquot : QuotientAddGroup.mk ψ ≠ (0 : AddChar G ℂ ⧸ H) := fun h ↦ hψ <| by simpa using h
    obtain ⟨χ, hχ⟩ := exists_apply_ne_zero.2 hquot
    let χ' : AddChar (AddChar G ℂ) ℂ := χ.compAddMonoidHom (QuotientAddGroup.mk' H)
    refine ⟨doubleDualEquiv.symm χ', fun γ hγ ↦ ?_, by simpa [χ'] using hχ⟩
    have hγH : γ ∈ H := AddSubgroup.subset_closure hγ
    simp [χ', (QuotientAddGroup.eq_zero_iff _).2 hγH]

variable {V : AddSubgroup G} [Fintype V]

omit [Finite G] in
lemma expect_iInf_ker_eq_one_of_mem_closure (hV : V = ⨅ γ ∈ Δ, γ.toAddMonoidHom.ker)
    (hψ : ψ ∈ AddSubgroup.closure Δ) : 𝔼 x ∈ Set.toFinset V, ψ x = 1 := by
  have hψV x (hx : x ∈ V) : ψ x = 1 := map_eq_one_of_mem_closure hψ (by simpa [hV] using hx)
  calc
    𝔼 x ∈ Set.toFinset V, ψ x = 𝔼 _x ∈ Set.toFinset V, (1 : ℂ) :=
      Finset.expect_congr rfl fun x hx ↦ hψV x (by simpa using hx)
    _ = 1 := Finset.expect_const ⟨0, by simp⟩ _

lemma expect_iInf_ker_eq_zero_of_not_mem_closure (hV : V = ⨅ γ ∈ Δ, γ.toAddMonoidHom.ker)
    (hψ : ψ ∉ AddSubgroup.closure Δ) : 𝔼 x ∈ Set.toFinset V, ψ x = 0 := by
  obtain ⟨x, hxΔ, hxψ⟩ : ∃ x, (∀ γ ∈ Δ, γ x = 1) ∧ ψ x ≠ 1 := by
    simpa [AddChar.mem_closure_iff] using hψ
  let ψV : AddChar V ℂ := ψ.compAddMonoidHom V.subtype
  calc
    𝔼 x ∈ Set.toFinset V, ψ x
      = (∑ x ∈ Set.toFinset V, ψ x) / #(Set.toFinset V) := by rw [Finset.expect_eq_sum_div_card]
    _ = (∑ x, ψV x) / Fintype.card V := by
      have hsum : ∑ x ∈ Set.toFinset (V : Set G), ψ x = ∑ x : V, ψ x :=
        Finset.sum_subtype (Set.toFinset (V : Set G)) (by intro x; simp) fun x ↦ ψ x
      simp [hsum, ψV]
    _ = 0 := by
      simp only [div_eq_zero_iff, sum_eq_zero_iff_ne_zero, ne_eq, Nat.cast_eq_zero,
        Fintype.card_ne_zero, or_false]
      intro hzero
      apply hxψ
      simpa [ψV] using DFunLike.congr_fun hzero ⟨x, by simpa [hV] using hxΔ⟩

end

variable [Module (ZMod q) G] {γ : AddChar G ℂ} {r : ZMod q} {x : G}

variable (q γ) in
/-- Characters of a `q`-group `G` are (noncanonically) the same as `ZMod q`-linear forms on `G`. -/
@[simps! -isSimp]
noncomputable def toZModLinearMap [NeZero q] : G →ₗ[ZMod q] ZMod q :=
  (zmodAddEquiv.symm.toAddMonoidHom.comp <| γ.toAddMonoidHomAddChar).toZModLinearMap q

@[simp]
lemma toZModLinearMap_eq_zero [Fact <| 1 < q] : toZModLinearMap q γ x = 0 ↔ γ x = 1 := by
  simp +contextual only [toZModLinearMap_apply, EmbeddingLike.map_eq_zero_iff, DFunLike.ext_iff,
    toAddMonoidHomAddChar_apply_apply, map_zmod_smul, zero_apply, iff_iff_implies_and_implies,
    one_pow, implies_true, and_true]
  rintro h
  simpa [ZMod.val_one] using h 1

@[simp]
lemma ker_toZModLinearMap [Fact <| 1 < q] :
    (toZModLinearMap q γ).ker = γ.toAddMonoidHom.ker.toZModSubmodule q := by ext; simp

variable [Fact q.Prime] [FiniteDimensional (ZMod q) G] {γ : ι → AddChar G ℂ}
  {s : Finset ι}

lemma codim_iInf_ker_le_fintypeCard [Fintype ι] :
    Module.finrank (ZMod q) G - (⨅ i, (γ i).toAddMonoidHom.ker.toZModSubmodule q).finrank
      ≤ Fintype.card ι := by
  simpa using Module.codim_iInf_ker_le_fintypeCard (f := fun i ↦ (γ i).toZModLinearMap q)

lemma codim_iInf_ker_le_finsetCard :
    Module.finrank (ZMod q) G - ((⨅ i ∈ s, (γ i).toAddMonoidHom.ker).toZModSubmodule q).finrank
      ≤ #s := by
  simpa [iInf_subtype] using codim_iInf_ker_le_fintypeCard (ι := s) (γ := fun i ↦ γ i)

end AddChar
end

/- Source module: APAP.Prereqs.Convolution.Discrete.Defs -/
section
/-!
# Convolution

This file defines several versions of the discrete convolution of functions.

## Main declarations

* `ddconv`: Discrete convolution of two functions
* `dddconv`: Discrete difference convolution of two functions
* `iterConv`: Iterated convolution of a function

## Notation

* `f ∗ᵈ g`: Convolution
* `f ○ᵈ g`: Difference convolution
* `f ∗ᵈ^ n`: Iterated convolution

## Notes

Some lemmas could technically be generalised to a non-commutative semiring domain. Doesn't seem very
useful given that the codomain in applications is either `ℝ`, `ℝ≥0` or `ℂ`.

Similarly we could drop the commutativity assumption on the domain, but this is unneeded at this
point in time.

## TODO

Multiplicativise? Probably ugly and not very useful.
-/



open Finset Fintype Function
open scoped ComplexConjugate NNReal Pointwise translate

variable {G H R S : Type*} [DecidableEq G] [AddCommGroup G]

/-! ### Trivial character -/

section CommSemiring
variable [CommSemiring R]

/-- The trivial character. -/
def trivChar : G → R := fun a ↦ if a = 0 then 1 else 0

@[simp] lemma trivChar_apply (a : G) : (trivChar a : R) = if a = 0 then 1 else 0 := rfl

variable [StarRing R]

@[simp] lemma conj_trivChar : conj (trivChar : G → R) = trivChar := by ext; simp
@[simp] lemma conjneg_trivChar : conjneg (trivChar : G → R) = trivChar := by ext; simp

@[simp] lemma isSelfAdjoint_trivChar : IsSelfAdjoint (trivChar : G → R) := conj_trivChar

end CommSemiring

variable [Fintype G]

/-! ### Convolution -/

section CommSemiring
variable [CommSemiring R] {f g : G → R}

/-- Convolution -/
def ddconv (f g : G → R) : G → R := fun a ↦ ∑ x : G × G with x.1 + x.2 = a , f x.1 * g x.2

infixl:71 " ∗ᵈ " => ddconv

lemma ddconv_apply (f g : G → R) (a : G) :
    (f ∗ᵈ g) a = ∑ x : G × G with x.1 + x.2 = a, f x.1 * g x.2 := rfl

@[simp] lemma ddconv_zero (f : G → R) : f ∗ᵈ 0 = 0 := by ext; simp [ddconv_apply]
@[simp] lemma zero_ddconv (f : G → R) : 0 ∗ᵈ f = 0 := by ext; simp [ddconv_apply]

lemma ddconv_add (f g h : G → R) : f ∗ᵈ (g + h) = f ∗ᵈ g + f ∗ᵈ h := by
  ext; simp [ddconv_apply, mul_add, sum_add_distrib]

lemma add_ddconv (f g h : G → R) : (f + g) ∗ᵈ h = f ∗ᵈ h + g ∗ᵈ h := by
  ext; simp [ddconv_apply, add_mul, sum_add_distrib]

lemma smul_ddconv [DistribSMul H R] [IsScalarTower H R R] (c : H) (f g : G → R) :
    c • f ∗ᵈ g = c • (f ∗ᵈ g) := by ext a; simp [ddconv_apply, smul_sum, smul_mul_assoc]

lemma ddconv_smul [DistribSMul H R] [SMulCommClass H R R] (c : H) (f g : G → R) :
    f ∗ᵈ c • g = c • (f ∗ᵈ g) := by ext a; simp [ddconv_apply, smul_sum, mul_smul_comm]

alias smul_ddconv_assoc := smul_ddconv
alias smul_ddconv_left_comm := ddconv_smul

@[simp] lemma translate_ddconv (a : G) (f g : G → R) : τ a f ∗ᵈ g = τ a (f ∗ᵈ g) :=
  funext fun b ↦ sum_equiv ((Equiv.subRight a).prodCongr <| Equiv.refl _)
    (by simp [sub_add_eq_add_sub]) (by simp)

@[simp] lemma ddconv_translate (a : G) (f g : G → R) : f ∗ᵈ τ a g = τ a (f ∗ᵈ g) :=
  funext fun b ↦ sum_equiv ((Equiv.refl _).prodCongr <| Equiv.subRight a)
    (by simp [← add_sub_assoc]) (by simp)

lemma ddconv_comm (f g : G → R) : f ∗ᵈ g = g ∗ᵈ f :=
  funext fun a ↦ sum_equiv (Equiv.prodComm _ _) (by simp [add_comm]) <| by simp [mul_comm]

lemma mul_smul_ddconv_comm [Monoid H] [DistribMulAction H R] [IsScalarTower H R R]
    [SMulCommClass H R R] (c d : H) (f g : G → R) : (c * d) • (f ∗ᵈ g) = c • f ∗ᵈ d • g := by
  rw [smul_ddconv, ddconv_smul, mul_smul]

lemma ddconv_assoc (f g h : G → R) : f ∗ᵈ g ∗ᵈ h = f ∗ᵈ (g ∗ᵈ h) := by
  ext a
  simp only [sum_mul, mul_sum, ddconv_apply, Finset.sum_sigma']
  apply sum_nbij' (fun ⟨(_b, c), (d, e)⟩ ↦ ⟨(d, e + c), (e, c)⟩)
    (fun ⟨(b, _c), (d, e)⟩ ↦ ⟨(b + d, e), (b, d)⟩) <;> aesop (add simp [add_assoc, mul_assoc])

lemma ddconv_right_comm (f g h : G → R) : f ∗ᵈ g ∗ᵈ h = f ∗ᵈ h ∗ᵈ g := by
  rw [ddconv_assoc, ddconv_assoc, ddconv_comm g]

lemma ddconv_left_comm (f g h : G → R) : f ∗ᵈ (g ∗ᵈ h) = g ∗ᵈ (f ∗ᵈ h) := by
  rw [← ddconv_assoc, ← ddconv_assoc, ddconv_comm g]

lemma ddconv_rotate (f g h : G → R) : f ∗ᵈ g ∗ᵈ h = g ∗ᵈ h ∗ᵈ f := by rw [ddconv_assoc, ddconv_comm]
lemma ddconv_rotate' (f g h : G → R) : f ∗ᵈ (g ∗ᵈ h) = g ∗ᵈ (h ∗ᵈ f) := by
  rw [ddconv_comm, ← ddconv_assoc]

lemma ddconv_ddconv_ddconv_comm (f g h i : G → R) : f ∗ᵈ g ∗ᵈ (h ∗ᵈ i) = f ∗ᵈ h ∗ᵈ (g ∗ᵈ i) := by
  rw [ddconv_assoc, ddconv_assoc, ddconv_left_comm g]

lemma map_ddconv [CommSemiring S] (m : R →+* S) (f g : G → R) (a : G) :
    m ((f ∗ᵈ g) a) = (m ∘ f ∗ᵈ m ∘ g) a := by simp [ddconv_apply, map_sum, map_mul]

lemma comp_ddconv [CommSemiring S] (m : R →+* S) (f g : G → R) : m ∘ (f ∗ᵈ g) = m ∘ f ∗ᵈ m ∘ g :=
  funext <| map_ddconv _ _ _

lemma ddconv_eq_sum_sub (f g : G → R) (a : G) : (f ∗ᵈ g) a = ∑ t, f (a - t) * g t := by
  rw [ddconv_apply]; apply sum_nbij' Prod.snd (fun b ↦ (a - b, b)) <;> aesop

lemma ddconv_eq_sum_add (f g : G → R) (a : G) : (f ∗ᵈ g) a = ∑ t, f (a + t) * g (-t) :=
  (ddconv_eq_sum_sub _ _ _).trans <| Fintype.sum_equiv (Equiv.neg _) _ _ fun t ↦ by
    simp only [sub_eq_add_neg, Equiv.neg_apply, neg_neg]

lemma ddconv_eq_sum_sub' (f g : G → R) (a : G) : (f ∗ᵈ g) a = ∑ t, f t * g (a - t) := by
  rw [ddconv_comm, ddconv_eq_sum_sub]; simp_rw [mul_comm]

lemma ddconv_eq_sum_add' (f g : G → R) (a : G) : (f ∗ᵈ g) a = ∑ t, f (-t) * g (a + t) := by
  rw [ddconv_comm, ddconv_eq_sum_add]; simp_rw [mul_comm]

lemma ddconv_apply_add (f g : G → R) (a b : G) : (f ∗ᵈ g) (a + b) = ∑ t, f (a + t) * g (b - t) :=
  (ddconv_eq_sum_sub _ _ _).trans <| Fintype.sum_equiv (Equiv.subLeft b) _ _ fun t ↦ by
    simp [add_sub_assoc]

lemma sum_ddconv_mul (f g h : G → R) : ∑ a, (f ∗ᵈ g) a * h a = ∑ a, ∑ b, f a * g b * h (a + b) := by
  simp_rw [ddconv_eq_sum_sub', sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ by simp

lemma sum_ddconv (f g : G → R) : ∑ a, (f ∗ᵈ g) a = (∑ a, f a) * ∑ a, g a := by
  simpa only [Fintype.sum_mul_sum, Pi.one_apply, mul_one] using sum_ddconv_mul f g 1

@[simp] lemma ddconv_const (f : G → R) (b : R) : f ∗ᵈ const _ b = const _ ((∑ x, f x) * b) := by
  ext; simp [ddconv_eq_sum_sub', sum_mul]

@[simp] lemma const_ddconv (b : R) (f : G → R) : const _ b ∗ᵈ f = const _ (b * ∑ x, f x) := by
  ext; simp [ddconv_eq_sum_sub, mul_sum]

@[simp] lemma ddconv_trivChar (f : G → R) : f ∗ᵈ trivChar = f := by ext a; simp [ddconv_eq_sum_sub]
@[simp] lemma trivChar_ddconv (f : G → R) : trivChar ∗ᵈ f = f := by
  rw [ddconv_comm, ddconv_trivChar]

lemma support_ddconv_subset (f g : G → R) : support (f ∗ᵈ g) ⊆ support f + support g := by
  rintro a ha
  obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero ha
  exact ⟨_, left_ne_zero_of_mul h, _, right_ne_zero_of_mul h, (mem_filter.1 hx).2⟩

/-! ### Difference convolution -/

variable [StarRing R]

/-- Difference convolution -/
def dddconv (f g : G → R) : G → R := fun a ↦ ∑ x : G × G with x.1 - x.2 = a, f x.1 * conj g x.2

infixl:71 " ○ᵈ " => dddconv

lemma dddconv_apply (f g : G → R) (a : G) :
    (f ○ᵈ g) a = ∑ x : G × G with x.1 - x.2 = a , f x.1 * conj g x.2 := rfl

@[simp] lemma dddconv_zero (f : G → R) : f ○ᵈ 0 = 0 := by ext; simp [dddconv_apply]
@[simp] lemma zero_dddconv (f : G → R) : 0 ○ᵈ f = 0 := by ext; simp [dddconv_apply]
@[simp] lemma dddconv_fun_zero (f : G → R) : f ○ᵈ (fun _ ↦ 0) = 0 := by ext; simp [dddconv_apply]
@[simp] lemma fun_zero_dddconv (f : G → R) : (fun _ ↦ 0) ○ᵈ f = 0 := by ext; simp [dddconv_apply]

lemma dddconv_add (f g h : G → R) : f ○ᵈ (g + h) = f ○ᵈ g + f ○ᵈ h := by
  ext; simp [dddconv_apply, mul_add, sum_add_distrib]

lemma add_dddconv (f g h : G → R) : (f + g) ○ᵈ h = f ○ᵈ h + g ○ᵈ h := by
  ext; simp [dddconv_apply, add_mul, sum_add_distrib]

lemma smul_dddconv [DistribSMul H R] [IsScalarTower H R R] (c : H) (f g : G → R) :
    c • f ○ᵈ g = c • (f ○ᵈ g) := by ext; simp [dddconv_apply, smul_sum, smul_mul_assoc]

lemma dddconv_smul [Star H] [DistribSMul H R] [SMulCommClass H R R] [StarModule H R] (c : H)
    (f g : G → R) : f ○ᵈ c • g = star c • (f ○ᵈ g) := by
  ext; simp [dddconv_apply, smul_sum, mul_smul_comm, starRingEnd_apply, star_smul]

@[simp] lemma translate_dddconv (a : G) (f g : G → R) : τ a f ○ᵈ g = τ a (f ○ᵈ g) :=
  funext fun b ↦ sum_equiv ((Equiv.subRight a).prodCongr <| Equiv.refl _)
    (by simp [sub_right_comm _ a]) (by simp)

@[simp] lemma dddconv_translate (a : G) (f g : G → R) : f ○ᵈ τ a g = τ (-a) (f ○ᵈ g) :=
  funext fun b ↦ sum_equiv ((Equiv.refl _).prodCongr <| Equiv.subRight a)
    (by simp [sub_sub_eq_add_sub, ← sub_add_eq_add_sub]) (by simp)

@[simp] lemma ddconv_conjneg (f g : G → R) : f ∗ᵈ conjneg g = f ○ᵈ g :=
  funext fun a ↦ sum_equiv ((Equiv.refl _).prodCongr <| Equiv.neg _) (by simp) (by simp)

@[simp] lemma dddconv_conjneg (f g : G → R) : f ○ᵈ conjneg g = f ∗ᵈ g := by
  rw [← ddconv_conjneg, conjneg_conjneg]

@[simp]
lemma conj_ddconv_apply (f g : G → R) (a : G) : conj ((f ∗ᵈ g) a) = (conj f ∗ᵈ conj g) a := by
  simp only [Pi.conj_apply, ddconv_apply, map_sum, map_mul]

@[simp]
lemma conj_dddconv_apply (f g : G → R) (a : G) : conj ((f ○ᵈ g) a) = (conj f ○ᵈ conj g) a := by
  simp_rw [← ddconv_conjneg, conj_ddconv_apply, conjneg_conj]

@[simp] lemma conj_ddconv (f g : G → R) : conj (f ∗ᵈ g) = conj f ∗ᵈ conj g :=
  funext <| conj_ddconv_apply _ _

@[simp] lemma conj_dddconv (f g : G → R) : conj (f ○ᵈ g) = conj f ○ᵈ conj g :=
  funext <| conj_dddconv_apply _ _

lemma IsSelfAdjoint.ddconv (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) : IsSelfAdjoint (f ∗ᵈ g) :=
  (conj_ddconv _ _).trans <| congr_arg₂ _ hf hg

lemma IsSelfAdjoint.dddconv (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) :
    IsSelfAdjoint (f ○ᵈ g) := (conj_dddconv _ _).trans <| congr_arg₂ _ hf hg

@[simp] lemma conjneg_ddconv (f g : G → R) : conjneg (f ∗ᵈ g) = conjneg f ∗ᵈ conjneg g := by
  funext a
  simp only [ddconv_apply, conjneg_apply, map_sum, map_mul]
  exact sum_equiv (Equiv.neg _) (by simp [← neg_eq_iff_eq_neg, add_comm]) (by simp)

@[simp] lemma conjneg_dddconv (f g : G → R) : conjneg (f ○ᵈ g) = g ○ᵈ f := by
  simp_rw [← ddconv_conjneg, conjneg_ddconv, conjneg_conjneg, ddconv_comm]
alias smul_dddconv_assoc := smul_dddconv
alias smul_dddconv_left_comm := dddconv_smul

lemma dddconv_right_comm (f g h : G → R) : f ○ᵈ g ○ᵈ h = f ○ᵈ h ○ᵈ g := by
  simp_rw [← ddconv_conjneg, ddconv_right_comm]

lemma ddconv_dddconv_assoc (f g h : G → R) : f ∗ᵈ g ○ᵈ h = f ∗ᵈ (g ○ᵈ h) := by
  simp_rw [← ddconv_conjneg, ddconv_assoc]

lemma ddconv_dddconv_left_comm (f g h : G → R) : f ∗ᵈ (g ○ᵈ h) = g ∗ᵈ (f ○ᵈ h) := by
  simp_rw [← ddconv_conjneg, ddconv_left_comm]

lemma ddconv_dddconv_right_comm (f g h : G → R) : f ∗ᵈ g ○ᵈ h = f ○ᵈ h ∗ᵈ g := by
  simp_rw [← ddconv_conjneg, ddconv_right_comm]

lemma ddconv_dddconv_ddconv_comm (f g h i : G → R) : f ∗ᵈ g ○ᵈ (h ∗ᵈ i) = f ○ᵈ h ∗ᵈ (g ○ᵈ i) := by
  simp_rw [← ddconv_conjneg, conjneg_ddconv, ddconv_ddconv_ddconv_comm]

lemma dddconv_ddconv_dddconv_comm (f g h i : G → R) : f ○ᵈ g ∗ᵈ (h ○ᵈ i) = f ∗ᵈ h ○ᵈ (g ∗ᵈ i) := by
  simp_rw [← ddconv_conjneg, conjneg_ddconv, ddconv_ddconv_ddconv_comm]

lemma dddconv_dddconv_dddconv_comm (f g h i : G → R) : f ○ᵈ g ○ᵈ (h ○ᵈ i) = f ○ᵈ h ○ᵈ (g ○ᵈ i) := by
  simp_rw [← ddconv_conjneg, conjneg_ddconv, ddconv_ddconv_ddconv_comm]

--TODO: Can we generalise to star ring homs?
lemma map_dddconv (f g : G → ℝ≥0) (a : G) : (↑((f ○ᵈ g) a) : ℝ) = ((↑) ∘ f ○ᵈ (↑) ∘ g) a := by
  simp_rw [dddconv_apply, NNReal.coe_sum, NNReal.coe_mul, starRingEnd_apply, star_trivial,
    Function.comp_apply]

lemma comp_dddconv (f g : G → ℝ≥0) : ((↑) ∘ (f ○ᵈ g) : G → ℝ) = (↑) ∘ f ○ᵈ (↑) ∘ g :=
  funext <| map_dddconv _ _

lemma dddconv_eq_sum_sub (f g : G → R) (a : G) : (f ○ᵈ g) a = ∑ t, f (a - t) * conj (g (-t)) := by
  simp [← ddconv_conjneg, ddconv_eq_sum_sub]

lemma dddconv_eq_sum_add (f g : G → R) (a : G) : (f ○ᵈ g) a = ∑ t, f (a + t) * conj (g t) := by
  simp [← ddconv_conjneg, ddconv_eq_sum_add]

lemma dddconv_eq_sum_sub' (f g : G → R) (a : G) : (f ○ᵈ g) a = ∑ t, f t * conj (g (t - a)) := by
  simp [← ddconv_conjneg, ddconv_eq_sum_sub']

lemma dddconv_eq_sum_add' (f g : G → R) (a : G) : (f ○ᵈ g) a = ∑ t, f (-t) * conj g (-(a + t)) := by
  simp [← ddconv_conjneg, ddconv_eq_sum_add']

lemma dddconv_apply_neg (f g : G → R) (a : G) : (f ○ᵈ g) (-a) = conj ((g ○ᵈ f) a) := by
  rw [← conjneg_dddconv f, conjneg_apply, Complex.conj_conj]

lemma dddconv_apply_sub (f g : G → R) (a b : G) :
    (f ○ᵈ g) (a - b) = ∑ t, f (a + t) * conj (g (b + t)) := by
  simp [← ddconv_conjneg, sub_eq_add_neg, ddconv_apply_add, add_comm]

lemma sum_dddconv_mul (f g h : G → R) :
    ∑ a, (f ○ᵈ g) a * h a = ∑ a, ∑ b, f a * conj (g b) * h (a - b) := by
  simp_rw [dddconv_eq_sum_sub', sum_mul]
  rw [sum_comm]
  exact Fintype.sum_congr _ _ fun x ↦ Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ by simp

lemma sum_dddconv (f g : G → R) : ∑ a, (f ○ᵈ g) a = (∑ a, f a) * ∑ a, conj (g a) := by
  simpa only [Fintype.sum_mul_sum, Pi.one_apply, mul_one] using sum_dddconv_mul f g 1

@[simp]
lemma dddconv_const (f : G → R) (b : R) : f ○ᵈ const _ b = const _ ((∑ x, f x) * conj b) := by
  ext; simp [dddconv_eq_sum_sub', sum_mul]

@[simp]
lemma const_dddconv (b : R) (f : G → R) : const _ b ○ᵈ f = const _ (b * ∑ x, conj (f x)) := by
  ext; simp [dddconv_eq_sum_add, mul_sum]

@[simp]
lemma dddconv_trivChar (f : G → R) : f ○ᵈ trivChar = f := by ext a; simp [dddconv_eq_sum_add]

@[simp] lemma trivChar_dddconv (f : G → R) : trivChar ○ᵈ f = conjneg f := by
  rw [← ddconv_conjneg, trivChar_ddconv]

lemma support_dddconv_subset (f g : G → R) : support (f ○ᵈ g) ⊆ support f - support g := by
  simpa [sub_eq_add_neg] using support_ddconv_subset f (conjneg g)

end CommSemiring

section CommRing
variable [CommRing R]

@[simp] lemma ddconv_neg (f g : G → R) : f ∗ᵈ -g = -(f ∗ᵈ g) := by ext; simp [ddconv_apply]
@[simp] lemma neg_ddconv (f g : G → R) : -f ∗ᵈ g = -(f ∗ᵈ g) := by ext; simp [ddconv_apply]

lemma ddconv_sub (f g h : G → R) : f ∗ᵈ (g - h) = f ∗ᵈ g - f ∗ᵈ h := by
  simp only [sub_eq_add_neg, ddconv_add, ddconv_neg]

lemma sub_ddconv (f g h : G → R) : (f - g) ∗ᵈ h = f ∗ᵈ h - g ∗ᵈ h := by
  simp only [sub_eq_add_neg, add_ddconv, neg_ddconv]

variable [StarRing R]

@[simp] lemma dddconv_neg (f g : G → R) : f ○ᵈ -g = -(f ○ᵈ g) := by ext; simp [dddconv_apply]
@[simp] lemma neg_dddconv (f g : G → R) : -f ○ᵈ g = -(f ○ᵈ g) := by ext; simp [dddconv_apply]

lemma dddconv_sub (f g h : G → R) : f ○ᵈ (g - h) = f ○ᵈ g - f ○ᵈ h := by
  simp only [sub_eq_add_neg, dddconv_add, dddconv_neg]

lemma sub_dddconv (f g h : G → R) : (f - g) ○ᵈ h = f ○ᵈ h - g ○ᵈ h := by
  simp only [sub_eq_add_neg, add_dddconv, neg_dddconv]

end CommRing

namespace RCLike
variable {𝕜 : Type} [RCLike 𝕜] (f g : G → ℝ) (a : G)

@[simp, norm_cast]
lemma coe_ddconv : (↑((f ∗ᵈ g) a) : 𝕜) = ((↑) ∘ f ∗ᵈ (↑) ∘ g) a :=
  map_ddconv (algebraMap ℝ 𝕜) _ _ _

@[simp, norm_cast]
lemma coe_dddconv : (↑((f ○ᵈ g) a) : 𝕜) = ((↑) ∘ f ○ᵈ (↑) ∘ g) a := by simp [dddconv_apply]

@[simp]
lemma coe_comp_ddconv : ((↑) : ℝ → 𝕜) ∘ (f ∗ᵈ g) = (↑) ∘ f ∗ᵈ (↑) ∘ g := funext <| coe_ddconv _ _

@[simp]
lemma coe_comp_dddconv : ((↑) : ℝ → 𝕜) ∘ (f ○ᵈ g) = (↑) ∘ f ○ᵈ (↑) ∘ g := funext <| coe_dddconv _ _

end RCLike

namespace Complex
variable (f g : G → ℝ) (n : ℕ) (a : G)

@[simp, norm_cast]
lemma ofReal_ddconv : (↑((f ∗ᵈ g) a) : ℂ) = ((↑) ∘ f ∗ᵈ (↑) ∘ g) a := RCLike.coe_ddconv _ _ _

@[simp, norm_cast]
lemma ofReal_dddconv : (↑((f ○ᵈ g) a) : ℂ) = ((↑) ∘ f ○ᵈ (↑) ∘ g) a := RCLike.coe_dddconv _ _ _

@[simp] lemma ofReal_comp_ddconv : ((↑) : ℝ → ℂ) ∘ (f ∗ᵈ g) = (↑) ∘ f ∗ᵈ (↑) ∘ g :=
  funext <| ofReal_ddconv _ _

@[simp] lemma ofReal_comp_dddconv : ((↑) : ℝ → ℂ) ∘ (f ○ᵈ g) = (↑) ∘ f ○ᵈ (↑) ∘ g :=
  funext <| ofReal_dddconv _ _

end Complex

namespace NNReal
variable (f g : G → ℝ≥0) (a : G)

@[simp, norm_cast]
lemma coe_ddconv : (↑((f ∗ᵈ g) a) : ℝ) = ((↑) ∘ f ∗ᵈ (↑) ∘ g) a := map_ddconv NNReal.toRealHom _ _ _

@[simp, norm_cast]
lemma coe_dddconv : (↑((f ○ᵈ g) a) : ℝ) = ((↑) ∘ f ○ᵈ (↑) ∘ g) a := by simp [dddconv_apply, coe_sum]

@[simp] lemma coe_comp_ddconv : ((↑) : _ → ℝ) ∘ (f ∗ᵈ g) = (↑) ∘ f ∗ᵈ (↑) ∘ g :=
  funext <| coe_ddconv _ _

@[simp] lemma coe_comp_dddconv : ((↑) : _ → ℝ) ∘ (f ○ᵈ g) = (↑) ∘ f ○ᵈ (↑) ∘ g :=
  funext <| coe_dddconv _ _

end NNReal

/-! ### Iterated convolution -/

section CommSemiring
variable [CommSemiring R] {f g : G → R} {n : ℕ}

/-- Iterated convolution. -/
def iterConv (f : G → R) : ℕ → G → R
  | 0 => trivChar
  | n + 1 => iterConv f n ∗ᵈ f

infixl:78 " ∗ᵈ^ " => iterConv

@[simp] lemma iterConv_zero (f : G → R) : f ∗ᵈ^ 0 = trivChar := rfl
@[simp] lemma iterConv_one (f : G → R) : f ∗ᵈ^ 1 = f := trivChar_ddconv _

lemma iterConv_succ (f : G → R) (n : ℕ) : f ∗ᵈ^ (n + 1) = f ∗ᵈ^ n ∗ᵈ f := rfl
lemma iterConv_succ' (f : G → R) (n : ℕ) : f ∗ᵈ^ (n + 1) = f ∗ᵈ f ∗ᵈ^ n := ddconv_comm _ _

lemma iterConv_add (f : G → R) (m : ℕ) : ∀ n, f ∗ᵈ^ (m + n) = f ∗ᵈ^ m ∗ᵈ f ∗ᵈ^ n
  | 0 => by simp
  | n + 1 => by simp [← add_assoc, iterConv_succ', iterConv_add, ddconv_left_comm]

lemma iterConv_mul (f : G → R) (m : ℕ) : ∀ n : ℕ, f ∗ᵈ^ (m * n) = f ∗ᵈ^ m ∗ᵈ^ n
  | 0 => rfl
  | n + 1 => by simp [mul_add_one, iterConv_succ, iterConv_add, iterConv_mul]

lemma iterConv_mul' (f : G → R) (m n : ℕ) : f ∗ᵈ^ (m * n) = f ∗ᵈ^ n ∗ᵈ^ m := by
  rw [mul_comm, iterConv_mul]

lemma iterConv_ddconv_distrib (f g : G → R) : ∀ n, (f ∗ᵈ g) ∗ᵈ^ n = f ∗ᵈ^ n ∗ᵈ g ∗ᵈ^ n
  | 0 => (ddconv_trivChar _).symm
  | n + 1 => by simp_rw [iterConv_succ, iterConv_ddconv_distrib, ddconv_ddconv_ddconv_comm]

@[simp] lemma zero_iterConv : ∀ {n}, n ≠ 0 → (0 : G → R) ∗ᵈ^ n = 0
  | 0, hn => by cases hn rfl
  | n + 1, _ => ddconv_zero _

@[simp] lemma smul_iterConv [Monoid H] [DistribMulAction H R] [IsScalarTower H R R]
    [SMulCommClass H R R] (c : H) (f : G → R) : ∀ n, (c • f) ∗ᵈ^ n = c ^ n • f ∗ᵈ^ n
  | 0 => by simp
  | n + 1 => by simp_rw [iterConv_succ, smul_iterConv _ _ n, pow_succ, mul_smul_ddconv_comm]

lemma comp_iterConv [CommSemiring S] (m : R →+* S) (f : G → R) :
    ∀ n, m ∘ (f ∗ᵈ^ n) = m ∘ f ∗ᵈ^ n
  | 0 => by ext; simp
  | n + 1 => by simp [iterConv_succ, comp_ddconv, comp_iterConv]

lemma map_iterConv [CommSemiring S] (m : R →+* S) (f : G → R) (a : G) (n : ℕ) :
    m ((f ∗ᵈ^ n) a) = (m ∘ f ∗ᵈ^ n) a := congr_fun (comp_iterConv m _ _) _

lemma sum_iterConv (f : G → R) : ∀ n, ∑ a, (f ∗ᵈ^ n) a = (∑ a, f a) ^ n
  | 0 => by simp
  | n + 1 => by simp [iterConv_succ, sum_ddconv, sum_iterConv, pow_succ]

@[simp] lemma iterConv_trivChar : ∀ n, (trivChar : G → R) ∗ᵈ^ n = trivChar
  | 0 => rfl
  | _n + 1 => (ddconv_trivChar _).trans <| iterConv_trivChar _

lemma support_iterConv_subset (f : G → R) : ∀ n, support (f ∗ᵈ^ n) ⊆ n • support f
  | 0 => by simp
  | n + 1 =>
    (support_ddconv_subset _ _).trans <| Set.add_subset_add_right <| support_iterConv_subset _ _

variable [StarRing R]

lemma iterConv_dddconv_distrib (f g : G → R) : ∀ n, (f ○ᵈ g) ∗ᵈ^ n = f ∗ᵈ^ n ○ᵈ g ∗ᵈ^ n
  | 0 => (dddconv_trivChar _).symm
  | n + 1 => by simp_rw [iterConv_succ, iterConv_dddconv_distrib, ddconv_dddconv_ddconv_comm]

@[simp] lemma conj_iterConv (f : G → R) : ∀ n, conj (f ∗ᵈ^ n) = conj f ∗ᵈ^ n
  | 0 => by ext; simp
  | n + 1 => by simp [iterConv_succ, conj_iterConv]

@[simp] lemma conj_iterConv_apply (f : G → R) (n : ℕ) (a : G) :
    conj ((f ∗ᵈ^ n) a) = (conj f ∗ᵈ^ n) a := congr_fun (conj_iterConv _ _) _

lemma IsSelfAdjoint.iterConv (hf : IsSelfAdjoint f) (n : ℕ) : IsSelfAdjoint (f ∗ᵈ^ n) :=
  (conj_iterConv _ _).trans <| congr_arg (· ∗ᵈ^ n) hf

@[simp]
lemma conjneg_iterConv (f : G → R) : ∀ n, conjneg (f ∗ᵈ^ n) = conjneg f ∗ᵈ^ n
  | 0 => by ext; simp
  | n + 1 => by simp [iterConv_succ, conjneg_iterConv]

end CommSemiring

namespace NNReal

@[simp, norm_cast]
lemma ofReal_iterConv (f : G → ℝ≥0) (n : ℕ) (a : G) : (↑((f ∗ᵈ^ n) a) : ℝ) = ((↑) ∘ f ∗ᵈ^ n) a :=
  map_iterConv NNReal.toRealHom _ _ _

end NNReal

namespace Complex

@[simp, norm_cast]
lemma ofReal_iterConv (f : G → ℝ) (n : ℕ) (a : G) : (↑((f ∗ᵈ^ n) a) : ℂ) = ((↑) ∘ f ∗ᵈ^ n) a :=
  map_iterConv ofRealHom _ _ _

end Complex
end

/- Source module: AddCombi.Mathlib.Algebra.Notation.Indicator -/
section
scoped[Indicator] notation3 "𝟭_[" s ", " R "]" => Set.indicator s fun _ ↦ (1 : R)

open scoped Indicator

scoped[Indicator] notation3 "𝟭_[" s "]" => 𝟭_[s, _]
end

/- Source module: APAP.Mathlib.Analysis.RCLike.Basic -/
section
namespace RCLike
variable {K : Type*} [RCLike K]

@[simp] lemma enorm_ofReal (r : ℝ) : ‖(r : K)‖ₑ = ‖r‖ₑ := by simp [enorm]

end RCLike
end

/- Source module: APAP.Mathlib.MeasureTheory.Function.LpSeminorm.Basic -/
section
open scoped ENNReal

namespace MeasureTheory
variable {α 𝕜 : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]

@[simp]
lemma eLpNorm_rclikeOfReal_comp (p : ℝ≥0∞) (f : α → ℝ) :
    eLpNorm (fun a ↦ (f a : 𝕜)) p μ = eLpNorm f p μ := by
  exact eLpNorm_congr_norm_ae (.of_forall fun x ↦ RCLike.norm_ofReal (f x))

end MeasureTheory
end

/- Source module: APAP.Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp -/
section
open ENNReal

namespace MeasureTheory
variable {𝕜 α : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedRing 𝕜]

attribute [gcongr] eLpNorm_le_eLpNorm_of_exponent_le

/-- Hölder's inequality. -/
theorem eLpNorm_mul_le_mul_eLpNorm {p q r : ℝ≥0∞} {f g : α → 𝕜} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) [HolderTriple p q r] :
    eLpNorm (f * g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa [smul_eq_mul] using eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) hg hf

end MeasureTheory
end

/- Source module: APAP.Prereqs.LpNorm.Compact -/
section
/-!
# Normalised Lp norms
-/



open Finset hiding card
open Function ProbabilityTheory Real
open Fintype (card)
open scoped BigOperators ComplexConjugate ENNReal NNReal Indicator translate

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

variable {α 𝕜 R E : Type*} [MeasurableSpace α]

/-! ### Lp norm -/

namespace MeasureTheory
section NormedAddCommGroup
variable [NormedAddCommGroup E] {p q : ℝ≥0∞} {f g h : α → E}

/-- The Lp norm of a function with the compact normalisation. -/
noncomputable def cLpNorm (p : ℝ≥0∞) (f : α → E) : ℝ := lpNorm f p (uniformOn .univ)

notation "‖" f "‖ₙ_[" p "]" => cLpNorm p f

@[simp] lemma cLpNorm_nonneg : 0 ≤ ‖f‖ₙ_[p] := by simp [cLpNorm]

@[simp] lemma cLpNorm_exponent_zero (f : α → E) : ‖f‖ₙ_[0] = 0 := by simp [cLpNorm]

@[simp] lemma cLpNorm_zero (p : ℝ≥0∞) : ‖(0 : α → E)‖ₙ_[p] = 0 := by simp [cLpNorm]
@[simp] lemma cLpNorm_zero' (p : ℝ≥0∞) : ‖(fun _ ↦ 0 : α → E)‖ₙ_[p] = 0 := by simp [cLpNorm]

@[simp] lemma cLpNorm_of_isEmpty [IsEmpty α] (f : α → E) (p : ℝ≥0∞) : ‖f‖ₙ_[p] = 0 := by
  simp [cLpNorm]

@[simp] lemma cLpNorm_neg (f : α → E) (p : ℝ≥0∞) : ‖-f‖ₙ_[p] = ‖f‖ₙ_[p] := by simp [cLpNorm]
@[simp] lemma cLpNorm_neg' (f : α → E) (p : ℝ≥0∞) : ‖fun x ↦ -f x‖ₙ_[p] = ‖f‖ₙ_[p] := by
  simp [cLpNorm]

lemma cLpNorm_sub_comm (f g : α → E) (p : ℝ≥0∞) : ‖f - g‖ₙ_[p] = ‖g - f‖ₙ_[p] := by
  simp [cLpNorm, lpNorm_sub_comm]

@[simp]
lemma cLpNorm_norm (hf : StronglyMeasurable f) (p : ℝ≥0∞) : ‖fun i ↦ ‖f i‖‖ₙ_[p] = ‖f‖ₙ_[p] :=
  lpNorm_norm hf.aestronglyMeasurable _

@[simp]
lemma cLpNorm_abs {f : α → ℝ} (hf : StronglyMeasurable f) (p : ℝ≥0∞) : ‖|f|‖ₙ_[p] = ‖f‖ₙ_[p] :=
  lpNorm_abs hf.aestronglyMeasurable _

@[simp]
lemma cLpNorm_fun_abs {f : α → ℝ} (hf : StronglyMeasurable f) (p : ℝ≥0∞) :
    ‖fun i ↦ |f i|‖ₙ_[p] = ‖f‖ₙ_[p] :=
  lpNorm_fun_abs hf.aestronglyMeasurable _

section NormedField
variable [NormedField 𝕜] {p : ℝ≥0∞} {f g : α → 𝕜}

lemma cLpNorm_const_smul [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) (f : α → E) :
    ‖c • f‖ₙ_[p] = ‖c‖ * ‖f‖ₙ_[p] := by simp [cLpNorm, lpNorm_const_smul]

lemma cLpNorm_nsmul [NormedSpace ℝ E] (n : ℕ) (f : α → E) (p : ℝ≥0∞) :
    ‖n • f‖ₙ_[p] = n • ‖f‖ₙ_[p] := by simp [cLpNorm, lpNorm_nsmul]

variable [NormedSpace ℝ 𝕜]

lemma cLpNorm_natCast_mul (n : ℕ) (f : α → 𝕜) (p : ℝ≥0∞) : ‖(n : α → 𝕜) * f‖ₙ_[p] = n * ‖f‖ₙ_[p] :=
  lpNorm_natCast_mul ..

lemma cLpNorm_fun_natCast_mul (n : ℕ) (f : α → 𝕜) (p : ℝ≥0∞) : ‖(n * f ·)‖ₙ_[p] = n * ‖f‖ₙ_[p] :=
  lpNorm_fun_natCast_mul ..

lemma cLpNorm_mul_natCast (f : α → 𝕜) (n : ℕ) (p : ℝ≥0∞) : ‖f * (n : α → 𝕜)‖ₙ_[p] = ‖f‖ₙ_[p] * n :=
  lpNorm_mul_natCast ..

lemma cLpNorm_fun_mul_natCast (f : α → 𝕜) (n : ℕ) (p : ℝ≥0∞) : ‖(f · * n)‖ₙ_[p] = ‖f‖ₙ_[p] * n :=
  lpNorm_fun_mul_natCast ..

lemma cLpNorm_div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) (f : α → 𝕜) (p : ℝ≥0∞) :
    ‖f / (n : α → 𝕜)‖ₙ_[p] = ‖f‖ₙ_[p] / n := lpNorm_div_natCast hn ..

lemma cLpNorm_fun_div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) (f : α → 𝕜) (p : ℝ≥0∞) :
    ‖(f · / n)‖ₙ_[p] = ‖f‖ₙ_[p] / n := lpNorm_fun_div_natCast hn ..

end NormedField

section RCLike
variable {p : ℝ≥0∞}

@[simp] lemma cLpNorm_conj [RCLike R] (f : α → R) : ‖conj f‖ₙ_[p] = ‖f‖ₙ_[p] := lpNorm_conj ..

end RCLike

section DiscreteMeasurableSpace
variable [DiscreteMeasurableSpace α] [Finite α]

lemma cLpNorm_add_le (hp : 1 ≤ p) : ‖f + g‖ₙ_[p] ≤ ‖f‖ₙ_[p] + ‖g‖ₙ_[p] :=
  lpNorm_add_le .of_discrete hp

lemma cLpNorm_sub_le (hp : 1 ≤ p) : ‖f - g‖ₙ_[p] ≤ ‖f‖ₙ_[p] + ‖g‖ₙ_[p] :=
  lpNorm_sub_le .of_discrete hp

lemma cLpNorm_sum_le {ι : Type*} {s : Finset ι} {f : ι → α → E} (hp : 1 ≤ p) :
    ‖∑ i ∈ s, f i‖ₙ_[p] ≤ ∑ i ∈ s, ‖f i‖ₙ_[p] := lpNorm_sum_le (fun _ _ ↦ .of_discrete) hp

lemma cLpNorm_expect_le [Module ℚ≥0 E] [NormedSpace ℝ E] {ι : Type*} {s : Finset ι} {f : ι → α → E}
    (hp : 1 ≤ p) : ‖𝔼 i ∈ s, f i‖ₙ_[p] ≤ 𝔼 i ∈ s, ‖f i‖ₙ_[p] :=
  lpNorm_expect_le (fun _ _ ↦ .of_discrete) hp

lemma cLpNorm_le_cLpNorm_add_cLpNorm_sub' (hp : 1 ≤ p) : ‖f‖ₙ_[p] ≤ ‖g‖ₙ_[p] + ‖f - g‖ₙ_[p] :=
  lpNorm_le_lpNorm_add_lpNorm_sub' .of_discrete hp

lemma cLpNorm_le_cLpNorm_add_cLpNorm_sub (hp : 1 ≤ p) : ‖f‖ₙ_[p] ≤ ‖g‖ₙ_[p] + ‖g - f‖ₙ_[p] :=
  lpNorm_le_lpNorm_add_lpNorm_sub .of_discrete hp

lemma cLpNorm_le_add_cLpNorm_add (hp : 1 ≤ p) : ‖f‖ₙ_[p] ≤ ‖f + g‖ₙ_[p] + ‖g‖ₙ_[p] :=
  lpNorm_le_add_lpNorm_add .of_discrete hp

lemma cLpNorm_sub_le_cLpNorm_sub_add_cLpNorm_sub (hp : 1 ≤ p) :
    ‖f - h‖ₙ_[p] ≤ ‖f - g‖ₙ_[p] + ‖g - h‖ₙ_[p] :=
  lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub .of_discrete .of_discrete hp

end DiscreteMeasurableSpace

variable [Finite α]

@[simp] lemma cLpNorm_const [Nonempty α] {p : ℝ≥0∞} (hp : p ≠ 0) (a : E) :
    ‖fun _i : α ↦ a‖ₙ_[p] = ‖a‖₊ := by
  cases nonempty_fintype α; simp [cLpNorm, uniformOn, Measure.real, *]

section NormedField
variable [NormedField 𝕜] {p : ℝ≥0∞} {f g : α → 𝕜}

@[simp] lemma cLpNorm_one [Nonempty α] (hp : p ≠ 0) : ‖(1 : α → 𝕜)‖ₙ_[p] = 1 := by
  cases nonempty_fintype α; simp [cLpNorm, uniformOn, Measure.real, *]

end NormedField

omit [Finite α]
variable [DiscreteMeasurableSpace α] [Fintype α]

lemma cLpNorm_eq_expect_norm' (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : α → E) :
    ‖f‖ₙ_[p] = (𝔼 i, ‖f i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  simp [cLpNorm, uniformOn, lpNorm_eq_integral_norm_rpow_toReal hp₀ hp .of_discrete,
    integral_fintype, cond_apply, expect_eq_sum_div_card, div_eq_inv_mul, ← mul_sum, Measure.real]

lemma cLpNorm_toNNReal_eq_expect_norm {p : ℝ} (hp : 0 < p) (f : α → E) :
    ‖f‖ₙ_[p.toNNReal] = (𝔼 i, ‖f i‖ ^ p) ^ p⁻¹ := by
  rw [cLpNorm_eq_expect_norm'] <;> simp [hp.le, hp]

lemma cLpNorm_eq_expect_norm {p : ℝ≥0} (hp : p ≠ 0) (f : α → E) :
    ‖f‖ₙ_[p] = (𝔼 i, ‖f i‖ ^ (p : ℝ)) ^ (p⁻¹ : ℝ) :=
  cLpNorm_eq_expect_norm' (by simpa using hp) (by simp) _

lemma cLpNorm_rpow_eq_expect_norm {p : ℝ≥0} (hp : p ≠ 0) (f : α → E) :
    ‖f‖ₙ_[p] ^ (p : ℝ) = 𝔼 i, ‖f i‖ ^ (p : ℝ) := by
  rw [cLpNorm_eq_expect_norm hp, Real.rpow_inv_rpow] <;> positivity

lemma cLpNorm_pow_eq_expect_norm {p : ℕ} (hp : p ≠ 0) (f : α → E) :
    ‖f‖ₙ_[p] ^ p = 𝔼 i, ‖f i‖ ^ p := by
  simpa using cLpNorm_rpow_eq_expect_norm (Nat.cast_ne_zero.2 hp) f

lemma cL2Norm_sq_eq_expect_norm (f : α → E) : ‖f‖ₙ_[2] ^ 2 = 𝔼 i, ‖f i‖ ^ 2 := by
  simpa using cLpNorm_pow_eq_expect_norm two_ne_zero _

lemma cL2Norm_eq_expect_norm (f : α → E) : ‖f‖ₙ_[2] = (𝔼 i, ‖f i‖ ^ 2) ^ (2⁻¹ : ℝ) := by
  simpa [sqrt_eq_rpow] using cLpNorm_eq_expect_norm two_ne_zero _

lemma cL1Norm_eq_expect_norm (f : α → E) : ‖f‖ₙ_[1] = 𝔼 i, ‖f i‖ := by
  simp [cLpNorm_eq_expect_norm']

omit [Fintype α]
variable [Finite α]

lemma cLpNorm_exponent_top_eq_essSup (f : α → E) : ‖f‖ₙ_[∞] = ⨆ i, ‖f i‖ := by
  cases isEmpty_or_nonempty α <;> simp [cLpNorm, lpNorm_exponent_top_eq_essSup]

@[simp] lemma cLpNorm_eq_zero (hp : p ≠ 0) : ‖f‖ₙ_[p] = 0 ↔ f = 0 := by
  cases nonempty_fintype α
  simp [cLpNorm, uniformOn, lpNorm_eq_zero .of_discrete hp, ae_eq_top.2, cond_apply]

@[simp] lemma cLpNorm_pos (hp : p ≠ 0) : 0 < ‖f‖ₙ_[p] ↔ f ≠ 0 :=
  lpNorm_nonneg.lt_iff_ne'.trans (cLpNorm_eq_zero hp).not

@[gcongr] lemma cLpNorm_mono_right (hpq : p ≤ q) : ‖f‖ₙ_[p] ≤ ‖f‖ₙ_[q] := by
  cases isEmpty_or_nonempty α
  · simp [cLpNorm]
  grw [cLpNorm, cLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, hpq]
  all_goals first | exact eLpNorm_lt_top_of_finite.ne | exact AEStronglyMeasurable.of_discrete

lemma cLpNorm_mono_real {g : α → ℝ} (h : ∀ x, ‖f x‖ ≤ g x) : ‖f‖ₙ_[p] ≤ ‖g‖ₙ_[p] :=
  lpNorm_mono_real .of_discrete h

omit [Finite α]
lemma cLpNorm_two_mul_sum_pow [Fintype α] {ι : Type*} {n : ℕ} (hn : n ≠ 0) (s : Finset ι)
    (f : ι → α → ℂ) :
    ‖∑ i ∈ s, f i‖ₙ_[2 * n] ^ (2 * n) =
      ∑ x ∈ s ^^ n, ∑ y ∈ s ^^ n, 𝔼 a, (∏ i, conj (f (x i) a)) * ∏ i, f (y i) a :=
  calc
    _ = 𝔼 a, (‖∑ i ∈ s, f i a‖ : ℂ) ^ (2 * n) := by
      norm_cast
      rw [← cLpNorm_pow_eq_expect_norm (by positivity)]
      simp_rw [← Finset.sum_apply]
    _ = 𝔼 a, (∑ i ∈ s, conj (f i a)) ^ n * (∑ j ∈ s, f j a) ^ n := by
      simp_rw [pow_mul, ← Complex.conj_mul', mul_pow, map_sum]
    _ = _ := by simp_rw [sum_pow', sum_mul_sum, expect_sum_comm]

end NormedAddCommGroup
end MeasureTheory

namespace Mathlib.Meta.Positivity
open Lean Meta Qq Function MeasureTheory

alias ⟨_, cLpNorm_pos_of_ne_zero⟩ := cLpNorm_pos

/-- The `positivity` extension which identifies expressions of the form `‖f‖ₙ_[p]`. -/
@[positivity ‖_‖ₙ_[_]] meta def evalCLpNorm : PositivityExt where eval {u} R _z _p e :=
  match _p with
  | none => pure .none
  | some _ => do
  match u, R, e with
  | 0, ~q(ℝ), ~q(@cLpNorm $α $E $instαmeas $instEnorm $p $f) =>
    assumeInstancesCommute
    try {
      let some pp := (← core q(inferInstance) (some q(inferInstance)) p).toNonzero | failure
      try
        let _pE ← synthInstanceQ q(PartialOrder $E)
        let _ ← synthInstanceQ q(Finite $α)
        let _ ← synthInstanceQ q(DiscreteMeasurableSpace $α)
        let some pf := (← core q(inferInstance) (some q(inferInstance)) f).toNonzero | failure
        return .positive q(@cLpNorm_pos_of_ne_zero $α _ _ _ _ _ _ _ $pp $pf)
      catch _ =>
        assumeInstancesCommute
        let some pf ← findLocalDeclWithType? q($f ≠ 0) | failure
        let pf : Q($f ≠ 0) := .fvar pf
        let _ ← synthInstanceQ q(Fintype $α)
        let _ ← synthInstanceQ q(DiscreteMeasurableSpace $α)
        return .positive q(cLpNorm_pos_of_ne_zero $pp $pf)
    } catch _ =>
      return .nonnegative q(cLpNorm_nonneg)
  | _ => throwError "not cLpNorm"

section Examples
section NormedAddCommGroup
variable [Fintype α] [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [PartialOrder E] {f : α → E}

example {p : ℝ≥0∞} : 0 ≤ ‖f‖ₙ_[p] := by positivity
example {p : ℝ≥0∞} (hp : p ≠ 0) (hf : f ≠ 0) : 0 < ‖f‖ₙ_[p] := by positivity
example {p : ℝ≥0∞} (hp : p ≠ 0) {f : α → ℝ} (hf : 0 < f) : 0 < ‖f‖ₙ_[p] := by positivity

end NormedAddCommGroup

section Complex
variable [Fintype α] [DiscreteMeasurableSpace α] {w : α → ℝ≥0} {f : α → ℂ}

example {p : ℝ≥0∞} (hp : p ≠ 0) (hf : f ≠ 0) : 0 < ‖f‖ₙ_[p] := by positivity
example {p : ℝ≥0∞} (hp : p ≠ 0) {f : α → ℝ} (hf : 0 < f) : 0 < ‖f‖ₙ_[p] := by positivity

end Complex
end Examples
end Mathlib.Meta.Positivity

/-! ### Hölder inequality -/

namespace MeasureTheory
section Real
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Finite α] {p q : ℝ≥0}
  {f g : α → ℝ}

lemma cLpNorm_rpow (hp : p ≠ 0) (hq : q ≠ 0) (hf : 0 ≤ f) :
    ‖f ^ (q : ℝ)‖ₙ_[p] = ‖f‖ₙ_[p * q] ^ (q : ℝ) := by
  cases nonempty_fintype α
  refine rpow_left_injOn (NNReal.coe_ne_zero.2 hp) (by dsimp; positivity)
    (by dsimp; positivity) ?_
  dsimp
  rw [← rpow_mul (by positivity), ← mul_comm, ← ENNReal.coe_mul, ← NNReal.coe_mul,
    cLpNorm_rpow_eq_expect_norm hp, cLpNorm_rpow_eq_expect_norm (mul_ne_zero hq hp)]
  simp [abs_rpow_of_nonneg (hf _), rpow_mul]

lemma cLpNorm_pow (hp : p ≠ 0) {q : ℕ} (hq : q ≠ 0) (f : α → ℂ) :
    ‖f ^ q‖ₙ_[p] = ‖f‖ₙ_[p * q] ^ q := by
  cases nonempty_fintype α
  refine rpow_left_injOn (NNReal.coe_ne_zero.2 hp) (by dsimp; positivity)
    (by dsimp; positivity) ?_
  dsimp
  rw [← rpow_natCast_mul (by positivity), ← mul_comm, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    ← NNReal.coe_natCast, ← NNReal.coe_mul, cLpNorm_rpow_eq_expect_norm hp,
    cLpNorm_rpow_eq_expect_norm (by positivity)]
  simp [← rpow_natCast_mul]

lemma cL1Norm_rpow (hq : q ≠ 0) (hf : 0 ≤ f) : ‖f ^ (q : ℝ)‖ₙ_[1] = ‖f‖ₙ_[q] ^ (q : ℝ) := by
  simpa only [ENNReal.coe_one, one_mul] using cLpNorm_rpow one_ne_zero hq hf

lemma cL1Norm_pow {q : ℕ} (hq : q ≠ 0) (f : α → ℂ) : ‖f ^ q‖ₙ_[1] = ‖f‖ₙ_[q] ^ q := by
  simpa only [ENNReal.coe_one, one_mul] using cLpNorm_pow one_ne_zero hq f

end Real

section Hoelder
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Finite α] [RCLike 𝕜]
  {p q : ℝ≥0} {f g : α → 𝕜}

lemma cLpNorm_rpow' (hp : p ≠ 0) (hq : q ≠ 0) (f : α → 𝕜) :
    ‖f‖ₙ_[p] ^ (q : ℝ) = ‖(fun a ↦ ‖f a‖) ^ (q : ℝ)‖ₙ_[p / q] := by
  rw [← ENNReal.coe_div hq, cLpNorm_rpow (div_ne_zero hp hq) hq (fun _ ↦ norm_nonneg _),
    cLpNorm_norm, ← ENNReal.coe_mul, div_mul_cancel₀ _ hq]
  fun_prop

end Hoelder

section
variable {α : Type*} {mα : MeasurableSpace α}

@[simp]
lemma RCLike.cLpNorm_coe_comp [RCLike 𝕜] (p) (f : α → ℝ) : ‖((↑) : ℝ → 𝕜) ∘ f‖ₙ_[p] = ‖f‖ₙ_[p] := by
  let μ : Measure α := uniformOn Set.univ
  have hm : AEStronglyMeasurable (((↑) : ℝ → 𝕜) ∘ f) μ ↔ AEStronglyMeasurable f μ := by
    change AEStronglyMeasurable (fun x => (f x : 𝕜)) μ ↔ AEStronglyMeasurable f μ
    exact _root_.RCLike.isUniformEmbedding_ofReal.isEmbedding.aestronglyMeasurable_comp_iff
  have hn : eLpNorm (((↑) : ℝ → 𝕜) ∘ f) p μ = eLpNorm f p μ :=
    eLpNorm_rclikeOfReal_comp p f
  change lpNorm (((↑) : ℝ → 𝕜) ∘ f) p μ = lpNorm f p μ
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← toReal_eLpNorm (hm.mpr hf), ← toReal_eLpNorm hf, hn]
  · simp only [lpNorm, hf, (mt hm.mp hf), if_false]

@[simp] lemma Complex.cLpNorm_coe_comp (p) (f : α → ℝ) : ‖((↑) : ℝ → ℂ) ∘ f‖ₙ_[p] = ‖f‖ₙ_[p] :=
  RCLike.cLpNorm_coe_comp ..

end
end MeasureTheory


namespace MeasureTheory
variable {ι G 𝕜 E R : Type*} [Fintype ι] {mι : MeasurableSpace ι} [DiscreteMeasurableSpace ι]

/-! ### Indicator -/

section Indicator
variable [RCLike R] {s : Finset ι} {p : ℝ≥0}

lemma cLpNorm_rpow_indicator_one (hp : p ≠ 0) (s : Finset ι) :
    ‖𝟭_[(s : Set ι), R]‖ₙ_[p] ^ (p : ℝ) = s.dens := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simpa [Real.rpow_eq_zero_iff_of_nonneg]
  have : ∀ x, (ite (x ∈ s) 1 0 : ℝ) ^ (p : ℝ) =
    ite (x ∈ s) (1 ^ (p : ℝ)) (0 ^ (p : ℝ)) := fun x ↦ by split_ifs <;> simp
  simp [cLpNorm_rpow_eq_expect_norm, hp, Set.indicator_apply, apply_ite norm, expect_const,
    nnratCast_dens, hs]

lemma cLpNorm_indicator_one (hp : p ≠ 0) (s : Finset ι) :
    ‖𝟭_[(s : Set ι), R]‖ₙ_[p] = s.dens ^ (p⁻¹ : ℝ) := by
  refine (eq_rpow_inv ?_ ?_ ?_).2 (cLpNorm_rpow_indicator_one ?_ _) <;> positivity

lemma cLpNorm_pow_indicator_one {p : ℕ} (hp : p ≠ 0) (s : Finset ι) :
    ‖𝟭_[(s : Set ι), R]‖ₙ_[p] ^ (p : ℝ) = s.dens := by
  simpa using cLpNorm_rpow_indicator_one (Nat.cast_ne_zero.2 hp) s

lemma cL2Norm_sq_indicator_one (s : Finset ι) : ‖𝟭_[(s : Set ι), R]‖ₙ_[2] ^ 2 = s.dens := by
  simpa using cLpNorm_pow_indicator_one two_ne_zero s

@[simp]
lemma cL2Norm_indicator_one (s : Finset ι) : ‖𝟭_[(s : Set ι), R]‖ₙ_[2] = Real.sqrt s.dens := by
  rw [eq_comm, sqrt_eq_iff_eq_sq, cL2Norm_sq_indicator_one] <;> positivity

@[simp] lemma cL1Norm_indicator_one (s : Finset ι) : ‖𝟭_[(s : Set ι), R]‖ₙ_[1] = s.dens := by
  simpa using cLpNorm_pow_indicator_one one_ne_zero s

end Indicator

/-! ### Translation -/

section cLpNorm
variable {mG : MeasurableSpace G} [DiscreteMeasurableSpace G] [AddCommGroup G] [Finite G]
  {p : ℝ≥0∞}

@[simp]
lemma cLpNorm_translate [NormedAddCommGroup E] (a : G) (f : G → E) : ‖τ a f‖ₙ_[p] = ‖f‖ₙ_[p] := by
  cases nonempty_fintype G
  obtain p | p := p
  · simp only [cLpNorm_exponent_top_eq_essSup, ENNReal.none_eq_top, translate_apply]
    exact (Equiv.subRight _).iSup_congr fun _ ↦ rfl
  obtain rfl | hp := eq_or_ne p 0
  · simp only [cLpNorm_exponent_zero, ENNReal.some_eq_coe, ENNReal.coe_zero]
  · simp only [cLpNorm_eq_expect_norm hp, ENNReal.some_eq_coe, translate_apply]
    congr 1
    exact Fintype.expect_equiv (Equiv.subRight _) _ _ fun _ ↦ rfl

@[simp] lemma cLpNorm_conjneg [RCLike E] (f : G → E) : ‖conjneg f‖ₙ_[p] = ‖f‖ₙ_[p] := by
  cases nonempty_fintype G
  simp only [conjneg, cLpNorm_conj]
  obtain p | p := p
  · simp only [cLpNorm_exponent_top_eq_essSup, ENNReal.none_eq_top]
    exact (Equiv.neg _).iSup_congr fun _ ↦ rfl
  obtain rfl | hp := eq_or_ne p 0
  · simp only [cLpNorm_exponent_zero, ENNReal.some_eq_coe, ENNReal.coe_zero]
  · simp only [cLpNorm_eq_expect_norm hp, ENNReal.some_eq_coe]
    congr 1
    exact Fintype.expect_equiv (Equiv.neg _) _ _ fun _ ↦ rfl

lemma cLpNorm_translate_sum_sub_le [NormedAddCommGroup E] (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (a : ι → G) (f : G → E) : ‖τ (∑ i ∈ s, a i) f - f‖ₙ_[p] ≤ ∑ i ∈ s, ‖τ (a i) f - f‖ₙ_[p] := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s ih hs =>
  calc
    _ = ‖τ (∑ j ∈ s, a j) (τ (a i) f - f) + (τ (∑ j ∈ s, a j) f - f)‖ₙ_[p] := by
        rw [sum_cons, translate_add', translate_sub_right, sub_add_sub_cancel]
    _ ≤ ‖τ (∑ j ∈ s, a j) (τ (a i) f - f)‖ₙ_[p] + ∑ j ∈ s, ‖(τ (a j) f - f)‖ₙ_[p] := by
      grw [cLpNorm_add_le hp, hs]
    _ = _ := by rw [cLpNorm_translate, sum_cons]

end cLpNorm
end MeasureTheory
end

/- Source module: APAP.Prereqs.LpNorm.Discrete.Defs -/
section
/-!
# Lp norms
-/



open Finset Function Real
open scoped BigOperators ComplexConjugate ENNReal NNReal NNRat

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

variable {α 𝕜 R E : Type*} [MeasurableSpace α]

namespace MeasureTheory
variable [NormedAddCommGroup E] {p q : ℝ≥0∞} {f g h : α → E}

/-- The Lp norm of a function with the compact normalisation. -/
noncomputable def dLpNorm (p : ℝ≥0∞) (f : α → E) : ℝ := lpNorm f p .count

notation "‖" f "‖_[" p "]" => dLpNorm p f

@[simp] lemma dLpNorm_nonneg : 0 ≤ ‖f‖_[p] := by simp [dLpNorm]

@[simp] lemma dLpNorm_exponent_zero (f : α → E) : ‖f‖_[0] = 0 := by simp [dLpNorm]

@[simp] lemma dLpNorm_zero (p : ℝ≥0∞) : ‖(0 : α → E)‖_[p] = 0 := by simp [dLpNorm]
@[simp] lemma dLpNorm_zero' (p : ℝ≥0∞) : ‖(fun _ ↦ 0 : α → E)‖_[p] = 0 := by simp [dLpNorm]

@[simp] lemma dLpNorm_of_isEmpty [IsEmpty α] (f : α → E) (p : ℝ≥0∞) : ‖f‖_[p] = 0 := by
  simp [dLpNorm]

@[simp] lemma dLpNorm_neg (f : α → E) (p : ℝ≥0∞) : ‖-f‖_[p] = ‖f‖_[p] := by simp [dLpNorm]
@[simp] lemma dLpNorm_neg' (f : α → E) (p : ℝ≥0∞) : ‖fun x ↦ -f x‖_[p] = ‖f‖_[p] := by
  simp [dLpNorm]

lemma dLpNorm_sub_comm (f g : α → E) (p : ℝ≥0∞) : ‖f - g‖_[p] = ‖g - f‖_[p] := by
  simp [dLpNorm, lpNorm_sub_comm]

@[simp]
lemma dLpNorm_norm (hf : StronglyMeasurable f) (p : ℝ≥0∞) : ‖fun i ↦ ‖f i‖‖_[p] = ‖f‖_[p] :=
  lpNorm_norm hf.aestronglyMeasurable _

@[simp]
lemma dLpNorm_abs {f : α → ℝ} (hf : StronglyMeasurable f) (p : ℝ≥0∞) : ‖|f|‖_[p] = ‖f‖_[p] :=
  lpNorm_abs hf.aestronglyMeasurable _

@[simp]
lemma dLpNorm_fun_abs {f : α → ℝ} (hf : StronglyMeasurable f) (p : ℝ≥0∞) :
    ‖fun i ↦ |f i|‖_[p] = ‖f‖_[p] :=
  lpNorm_fun_abs hf.aestronglyMeasurable _

section NormedField
variable [NormedField 𝕜] {p : ℝ≥0∞} {f g : α → 𝕜}

lemma dLpNorm_const_smul [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) (f : α → E) :
    ‖c • f‖_[p] = ‖c‖ * ‖f‖_[p] := by simp [dLpNorm, lpNorm_const_smul]

lemma dLpNorm_nsmul [NormedSpace ℝ E] (n : ℕ) (f : α → E) (p : ℝ≥0∞) :
    ‖n • f‖_[p] = n • ‖f‖_[p] := by simp [dLpNorm, lpNorm_nsmul]

variable [NormedSpace ℝ 𝕜]

lemma dLpNorm_natCast_mul (n : ℕ) (f : α → 𝕜) (p : ℝ≥0∞) : ‖(n : α → 𝕜) * f‖_[p] = n * ‖f‖_[p] :=
  lpNorm_natCast_mul ..

lemma dLpNorm_fun_natCast_mul (n : ℕ) (f : α → 𝕜) (p : ℝ≥0∞) : ‖(n * f ·)‖_[p] = n * ‖f‖_[p] :=
  lpNorm_fun_natCast_mul ..

lemma dLpNorm_mul_natCast (f : α → 𝕜) (n : ℕ) (p : ℝ≥0∞) : ‖f * (n : α → 𝕜)‖_[p] = ‖f‖_[p] * n :=
  lpNorm_mul_natCast ..

lemma dLpNorm_fun_mul_natCast (f : α → 𝕜) (n : ℕ) (p : ℝ≥0∞) : ‖(f · * n)‖_[p] = ‖f‖_[p] * n :=
  lpNorm_fun_mul_natCast ..

lemma dLpNorm_div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) (f : α → 𝕜) (p : ℝ≥0∞) :
    ‖f / (n : α → 𝕜)‖_[p] = ‖f‖_[p] / n := lpNorm_div_natCast hn ..

lemma dLpNorm_fun_div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) (f : α → 𝕜) (p : ℝ≥0∞) :
    ‖(f · / n)‖_[p] = ‖f‖_[p] / n := lpNorm_fun_div_natCast hn ..

end NormedField

lemma dLpNorm_nnqsmul (q : ℚ≥0) (f : α → ℂ) : ‖q • f‖_[p] = q * ‖f‖_[p] := by
  simpa [NNRat.cast_smul_eq_nnqsmul] using dLpNorm_const_smul (q : ℂ) f

section RCLike
variable {p : ℝ≥0∞}

@[simp] lemma dLpNorm_conj [RCLike R] (f : α → R) : ‖conj f‖_[p] = ‖f‖_[p] := lpNorm_conj ..

end RCLike

section DiscreteMeasurableSpace
variable [DiscreteMeasurableSpace α] [Finite α]

lemma dLpNorm_add_le (hp : 1 ≤ p) : ‖f + g‖_[p] ≤ ‖f‖_[p] + ‖g‖_[p] :=
  lpNorm_add_le .of_discrete hp

lemma dLpNorm_sub_le (hp : 1 ≤ p) : ‖f - g‖_[p] ≤ ‖f‖_[p] + ‖g‖_[p] :=
  lpNorm_sub_le .of_discrete hp

lemma dLpNorm_sum_le {ι : Type*} {s : Finset ι} {f : ι → α → E} (hp : 1 ≤ p) :
    ‖∑ i ∈ s, f i‖_[p] ≤ ∑ i ∈ s, ‖f i‖_[p] := lpNorm_sum_le (fun _ _ ↦ .of_discrete) hp

lemma dLpNorm_expect_le [Module ℚ≥0 E] [NormedSpace ℝ E] {ι : Type*} {s : Finset ι} {f : ι → α → E}
    (hp : 1 ≤ p) : ‖𝔼 i ∈ s, f i‖_[p] ≤ 𝔼 i ∈ s, ‖f i‖_[p] :=
  lpNorm_expect_le (fun _ _ ↦ .of_discrete) hp

lemma dLpNorm_le_dLpNorm_add_dLpNorm_sub' (hp : 1 ≤ p) : ‖f‖_[p] ≤ ‖g‖_[p] + ‖f - g‖_[p] :=
  lpNorm_le_lpNorm_add_lpNorm_sub' .of_discrete hp

lemma dLpNorm_le_dLpNorm_add_dLpNorm_sub (hp : 1 ≤ p) : ‖f‖_[p] ≤ ‖g‖_[p] + ‖g - f‖_[p] :=
  lpNorm_le_lpNorm_add_lpNorm_sub .of_discrete hp

lemma dLpNorm_le_add_dLpNorm_add (hp : 1 ≤ p) : ‖f‖_[p] ≤ ‖f + g‖_[p] + ‖g‖_[p] :=
  lpNorm_le_add_lpNorm_add .of_discrete hp

lemma dLpNorm_sub_le_dLpNorm_sub_add_dLpNorm_sub (hp : 1 ≤ p) :
    ‖f - h‖_[p] ≤ ‖f - g‖_[p] + ‖g - h‖_[p] :=
  lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub .of_discrete .of_discrete hp

end DiscreteMeasurableSpace

variable [Fintype α]

@[simp]
lemma dLpNorm_const [Nonempty α] {p : ℝ≥0∞} (hp : p ≠ 0) (a : E) :
    ‖fun _i : α ↦ a‖_[p] = ‖a‖₊ * Fintype.card α ^ (p.toReal⁻¹ : ℝ) := by
  simp [dLpNorm, Measure.real, *]

@[simp]
lemma dLpNorm_const' {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (a : E) :
    ‖fun _i : α ↦ a‖_[p] = ‖a‖₊ * Fintype.card α ^ (p.toReal⁻¹ : ℝ) := by
  simp [dLpNorm, Measure.real, *]

section NormedField
variable [NormedField 𝕜] {p : ℝ≥0∞} {f g : α → 𝕜}

@[simp] lemma dLpNorm_one [Nonempty α] (hp : p ≠ 0) :
    ‖(1 : α → 𝕜)‖_[p] = Fintype.card α ^ (p.toReal⁻¹ : ℝ) := by simp [dLpNorm, Measure.real, *]

@[simp] lemma dLpNorm_one' (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    ‖(1 : α → 𝕜)‖_[p] = Fintype.card α ^ (p.toReal⁻¹ : ℝ) := by simp [dLpNorm, Measure.real, *]

end NormedField

variable [DiscreteMeasurableSpace α]

lemma dLpNorm_eq_sum_norm' (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : α → E) :
    ‖f‖_[p] = (∑ i, ‖f i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  simp [dLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp₀ hp .of_discrete, integral_fintype]

lemma dLpNorm_toNNReal_eq_sum_norm {p : ℝ} (hp : 0 < p) (f : α → E) :
    ‖f‖_[p.toNNReal] = (∑ i, ‖f i‖ ^ p) ^ p⁻¹ := by
  rw [dLpNorm_eq_sum_norm'] <;> simp [hp.le, hp]

lemma dLpNorm_eq_sum_norm {p : ℝ≥0} (hp : p ≠ 0) (f : α → E) :
    ‖f‖_[p] = (∑ i, ‖f i‖ ^ (p : ℝ)) ^ (p⁻¹ : ℝ) :=
  dLpNorm_eq_sum_norm' (by simpa using hp) (by simp) _

lemma dLpNorm_rpow_eq_sum_norm {p : ℝ≥0} (hp : p ≠ 0) (f : α → E) :
    ‖f‖_[p] ^ (p : ℝ) = ∑ i, ‖f i‖ ^ (p : ℝ) := by
  rw [dLpNorm_eq_sum_norm hp, Real.rpow_inv_rpow (by positivity) (mod_cast hp)]

lemma dLpNorm_pow_eq_sum_norm {p : ℕ} (hp : p ≠ 0) (f : α → E) : ‖f‖_[p] ^ p = ∑ i, ‖f i‖ ^ p := by
  simpa using dLpNorm_rpow_eq_sum_norm (Nat.cast_ne_zero.2 hp) f

lemma dL2Norm_sq_eq_sum_norm (f : α → E) : ‖f‖_[2] ^ 2 = ∑ i, ‖f i‖ ^ 2 := by
  simpa using dLpNorm_pow_eq_sum_norm two_ne_zero _

lemma dL2Norm_eq_sum_norm (f : α → E) : ‖f‖_[2] = (∑ i, ‖f i‖ ^ 2) ^ (2⁻¹ : ℝ) := by
  simpa [sqrt_eq_rpow] using dLpNorm_eq_sum_norm two_ne_zero _

lemma dL1Norm_eq_sum_norm (f : α → E) : ‖f‖_[1] = ∑ i, ‖f i‖ := by simp [dLpNorm_eq_sum_norm']

omit [Fintype α]
variable [Finite α]

lemma dLinftyNorm_eq_iSup_norm (f : α → E) : ‖f‖_[∞] = ⨆ i, ‖f i‖ := by
  cases isEmpty_or_nonempty α <;> simp [dLpNorm, lpNorm_exponent_top_eq_essSup]

lemma norm_le_dLinftyNorm {i : α} : ‖f i‖ ≤ ‖f‖_[∞] := by
  rw [dLinftyNorm_eq_iSup_norm]; exact le_ciSup (f := fun i ↦ ‖f i‖) (Finite.bddAbove_range _) i

@[simp] lemma dLpNorm_eq_zero (hp : p ≠ 0) : ‖f‖_[p] = 0 ↔ f = 0 := by
  simp [dLpNorm, lpNorm_eq_zero .of_discrete hp, ae_eq_top.2]

@[simp] lemma dLpNorm_pos (hp : p ≠ 0) : 0 < ‖f‖_[p] ↔ f ≠ 0 :=
  lpNorm_nonneg.lt_iff_ne'.trans (dLpNorm_eq_zero hp).not

lemma dLpNorm_mono_real {g : α → ℝ} (h : ∀ x, ‖f x‖ ≤ g x) : ‖f‖_[p] ≤ ‖g‖_[p] :=
  lpNorm_mono_real .of_discrete h

omit [Finite α]
variable [Fintype α]

lemma dLpNorm_two_mul_sum_pow {ι : Type*} {n : ℕ} (hn : n ≠ 0) (s : Finset ι) (f : ι → α → ℂ) :
    ‖∑ i ∈ s, f i‖_[2 * n] ^ (2 * n) =
      ∑ x ∈ s ^^ n, ∑ y ∈ s ^^ n, ∑ a, (∏ i, conj (f (x i) a)) * ∏ i, f (y i) a :=
  calc
    _ = ∑ a, (‖∑ i ∈ s, f i a‖ : ℂ) ^ (2 * n) := by
      norm_cast
      rw [← dLpNorm_pow_eq_sum_norm (by positivity)]
      simp_rw [← Finset.sum_apply]
    _ = ∑ a, (∑ i ∈ s, conj (f i a)) ^ n * (∑ j ∈ s, f j a) ^ n := by
      simp_rw [pow_mul, ← Complex.conj_mul', mul_pow, map_sum]
    _ = _ := by simp_rw [sum_pow', sum_mul_sum, sum_comm (s := univ)]

end MeasureTheory

namespace Mathlib.Meta.Positivity
open Lean Meta Qq Function MeasureTheory

alias ⟨_, dLpNorm_pos_of_ne_zero⟩ := dLpNorm_pos

/-- The `positivity` extension which identifies expressions of the form `‖f‖_[p]`. -/
@[positivity ‖_‖_[_]] meta def evalDLpNorm : PositivityExt where eval {u} R _z _p e :=
  match _p with
  | none => pure .none
  | some _ => do
  match u, R, e with
  | 0, ~q(ℝ), ~q(@dLpNorm $α $E $instαmeas $instEnorm $p $f) =>
    assumeInstancesCommute
    try {
      let some pp := (← core q(inferInstance) (some q(inferInstance)) p).toNonzero | failure
      try
        let _pE ← synthInstanceQ q(PartialOrder $E)
        let _ ← synthInstanceQ q(Finite $α)
        let _ ← synthInstanceQ q(DiscreteMeasurableSpace $α)
        let some pf := (← core q(inferInstance) (some q(inferInstance)) f).toNonzero | failure
        return .positive q(@dLpNorm_pos_of_ne_zero $α _ _ _ _ _ _ _ $pp $pf)
      catch _ =>
        assumeInstancesCommute
        let some pf ← findLocalDeclWithType? q($f ≠ 0) | failure
        let pf : Q($f ≠ 0) := .fvar pf
        let _ ← synthInstanceQ q(Fintype $α)
        let _ ← synthInstanceQ q(DiscreteMeasurableSpace $α)
        return .positive q(dLpNorm_pos_of_ne_zero $pp $pf)
    } catch _ =>
      return .nonnegative q(dLpNorm_nonneg)
  | _ => throwError "not dLpNorm"

section Examples
section NormedAddCommGroup
variable [Fintype α] [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [PartialOrder E] {f : α → E}

example {p : ℝ≥0∞} (hp : p ≠ 0) (hf : f ≠ 0) : 0 < ‖f‖_[p] := by positivity
example {p : ℝ≥0∞} (hp : p ≠ 0) {f : α → ℝ} (hf : 0 < f) : 0 < ‖f‖_[p] := by positivity

end NormedAddCommGroup

section Complex
variable [Fintype α] [DiscreteMeasurableSpace α] {f : α → ℂ}

example {p : ℝ≥0∞} (hp : p ≠ 0) (hf : f ≠ 0) : 0 < ‖f‖_[p] := by positivity
example {p : ℝ≥0∞} (hp : p ≠ 0) {f : α → ℝ} (hf : 0 < f) : 0 < ‖f‖_[p] := by positivity

end Complex
end Examples
end Mathlib.Meta.Positivity

/-! ### Hölder inequality -/

namespace MeasureTheory
section Real
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Finite α] {p q : ℝ≥0}
  {f g : α → ℝ}

lemma dLpNorm_rpow (hp : p ≠ 0) (hq : q ≠ 0) (hf : 0 ≤ f) :
    ‖f ^ (q : ℝ)‖_[p] = ‖f‖_[p * q] ^ (q : ℝ) := by
  cases nonempty_fintype α
  refine rpow_left_injOn (NNReal.coe_ne_zero.2 hp) (by dsimp; positivity)
    (by dsimp; positivity) ?_
  dsimp
  rw [← rpow_mul (by positivity), ← mul_comm, ← ENNReal.coe_mul, ← NNReal.coe_mul,
    dLpNorm_rpow_eq_sum_norm hp, dLpNorm_rpow_eq_sum_norm (mul_ne_zero hq hp)]
  simp [abs_rpow_of_nonneg (hf _), ← rpow_mul]

lemma dLpNorm_pow (hp : p ≠ 0) {q : ℕ} (hq : q ≠ 0) (f : α → ℂ) :
    ‖f ^ q‖_[p] = ‖f‖_[p * q] ^ q := by
  cases nonempty_fintype α
  refine rpow_left_injOn (NNReal.coe_ne_zero.2 hp) (by dsimp; positivity)
    (by dsimp; positivity) ?_
  dsimp
  rw [← rpow_natCast_mul (by positivity), ← mul_comm, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    ← NNReal.coe_natCast, ← NNReal.coe_mul, dLpNorm_rpow_eq_sum_norm hp,
    dLpNorm_rpow_eq_sum_norm (by positivity)]
  simp [← rpow_natCast_mul]

lemma dL1Norm_rpow (hq : q ≠ 0) (hf : 0 ≤ f) : ‖f ^ (q : ℝ)‖_[1] = ‖f‖_[q] ^ (q : ℝ) := by
  simpa only [ENNReal.coe_one, one_mul] using dLpNorm_rpow one_ne_zero hq hf

lemma dL1Norm_pow {q : ℕ} (hq : q ≠ 0) (f : α → ℂ) : ‖f ^ q‖_[1] = ‖f‖_[q] ^ q := by
  simpa only [ENNReal.coe_one, one_mul] using dLpNorm_pow one_ne_zero hq f

end Real

section Hoelder
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Finite α] [RCLike 𝕜]
  {p q : ℝ≥0} {f g : α → 𝕜}

lemma dLpNorm_eq_dL1Norm_rpow (hp : p ≠ 0) (f : α → 𝕜) :
    ‖f‖_[p] = ‖fun a ↦ ‖f a‖ ^ (p : ℝ)‖_[1] ^ (p⁻¹ : ℝ) := by
  cases nonempty_fintype α
  simp [dLpNorm_eq_sum_norm hp, dL1Norm_eq_sum_norm, abs_rpow_of_nonneg]

lemma dLpNorm_rpow' {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hq : q ≠ 0) (f : α → 𝕜) :
    ‖f‖_[p] ^ (q : ℝ) = ‖(fun a ↦ ‖f a‖) ^ (q : ℝ)‖_[p / q] := by
  lift p to ℝ≥0 using hp
  simp only [ne_eq, ENNReal.coe_eq_zero] at hp₀
  rw [← ENNReal.coe_div hq, dLpNorm_rpow (div_ne_zero hp₀ hq) hq (fun _ ↦ norm_nonneg _),
    dLpNorm_norm .of_discrete, ← ENNReal.coe_mul, div_mul_cancel₀ _ hq]

end Hoelder

section
variable {α : Type*} {mα : MeasurableSpace α}

@[simp]
lemma RCLike.dLpNorm_coe_comp [RCLike 𝕜] (p) (f : α → ℝ) : ‖((↑) : ℝ → 𝕜) ∘ f‖_[p] = ‖f‖_[p] := by
  have hm : AEStronglyMeasurable (((↑) : ℝ → 𝕜) ∘ f) .count ↔ AEStronglyMeasurable f .count := by
    change AEStronglyMeasurable (fun x => (f x : 𝕜)) .count ↔ AEStronglyMeasurable f .count
    exact _root_.RCLike.isUniformEmbedding_ofReal.isEmbedding.aestronglyMeasurable_comp_iff
  have hn : eLpNorm (((↑) : ℝ → 𝕜) ∘ f) p .count = eLpNorm f p .count :=
    eLpNorm_rclikeOfReal_comp p f
  change lpNorm (((↑) : ℝ → 𝕜) ∘ f) p .count = lpNorm f p .count
  by_cases hf : AEStronglyMeasurable f .count
  · rw [← toReal_eLpNorm (hm.mpr hf), ← toReal_eLpNorm hf, hn]
  · simp only [lpNorm, hf, (mt hm.mp hf), if_false]

@[simp] lemma Complex.dLpNorm_coe_comp (p) (f : α → ℝ) : ‖((↑) : ℝ → ℂ) ∘ f‖_[p] = ‖f‖_[p] :=
  RCLike.dLpNorm_coe_comp ..

end
end MeasureTheory
end

/- Source module: AddCombi.Mathlib.Algebra.BigOperators.Ring.Finset -/
section
open scoped Indicator



namespace Finset
variable {α R : Type*} [Fintype α] [Semiring R]

@[simp] lemma sum_indicator_one (s : Finset α) : ∑ x, 𝟭_[(s : Set α), R] x = #s := by
  classical simp [Set.indicator_apply]

lemma card_eq_sum_indicator_one (s : Finset α) : #s = ∑ x, 𝟭_[(s : Set α)] x :=
  (sum_indicator_one _).symm

end Finset
end

/- Source module: APAP.Prereqs.Inner.Hoelder.Discrete -/
section
/-! # Inner product -/



open Finset Function MeasureTheory RCLike Real
open scoped ComplexConjugate ENNReal NNReal NNRat

variable {ι 𝕜 S : Type*} [Fintype ι]

namespace RCLike
variable [RCLike 𝕜] {mι : MeasurableSpace ι} [DiscreteMeasurableSpace ι] {f : ι → 𝕜}

@[simp] lemma wInner_one_self {_ : MeasurableSpace ι} [DiscreteMeasurableSpace ι] (f : ι → 𝕜) :
    ⟪f, f⟫_[𝕜] = ((‖f‖_[2] : ℝ) : 𝕜) ^ 2 := by
  simp_rw [← algebraMap.coe_pow]
  simp [dL2Norm_sq_eq_sum_norm, wInner_one_eq_sum]

set_option backward.isDefEq.respectTransparency false in
lemma dL1Norm_mul (f g : ι → 𝕜) : ‖f * g‖_[1] = ⟪fun i ↦ ‖f i‖, fun i ↦ ‖g i‖⟫_[ℝ] := by
  simp [wInner_one_eq_sum, dL1Norm_eq_sum_norm, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- **Cauchy-Schwarz inequality** -/
lemma wInner_one_le_dL2Norm_mul_dL2Norm (f g : ι → ℝ) : ⟪f, g⟫_[ℝ] ≤ ‖f‖_[2] * ‖g‖_[2] := by
  simpa [dL2Norm_eq_sum_norm, PiLp.norm_eq_of_L2, sqrt_eq_rpow, wInner_one_eq_inner]
    using real_inner_le_norm ((WithLp.equiv 2 _).symm f) _

end RCLike

/-! ### Hölder inequality -/

namespace MeasureTheory
section Real
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Fintype α] {p q : ℝ≥0∞}
  {f g : α → ℝ}

lemma dL1Norm_mul_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : ‖f * g‖_[1] = ⟪f, g⟫_[ℝ] := by
  convert dL1Norm_mul f g using 2 <;> ext a <;> refine (norm_of_nonneg ?_).symm; exacts [hf _, hg _]

set_option backward.isDefEq.respectTransparency false in
/-- **Hölder's inequality**, binary case. -/
lemma wInner_one_le_dLpNorm_mul_dLpNorm (p q : ℝ≥0∞) [p.HolderConjugate q] :
    ⟪f, g⟫_[ℝ] ≤ ‖f‖_[p] * ‖g‖_[q] := by
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hwInner : ⟪f, g⟫_[ℝ] = ∑ i, f i * g i := by simp [wInner_one_eq_sum, mul_comm]
  have hfg i : f i * g i ≤ ‖f i‖ * ‖g i‖ :=
    (le_abs_self _).trans_eq (by rw [abs_mul]; simp [Real.norm_eq_abs])
  obtain rfl | hpi := eq_or_ne p ∞
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    simp only [hwInner, dL1Norm_eq_sum_norm, norm_eq_abs, dLinftyNorm_eq_iSup_norm, mul_sum]
    gcongr ∑ _, ?_ with i
    grw [le_abs_self (_ * _), abs_mul, ← le_ciSup (Finite.bddAbove_range _)]
  obtain rfl | hqi := eq_or_ne q ∞
  · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
    simp only [hwInner, dL1Norm_eq_sum_norm, norm_eq_abs, dLinftyNorm_eq_iSup_norm, sum_mul]
    gcongr ∑ _, ?_ with i
    grw [le_abs_self (_ * _), abs_mul, ← le_ciSup (Finite.bddAbove_range _)]
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpi
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqi
  have hreal : Real.HolderConjugate p.toReal q.toReal := by
    simpa using ENNReal.HolderTriple.toReal (p := p) (q := q) (r := 1) hpr hqr
  rw [hwInner, dLpNorm_eq_sum_norm' hp0 hpi, dLpNorm_eq_sum_norm' hq0 hqi]
  simpa using Real.inner_le_Lp_mul_Lq Finset.univ f g hreal

/-- **Hölder's inequality**, binary case. -/
lemma abs_wInner_one_le_dLpNorm_mul_dLpNorm [p.HolderConjugate q] (f g : α → ℝ) :
    |⟪f, g⟫_[ℝ]| ≤ ‖f‖_[p] * ‖g‖_[q] :=
  (abs_wInner_le zero_le_one).trans <| (wInner_one_le_dLpNorm_mul_dLpNorm p q).trans_eq <| by
    simp_rw [dLpNorm_abs .of_discrete]

end Real

section Hoelder
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Fintype α] [RCLike 𝕜]
  {p q r : ℝ≥0∞} {f g : α → 𝕜}

set_option backward.isDefEq.respectTransparency false in
lemma norm_wInner_one_le (f g : α → 𝕜) : ‖⟪f, g⟫_[𝕜]‖ ≤ ⟪fun a ↦ ‖f a‖, fun a ↦ ‖g a‖⟫_[ℝ] := by
  grw [wInner_one_eq_sum, norm_sum_le]; simp [wInner_one_eq_sum]

/-- **Hölder's inequality**, binary case. -/
lemma norm_wInner_one_le_dLpNorm_mul_dLpNorm (p q : ℝ≥0∞) [p.HolderConjugate q] :
    ‖⟪f, g⟫_[𝕜]‖ ≤ ‖f‖_[p] * ‖g‖_[q] :=
  calc
    _ ≤ ⟪fun a ↦ ‖f a‖, fun a ↦ ‖g a‖⟫_[ℝ] := norm_wInner_one_le _ _
    _ ≤ ‖fun a ↦ ‖f a‖‖_[p] * ‖fun a ↦ ‖g a‖‖_[q] := wInner_one_le_dLpNorm_mul_dLpNorm _ _
    _ = ‖f‖_[p] * ‖g‖_[q] := by simp_rw [dLpNorm_norm .of_discrete]

omit [Fintype α]
variable [Finite α]

/-- **Hölder's inequality**, binary case. -/
lemma dLpNorm_mul_le (p q : ℝ≥0∞) [p.HolderTriple q r] : ‖f * g‖_[r] ≤ ‖f‖_[p] * ‖g‖_[q] := by
  cases nonempty_fintype α
  change lpNorm (f * g) r .count ≤ lpNorm f p .count * lpNorm g q .count
  have hfg : AEStronglyMeasurable (f * g) .count := .of_discrete
  have hf : AEStronglyMeasurable f .count := .of_discrete
  have hg : AEStronglyMeasurable g .count := .of_discrete
  grw [← toReal_eLpNorm hfg, ← toReal_eLpNorm hf, ← toReal_eLpNorm hg,
    ← ENNReal.toReal_mul, ← eLpNorm_mul_le_mul_eLpNorm (r := r) .of_discrete .of_discrete]
  exact (ENNReal.mul_lt_top eLpNorm_lt_top_of_finite eLpNorm_lt_top_of_finite).ne

/-- **Hölder's inequality**, finitary case. -/
lemma dLpNorm_prod_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {p : ι → ℝ≥0} (hp : ∀ i, p i ≠ 0)
    (q : ℝ≥0) (hpq : ∑ i ∈ s, ((p i)⁻¹ : ℝ≥0∞) = (q : ℝ≥0∞)⁻¹) (f : ι → α → 𝕜) :
    ‖∏ i ∈ s, f i‖_[q] ≤ ∏ i ∈ s, ‖f i‖_[p i] := by
  induction s using Finset.cons_induction generalizing q with
  | empty => cases not_nonempty_empty hs
  | cons i s hi ih =>
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simp only [sum_cons, sum_empty, add_zero, inv_inj] at hpq
      simp [← hpq]
    simp_rw [prod_cons]
    rw [sum_cons, ← inv_inv (∑ _ ∈ _, _)] at hpq
    have : ENNReal.HolderTriple (p i) ↑(∑ i ∈ s, (p i)⁻¹)⁻¹ q := ⟨by
      simpa [ENNReal.coe_inv (by simpa [hp] :
        (∑ j ∈ s, (p j)⁻¹ : ℝ≥0) ≠ 0), ENNReal.coe_inv, hp] using hpq⟩
    grw [dLpNorm_mul_le (p i) ↑(∑ i ∈ s, (p i)⁻¹)⁻¹, ih hs]
    rw [← ENNReal.coe_inv, inv_inv]
    · push_cast
      congr! with i
      exact (ENNReal.coe_inv <| hp _).symm
    · simpa [hp]

end Hoelder
end MeasureTheory
end

/- Source module: APAP.Prereqs.Inner.Hoelder.Compact -/
section
/-! # Inner product -/



open Finset hiding card
open Fintype (card)
open Function MeasureTheory RCLike Real
open scoped BigOperators ComplexConjugate ENNReal NNReal NNRat

variable {ι κ 𝕜 : Type*} [Fintype ι]

namespace RCLike
variable [RCLike 𝕜] {mι : MeasurableSpace ι} [DiscreteMeasurableSpace ι] {f : ι → 𝕜}

@[simp] lemma wInner_cWeight_self (f : ι → 𝕜) :
    ⟪f, f⟫ₙ_[𝕜] = ((‖f‖ₙ_[2] : ℝ) : 𝕜) ^ 2 := by
  simp_rw [← algebraMap.coe_pow]
  simp [cL2Norm_sq_eq_expect_norm, wInner_cWeight_eq_expect]

set_option backward.isDefEq.respectTransparency false in
lemma cL1Norm_mul (f g : ι → 𝕜) : ‖f * g‖ₙ_[1] = ⟪fun i ↦ ‖f i‖, fun i ↦ ‖g i‖⟫ₙ_[ℝ] := by
  simp [wInner_cWeight_eq_expect, cL1Norm_eq_expect_norm, mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- **Cauchy-Schwarz inequality** -/
lemma wInner_cWeight_le_cL2Norm_mul_cL2Norm (f g : ι → ℝ) : ⟪f, g⟫ₙ_[ℝ] ≤ ‖f‖ₙ_[2] * ‖g‖ₙ_[2] := by
  simp only [wInner_cWeight_eq_smul_wInner_one, ← NNRat.cast_smul_eq_nnqsmul ℝ≥0, NNRat.cast_inv,
    NNRat.cast_natCast, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast, smul_eq_mul,
    cL2Norm_eq_expect_norm, expect, card_univ, norm_eq_abs, sq_abs]
  rw [mul_rpow, mul_rpow, mul_mul_mul_comm, ← sq, ← rpow_two, rpow_inv_rpow]
  any_goals positivity
  gcongr
  simpa [dL2Norm_eq_sum_norm] using wInner_one_le_dL2Norm_mul_dL2Norm f g

end RCLike

/-! ### Hölder inequality -/

namespace MeasureTheory

section Hoelder
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Fintype α] [RCLike 𝕜]
  {p q r : ℝ≥0∞} {f g : α → 𝕜}

omit [Fintype α]
variable [Finite α]

/-- **Hölder's inequality**, binary case. -/
lemma cLpNorm_mul_le (p q : ℝ≥0∞) (_hr₀ : r ≠ 0) [hpqr : ENNReal.HolderTriple p q r] :
    ‖f * g‖ₙ_[r] ≤ ‖f‖ₙ_[p] * ‖g‖ₙ_[q] := by
  cases nonempty_fintype α
  set μ := ProbabilityTheory.uniformOn (Set.univ : Set α) with hμ_def
  have hμfin : IsFiniteMeasure μ := by rw [hμ_def]; infer_instance
  have hm_r : MemLp (f * g) r μ := MemLp.of_discrete
  have hm_p : MemLp f p μ := MemLp.of_discrete
  have hm_q : MemLp g q μ := MemLp.of_discrete
  have hbd : ∀ᵐ x ∂μ, ‖f x * g x‖₊ ≤ (1 : NNReal) * ‖f x‖₊ * ‖g x‖₊ :=
    .of_forall fun x ↦ by rw [one_mul]; exact nnnorm_mul_le _ _
  have key : eLpNorm (fun x ↦ f x * g x) r μ
      ≤ ((1 : NNReal) : ℝ≥0∞) * eLpNorm f p μ * eLpNorm g q μ :=
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm hm_p.aestronglyMeasurable
      hm_q.aestronglyMeasurable (· * ·) 1 hbd
  change lpNorm _ _ μ ≤ lpNorm _ _ μ * lpNorm _ _ μ
  rw [← toReal_eLpNorm hm_r.aestronglyMeasurable, ← toReal_eLpNorm hm_p.aestronglyMeasurable,
    ← toReal_eLpNorm hm_q.aestronglyMeasurable, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top hm_p.eLpNorm_ne_top hm_q.eLpNorm_ne_top
  · simpa [Pi.mul_def] using key

end Hoelder

section Real
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Fintype α] {p q : ℝ≥0}
  {f g : α → ℝ}

lemma cL1Norm_mul_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : ‖f * g‖ₙ_[1] = ⟪f, g⟫ₙ_[ℝ] := by
  convert cL1Norm_mul f g using 2 <;> ext a <;> refine (norm_of_nonneg ?_).symm; exacts [hf _, hg _]

/-- **Hölder's inequality**, binary case. -/
lemma wInner_cWeight_le_cLpNorm_mul_cLpNorm (p q : ℝ≥0∞) [p.HolderConjugate q] :
    ⟪f, g⟫ₙ_[ℝ] ≤ ‖f‖ₙ_[p] * ‖g‖ₙ_[q] := by
  -- Step 1: `⟪f, g⟫ₙ_[ℝ] ≤ ⟪|f|, |g|⟫ₙ_[ℝ]` (dominate by absolute value)
  have h_abs : ⟪f, g⟫ₙ_[ℝ] ≤ ⟪fun i ↦ |f i|, fun i ↦ |g i|⟫ₙ_[ℝ] := by
    simp_rw [wInner_cWeight_eq_expect]
    refine expect_le_expect fun i _ ↦ ?_
    exact (le_abs_self _).trans (abs_mul _ _).le
  refine h_abs.trans ?_
  -- Step 2: Now both arguments are nonneg; the target becomes the Hölder inequality
  -- `⟪|f|, |g|⟫ₙ_[ℝ] ≤ ‖|f|‖ₙ_[p] * ‖|g|‖ₙ_[q]` which we rewrite back to f, g using
  -- `cLpNorm_abs` / `cLpNorm_fun_abs`.
  have hfabs : ‖fun i ↦ |f i|‖ₙ_[p] = ‖f‖ₙ_[p] := by
    simpa using cLpNorm_fun_abs (f := f) (p := p) .of_discrete
  have hgabs : ‖fun i ↦ |g i|‖ₙ_[q] = ‖g‖ₙ_[q] := by
    simpa using cLpNorm_fun_abs (f := g) (p := q) .of_discrete
  rw [← hfabs, ← hgabs]
  rw [show ⟪fun i ↦ |f i|, fun i ↦ |g i|⟫ₙ_[ℝ]
        = ‖(fun i ↦ |f i|) * (fun i ↦ |g i|)‖ₙ_[1] from
        (cL1Norm_mul_of_nonneg (f := fun i ↦ |f i|) (g := fun i ↦ |g i|)
          (fun i ↦ abs_nonneg _) (fun i ↦ abs_nonneg _)).symm]
  exact cLpNorm_mul_le p q one_ne_zero

/-- **Hölder's inequality**, binary case. -/
lemma abs_wInner_cWeight_le_dLpNorm_mul_dLpNorm (p q : ℝ≥0∞) [p.HolderConjugate q] :
    |⟪f, g⟫ₙ_[ℝ]| ≤ ‖f‖ₙ_[p] * ‖g‖ₙ_[q] :=
  (abs_wInner_le fun _ ↦ by dsimp; positivity).trans <|
    (wInner_cWeight_le_cLpNorm_mul_cLpNorm p q).trans_eq <| by simp [cLpNorm_abs .of_discrete]

end Real

section Hoelder
variable {α : Type*} {mα : MeasurableSpace α} [DiscreteMeasurableSpace α] [Fintype α] [RCLike 𝕜]
  {p q r : ℝ≥0∞} {f g : α → 𝕜}

set_option backward.isDefEq.respectTransparency false in
lemma norm_wInner_cWeight_le (f g : α → 𝕜) :
    ‖⟪f, g⟫ₙ_[𝕜]‖₊ ≤ ⟪fun a ↦ ‖f a‖, fun a ↦ ‖g a‖⟫ₙ_[ℝ] := by
  simpa [wInner_cWeight_eq_expect, norm_mul, mul_comm]
    using norm_expect_le (K := ℝ) (f := fun i ↦ conj (f i) * g i)

/-- **Hölder's inequality**, binary case. -/
lemma norm_wInner_cWeight_le_dLpNorm_mul_dLpNorm (p q : ℝ≥0∞) [p.HolderConjugate q] :
    ‖⟪f, g⟫ₙ_[𝕜]‖₊ ≤ ‖f‖ₙ_[p] * ‖g‖ₙ_[q] :=
  calc
    _ ≤ ⟪fun a ↦ ‖f a‖, fun a ↦ ‖g a‖⟫ₙ_[ℝ] := norm_wInner_cWeight_le _ _
    _ ≤ ‖fun a ↦ ‖f a‖‖ₙ_[p] * ‖fun a ↦ ‖g a‖‖ₙ_[q] := wInner_cWeight_le_cLpNorm_mul_cLpNorm _ _
    _ = ‖f‖ₙ_[p] * ‖g‖ₙ_[q] := by simp_rw [cLpNorm_norm .of_discrete]

omit [Fintype α] in
/-- **Hölder's inequality**, binary case. -/
lemma cL1Norm_mul_le [Finite α] (p q : ℝ≥0∞) [hpq : ENNReal.HolderConjugate p q] :
    ‖f * g‖ₙ_[1] ≤ ‖f‖ₙ_[p] * ‖g‖ₙ_[q] := cLpNorm_mul_le _ _ one_ne_zero

omit [Fintype α] in
/-- **Hölder's inequality**, finitary case. -/
lemma cLpNorm_prod_le [Finite α] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {p : ι → ℝ≥0} (hp : ∀ i, p i ≠ 0)
    (q : ℝ≥0) (hpq : ∑ i ∈ s, ((p i)⁻¹ : ℝ≥0∞) = (q : ℝ≥0∞)⁻¹) (f : ι → α → 𝕜) :
    ‖∏ i ∈ s, f i‖ₙ_[q] ≤ ∏ i ∈ s, ‖f i‖ₙ_[p i] := by
  induction hs using Finset.Nonempty.cons_induction generalizing q with
  | singleton => simp_all
  | cons i s hi hs ih =>
  simp_rw [prod_cons]
  rw [sum_cons, ← inv_inv (∑ _ ∈ _, _)] at hpq
  have : ENNReal.HolderTriple (p i) ↑(∑ i ∈ s, (p i)⁻¹)⁻¹ q := ⟨by
    simpa [ENNReal.coe_inv (by simpa [hp] :
      (∑ j ∈ s, (p j)⁻¹ : ℝ≥0) ≠ 0), ENNReal.coe_inv, hp] using hpq⟩
  grw [cLpNorm_mul_le (p i) ↑(∑ i ∈ s, (p i)⁻¹)⁻¹ , ih]
  · rw [← ENNReal.coe_inv, inv_inv]
    · push_cast
      congr! with i
      exact (ENNReal.coe_inv <| hp _).symm
    · simpa [hp]
  · norm_cast
    rintro rfl
    simp [hp] at hpq

end Hoelder
end MeasureTheory
end

/- Source module: APAP.Prereqs.FourierTransform.Discrete -/
section
/-!
# Discrete Fourier transform

This file defines the discrete Fourier transform and shows the Parseval-Plancherel identity and
Fourier inversion formula for it.
-/



open AddChar Finset Fintype Function MeasureTheory RCLike
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Indicator NNReal translate

variable {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℂ} {ψ : AddChar G ℂ} {n : ℕ}

/-- The discrete Fourier transform. -/
noncomputable def dft (f : G → ℂ) : AddChar G ℂ → ℂ := fun ψ ↦ ⟪ψ, f⟫_[ℂ]

lemma dft_apply (f : G → ℂ) (ψ : AddChar G ℂ) : dft f ψ = ⟪ψ, f⟫_[ℂ] := rfl

/-- A special case of the **Hausdorff-Young inequality** for the discrete Fourier transform. -/
lemma norm_dft_le_dL1Norm [MeasurableSpace G] [DiscreteMeasurableSpace G] (f : G → ℂ)
    (ψ : AddChar G ℂ) : ‖dft f ψ‖ ≤ ‖f‖_[1] := by
  grw [dft_apply, norm_wInner_one_le_dLpNorm_mul_dLpNorm ∞ 1, dLinftyNorm_eq_iSup_norm]
  simp [AddChar.norm_apply]

/-- A special case of the **Hausdorff-Young inequality** for the discrete Fourier transform. -/
lemma cLinftyNorm_dft_le_dL1Norm [MeasurableSpace G] [DiscreteMeasurableSpace G] (f : G → ℂ) :
    ‖dft f‖ₙ_[∞] ≤ ‖f‖_[1] := by
  rw [cLpNorm_exponent_top_eq_essSup]; exact ciSup_le fun ψ ↦ norm_dft_le_dL1Norm f ψ

@[simp] lemma dft_zero : dft (0 : G → ℂ) = 0 := by ext; simp [dft_apply]

@[simp] lemma dft_add (f g : G → ℂ) : dft (f + g) = dft f + dft g := by
  ext; simp [wInner_add_right, dft_apply]

@[simp] lemma dft_neg (f : G → ℂ) : dft (-f) = - dft f := by ext; simp [dft_apply]

@[simp] lemma dft_sub (f g : G → ℂ) : dft (f - g) = dft f - dft g := by
  ext; simp [wInner_sub_right, dft_apply]

@[simp] lemma dft_const (a : ℂ) (hψ : ψ ≠ 0) : dft (const G a) ψ = 0 := by
  simp only [dft_apply, wInner_one_eq_sum, inner_apply', const_apply, ← sum_mul, ← map_sum,
    sum_eq_zero_iff_ne_zero.2 hψ, map_zero, zero_mul]

@[simp]
lemma dft_smul {𝕝 : Type*} [CommSemiring 𝕝] [StarRing 𝕝] [Algebra 𝕝 ℂ] [StarModule 𝕝 ℂ]
    [IsScalarTower 𝕝 ℂ ℂ] (c : 𝕝) (f : G → ℂ) : dft (c • f) = c • dft f := by
  ext; simp [wInner_smul_right, dft_apply]

/-- **Parseval-Plancherel identity** for the discrete Fourier transform. -/
@[simp] lemma wInner_cWeight_dft (f g : G → ℂ) : ⟪dft f, dft g⟫ₙ_[ℂ] = ⟪f, g⟫_[ℂ] := by
  classical
  unfold dft
  simp_rw [wInner_one_eq_sum, wInner_cWeight_eq_expect, inner_apply', map_sum, map_mul,
    starRingEnd_self_apply, sum_mul, mul_sum, expect_sum_comm, mul_mul_mul_comm _ (conj <| f _),
    ← expect_mul, ← AddChar.inv_apply_eq_conj, ← map_neg_eq_inv, ← map_add_eq_mul,
    AddChar.expect_apply_eq_ite, add_neg_eq_zero, boole_mul, Fintype.sum_ite_eq]

/-- **Parseval-Plancherel identity** for the discrete Fourier transform. -/
@[simp] lemma cL2Norm_dft [MeasurableSpace G] [DiscreteMeasurableSpace G] (f : G → ℂ) :
    ‖dft f‖ₙ_[2] = ‖f‖_[2] := by
  refine (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).1 <| Complex.ofReal_injective ?_
  push_cast
  simpa [cLpNorm, dLpNorm, RCLike.wInner_cWeight_self, wInner_one_self] using wInner_cWeight_dft f f

/-- **Fourier inversion** for the discrete Fourier transform. -/
lemma dft_inversion (f : G → ℂ) (a : G) : 𝔼 ψ, dft f ψ * ψ a = f a := by
  classical
  simp_rw [dft, wInner_one_eq_sum, inner_apply', sum_mul, expect_sum_comm, mul_right_comm _ (f _),
    ← expect_mul, ← AddChar.inv_apply_eq_conj, inv_mul_eq_div, ← map_sub_eq_div,
    AddChar.expect_apply_eq_ite, sub_eq_zero, boole_mul, Fintype.sum_ite_eq]

@[simp] lemma expect_dft (f : G → ℂ) : 𝔼 ψ : AddChar G ℂ, dft f ψ = f 0 := by
  simpa using dft_inversion f 0

/-- **Fourier inversion** for the discrete Fourier transform. -/
lemma dft_inversion' (f : G → ℂ) : 𝔼 ψ, dft f ψ • ⇑ψ = f := by ext; simpa using dft_inversion f _

lemma dft_dft_doubleDualEmb (f : G → ℂ) (a : G) :
    dft (dft f) (doubleDualEmb a) = card G * f (-a) := by
  simp only [← dft_inversion f (-a), dft_apply, wInner_one_eq_sum, inner_apply,
    map_neg_eq_inv, AddChar.inv_apply_eq_conj, doubleDualEmb_apply, ← Fintype.card_mul_expect,
    AddChar.card_eq]

lemma dft_dft (f : G → ℂ) : dft (dft f) = card G * f ∘ doubleDualEquiv.symm ∘ Neg.neg :=
  funext fun a ↦ by
    simp_rw [Pi.mul_apply, Function.comp_apply, map_neg, Pi.natCast_apply, ← dft_dft_doubleDualEmb,
      doubleDualEmb_doubleDualEquiv_symm_apply]

lemma dft_injective : Injective (dft : (G → ℂ) → AddChar G ℂ → ℂ) := fun f g h ↦
  funext fun a ↦ (dft_inversion _ _).symm.trans <| by rw [h, dft_inversion]

lemma dft_inv (ψ : AddChar G ℂ) (hf : IsSelfAdjoint f) : dft f ψ⁻¹ = conj (dft f ψ) := by
  simp_rw [dft_apply, wInner_one_eq_sum, inner_apply, map_sum, AddChar.inv_apply', map_mul,
    AddChar.inv_apply_eq_conj, Complex.conj_conj, (hf.apply _).conj_eq]

@[simp]
lemma dft_conj (f : G → ℂ) (ψ : AddChar G ℂ) : dft (conj f) ψ = conj (dft f ψ⁻¹) := by
  simp only [dft_apply, wInner_one_eq_sum, inner_apply, map_sum, map_mul, ← inv_apply',
    ← inv_apply_eq_conj, inv_inv, Pi.conj_apply]

lemma dft_conjneg_apply (f : G → ℂ) (ψ : AddChar G ℂ) : dft (conjneg f) ψ = conj (dft f ψ) := by
  simp only [dft_apply, wInner_one_eq_sum, inner_apply, conjneg_apply, map_sum, map_mul,
    RCLike.conj_conj]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun i ↦ ?_
  simp only [Equiv.neg_apply, ← inv_apply_eq_conj, ← inv_apply', inv_apply]

@[simp]
lemma dft_conjneg (f : G → ℂ) : dft (conjneg f) = conj (dft f) := funext <| dft_conjneg_apply _

lemma dft_comp_neg_apply (f : G → ℂ) (ψ : AddChar G ℂ) :
    dft (fun x ↦ f (-x)) ψ = dft f (-ψ) := by
  rw [dft, dft, wInner_one_eq_sum, wInner_one_eq_sum]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (by simp)

@[simp] lemma dft_balance (f : G → ℂ) (hψ : ψ ≠ 0) : dft (balance f) ψ = dft f ψ := by
  simp only [balance, Pi.sub_apply, dft_sub, dft_const _ hψ, sub_zero]

@[simp] lemma dft_trivChar [DecidableEq G] : dft (trivChar : G → ℂ) = 1 := by
  ext; simp [trivChar_apply, dft_apply, wInner_one_eq_sum]

@[simp] lemma dft_one : dft (1 : G → ℂ) = card G • trivChar :=
  dft_injective <| by classical rw [dft_smul, dft_trivChar, dft_dft, Pi.one_comp, nsmul_eq_mul]

@[simp] lemma dft_indicator_one_zero (A : Finset G) : dft 𝟭_[(A : Set G)] 0 = #A := by
  simp [dft_apply, wInner_one_eq_sum]

lemma expect_iInf_ker_eq_expect_ite {Δ : Set (AddChar G ℂ)}
    [DecidablePred (· ∈ AddSubgroup.closure Δ)] {V : AddSubgroup G} [Fintype V]
    (hV : V = ⨅ γ ∈ Δ, γ.toAddMonoidHom.ker) (f : G → ℂ) :
    𝔼 x ∈ Set.toFinset V, f x = 𝔼 ψ, if ψ ∈ AddSubgroup.closure Δ then dft f ψ else 0 := by
  rw [show (𝔼 x ∈ Set.toFinset V, f x) = 𝔼 x ∈ Set.toFinset V, 𝔼 ψ, dft f ψ * ψ x by
    congr! with x
    exact (dft_inversion f x).symm]
  rw [expect_comm]
  congr! with ψ
  split_ifs with hψ
  · rw [← mul_expect, AddChar.expect_iInf_ker_eq_one_of_mem_closure hV hψ, mul_one]
  · rw [← mul_expect, AddChar.expect_iInf_ker_eq_zero_of_not_mem_closure hV hψ, mul_zero]

lemma expect_iInf_ker_sub_map_zero_eq_expect_ite {Δ : Set (AddChar G ℂ)}
    [DecidablePred (· ∈ AddSubgroup.closure Δ)] {V : AddSubgroup G} [Fintype V]
    (hV : V = ⨅ γ ∈ Δ, γ.toAddMonoidHom.ker) (f : G → ℂ) :
    𝔼 x ∈ Set.toFinset V, f x - f 0 = 𝔼 ψ, if ψ ∈ AddSubgroup.closure Δ then 0 else -dft f ψ := by
  rw [expect_iInf_ker_eq_expect_ite hV f, ← expect_dft f, ← expect_sub_distrib]
  congr! 1 with ψ
  by_cases hψ : ψ ∈ AddSubgroup.closure Δ <;> simp [hψ]

variable [DecidableEq G]

lemma dft_ddconv_apply (f g : G → ℂ) (ψ : AddChar G ℂ) : dft (f ∗ᵈ g) ψ = dft f ψ * dft g ψ := by
  simp_rw [dft, wInner_one_eq_sum, inner_apply, ddconv_eq_sum_sub', mul_sum, sum_mul,
    ← sum_product', univ_product_univ]
  refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans <|
    ((Equiv.refl _).prodShear Equiv.subRight).trans <| Equiv.prodComm _ _)  _ _ fun (a, b) ↦ ?_
  simp [mul_mul_mul_comm, ← map_mul, ← map_add_eq_mul]

lemma dft_dddconv_apply (f g : G → ℂ) (ψ : AddChar G ℂ) :
    dft (f ○ᵈ g) ψ = dft f ψ * conj (dft g ψ) := by
  rw [← ddconv_conjneg, dft_ddconv_apply, dft_conjneg_apply]

@[simp]
lemma dft_ddconv (f g : G → ℂ) : dft (f ∗ᵈ g) = dft f * dft g := funext <| dft_ddconv_apply _ _

@[simp]
lemma dft_dddconv (f g : G → ℂ) : dft (f ○ᵈ g) = dft f * conj (dft g) :=
  funext <| dft_dddconv_apply _ _

@[simp] lemma dft_iterConv (f : G → ℂ) : ∀ n, dft (f ∗ᵈ^ n) = dft f ^ n
  | 0 => dft_trivChar
  | n + 1 => by simp [iterConv_succ, pow_succ, dft_iterConv]

@[simp] lemma dft_iterConv_apply (f : G → ℂ) (n : ℕ) (ψ : AddChar G ℂ) :
    dft (f ∗ᵈ^ n) ψ = dft f ψ ^ n := congr_fun (dft_iterConv _ _) _
end

/- Source module: APAP.Mathlib.Algebra.Star.SelfAdjoint -/
section
open scoped ComplexConjugate Indicator

variable {ι α R : Type*}

section Semiring
variable [Semiring R] [StarRing R]

lemma isSelfAdjoint_indicator_one (s : Set α) : IsSelfAdjoint 𝟭_[s, R] :=
  Pi.isSelfAdjoint.2 fun g ↦ by classical rw [Set.indicator_apply]; split_ifs <;> simp

end Semiring
end

/- Source module: AddCombi.Mathlib.Algebra.GroupWithZero.Indicator -/
section
open scoped Indicator

variable {F α β M₀ N₀ : Type*}

namespace Set
variable [MonoidWithZero M₀] [MonoidWithZero N₀] {s : Set α}

lemma indicator_one_inter_apply (s t : Set α) (x : α) : 𝟭_[s ∩ t, M₀] x = 𝟭_[s] x * 𝟭_[t] x := by
  classical simp [indicator_apply, ← ite_and, and_comm]

lemma indicator_one_inter (s t : Set α) : 𝟭_[s ∩ t, M₀] = 𝟭_[s] * 𝟭_[t] :=
  funext <| indicator_one_inter_apply _ _

lemma map_indicator_one [FunLike F M₀ N₀] [MonoidWithZeroHomClass F M₀ N₀] (f : F) (s : Set α)
    (x : α) : f (𝟭_[s] x) = 𝟭_[s] x := by classical exact MonoidWithZeroHom.map_ite_one_zero ..

variable (M₀) in
@[simp] lemma indicator_one_image (e : α ≃ β) (s : Set α) (b : β) :
    𝟭_[e '' s, M₀] b = 𝟭_[s] (e.symm b) := by classical simp [indicator_apply, ← e.eq_symm_apply]

variable [Nontrivial M₀] {a : α}

@[simp high] lemma indicator_one_apply_eq_zero : 𝟭_[s, M₀] a = 0 ↔ a ∉ s := by
  classical exact one_ne_zero.ite_eq_right_iff

lemma indicator_one_apply_ne_zero : 𝟭_[s, M₀] a ≠ 0 ↔ a ∈ s := by
  classical exact one_ne_zero.ite_ne_right_iff

@[simp high] lemma indicator_one_eq_zero : 𝟭_[s, M₀] = 0 ↔ s = ∅ := by
  simp [funext_iff, eq_empty_iff_forall_notMem]

lemma indicator_one_ne_zero : 𝟭_[s, M₀] ≠ 0 ↔ s.Nonempty := by simp [nonempty_iff_ne_empty]

variable (M₀) in
@[simp high] lemma support_indicator_one : 𝟭_[s, M₀].support = s := by
  ext; exact indicator_one_apply_ne_zero

end Set
end

/- Source module: APAP.Mathlib.Basic.Complex.Basic -/
section
open scoped Indicator

variable {α : Type*}

namespace Complex

@[simp, norm_cast] lemma ofReal_indicator_one (s : Set α) (x : α) : ↑(𝟭_[s, ℝ] x) = 𝟭_[s, ℂ] x :=
  Set.map_indicator_one ofRealHom ..

@[simp] lemma ofReal_comp_indicator_one (s : Set α) : (↑) ∘ 𝟭_[s, ℝ] = 𝟭_[s, ℂ] := by
  ext; exact ofReal_indicator_one ..

end Complex
end

/- Source module: APAP.Mathlib.Algebra.Star.Conjneg -/
section
open scoped ComplexConjugate Indicator

variable {G R : Type*}

section CommSemiring
variable [CommSemiring R] [StarRing R] [AddCommGroup G]

@[simp] lemma conjneg_indicator_one (s : Set G) : conjneg 𝟭_[s, R] = 𝟭_[-s] := by
  classical ext; simp [Set.indicator_apply]

end CommSemiring
end

/- Source module: AddCombi.Mathlib.Algebra.Star.Pi -/
section
open scoped ComplexConjugate Indicator



namespace Set
variable {α R : Type*} [CommSemiring R] [StarRing R]

@[simp] lemma conj_indicator_one_apply (s : Set α) (a : α) : conj (𝟭_[s, R] a) = 𝟭_[s] a := by
  classical simp [indicator_apply]

@[simp] lemma conj_indicator_one (s : Set α) : conj 𝟭_[s, R] = 𝟭_[s] := by ext; simp

end Set
end

/- Source module: APAP.Mathlib.Algebra.Group.Pointwise.Set.Basic -/
section
open scoped Pointwise Indicator



variable {G M₀ : Type*}

section OneZero
variable [One M₀] [Zero M₀] [Group G]

@[to_additive (dont_translate := M₀) (attr := simp) indicator_one_neg]
lemma indicator_one_inv (s : Set G) (a : G) : 𝟭_[s⁻¹, M₀] a = 𝟭_[s] a⁻¹ := by
  classical simp [Set.indicator_apply]

end OneZero
end

/- Source module: APAP.Prereqs.Mu -/
section
/-!
# Normalised indicator
-/

open Finset Function
open Fintype (card)
open scoped BigOperators ComplexConjugate Pointwise translate Indicator



variable {K L α G : Type*}

section DivisionSemiring
variable [DivisionSemiring K] [DivisionSemiring L] {s : Finset α}

/-- The normalised indicator_one of a set. -/
 noncomputable def mu (s : Finset α) : α → K := (#s : K)⁻¹ • 𝟭_[s]

scoped[mu] notation "μ " => mu
scoped[mu] notation "μ_[" K "] " => @mu K _ _

open scoped mu

lemma mu_apply [DecidableEq α] (x : α) : μ s x = (#s : K)⁻¹ * ite (x ∈ s) 1 0 := by
  simp [mu, Set.indicator_apply]

@[simp] lemma mu_empty : (μ ∅ : α → K) = 0 := by ext; simp [mu]

lemma map_mu (f : K →+* L) (s : Finset α) (x : α) : f (μ s x) = μ s x := by
  simp_rw [mu, Pi.smul_apply, smul_eq_mul, map_mul, Set.map_indicator_one, map_inv₀, map_natCast]

lemma mu_univ_eq_const [Fintype α] : μ_[K] (univ : Finset α) = const _ (card α : K)⁻¹ := by
  ext; simp [mu]

section Nontrivial
variable [CharZero K] {a : α}

@[simp] lemma mu_apply_eq_zero : μ_[K] s a = 0 ↔ a ∉ s := by
  classical
  simp only [mu_apply, mul_boole, ite_eq_right_iff, inv_eq_zero, Nat.cast_eq_zero, card_eq_zero]
  refine imp_congr_right fun ha ↦ ?_
  simp only [ne_empty_of_mem ha]

lemma mu_apply_ne_zero : μ_[K] s a ≠ 0 ↔ a ∈ s := mu_apply_eq_zero.not_left

@[simp] lemma mu_eq_zero : μ_[K] s = 0 ↔ s = ∅ := by
  simp [funext_iff, eq_empty_iff_forall_notMem]

lemma mu_ne_zero : μ_[K] s ≠ 0 ↔ s.Nonempty := mu_eq_zero.not.trans nonempty_iff_ne_empty.symm

variable (K)

@[simp] lemma support_mu (s : Finset α) : support (μ_[K] s) = s := by ext; simp

end Nontrivial

variable (K)

lemma card_smul_mu [CharZero K] (s : Finset α) : #s • μ_[K] s = 𝟭_[s] := by
  classical
  ext x : 1
  simp only [Pi.smul_apply, mu_apply, mul_ite, mul_one, mul_zero, smul_ite, nsmul_eq_mul,
    Set.indicator_apply, SetLike.mem_coe]
  split_ifs with h
  · have : s.Nonempty := ⟨_, h⟩
    simp [this.ne_empty]
  · simp

lemma card_smul_mu_apply [CharZero K] (s : Finset α) (x : α) : #s • μ_[K] s x = 𝟭_[s] x :=
  congr_fun (card_smul_mu K _) _

@[simp] lemma sum_mu [CharZero K] [Fintype α] (hs : s.Nonempty) : ∑ x, μ_[K] s x = 1 := by
  classical
  simpa [mu_apply] using mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.card_pos.ne')

section Group
variable [Group G] [MulAction G α] [DecidableEq α]

@[to_additive (dont_translate := K) (attr := simp)]
lemma mu_smul (g : G) (s : Finset α) (a : α) : μ_[K] (g • s) a = μ s (g⁻¹ • a) := by
  simp [mu_apply, inv_smul_mem_iff]

end Group

section Group
variable [Group α] [DecidableEq α]

@[to_additive (dont_translate := K) (attr := simp)]
lemma mu_inv (s : Finset α) (a : α) : μ_[K] s⁻¹ a = μ s a⁻¹ := by simp [mu]

end Group

lemma translate_mu [AddCommGroup G] [DecidableEq G] (a : G) (s : Finset G) :
    τ a (μ_[K] s) = μ (a +ᵥ s) := by
  ext; simp [mu_apply, ← neg_vadd_mem_iff, sub_eq_neg_add]

end DivisionSemiring

open scoped mu

section Semifield
variable (K) [Semifield K] {s : Finset G}

lemma expect_mu [CharZero K] [Fintype G] (hs : s.Nonempty) : 𝔼 x, μ_[K] s x = (card G : K)⁻¹ := by
  rw [expect, card_univ, sum_mu _ hs, NNRat.smul_one_eq_cast, NNRat.cast_inv, NNRat.cast_natCast]

variable [StarRing K]

@[simp] lemma conjneg_mu [AddCommGroup G] [DecidableEq G] (s : Finset G) :
    conjneg (μ_[K] s) = μ (-s) := by ext; simp [mu_apply]; split_ifs <;> simp

end Semifield

open scoped mu

section Semifield
variable (K) [Semifield K] [StarRing K] {s : Finset α}

@[simp] lemma conj_mu_apply (s : Finset α) (a : α) : conj (μ_[K] s a) = μ s a := by simp [mu]

@[simp] lemma conj_mu (s : Finset α) : conj (μ_[K] s) = μ s := by ext; simp

end Semifield

section LinearOrderedSemifield
variable [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] {s : Finset α}

@[simp] lemma mu_nonneg : 0 ≤ μ_[K] s := fun a ↦ by classical rw [mu_apply]; split_ifs <;> simp
@[simp] lemma mu_pos : 0 < μ_[K] s ↔ s.Nonempty := mu_nonneg.lt_iff_ne'.trans mu_ne_zero

protected alias ⟨_, Finset.Nonempty.mu_pos⟩ := mu_pos

end LinearOrderedSemifield

namespace Complex
variable (s : Finset α) (a : α)

@[simp, norm_cast] lemma ofReal_mu : ↑(μ_[ℝ] s a) = μ_[ℂ] s a := map_mu (algebraMap ℝ ℂ) ..
@[simp] lemma ofReal_comp_mu : (↑) ∘ μ_[ℝ] s = μ_[ℂ] s := funext <| ofReal_mu _

end Complex

namespace RCLike
variable {𝕜 : Type*} [RCLike 𝕜] (s : Finset α) (a : α)

@[simp, norm_cast] lemma coe_mu : ↑(μ_[ℝ] s a) = μ_[𝕜] s a := map_mu (algebraMap ℝ 𝕜) _ _
@[simp] lemma coe_comp_mu : (↑) ∘ μ_[ℝ] s = μ_[𝕜] s := funext <| coe_mu _

end RCLike

namespace NNReal
open scoped NNReal

@[simp, norm_cast]
lemma coe_mu (s : Finset α) (x : α) : ↑(μ_[ℝ≥0] s x) = μ_[ℝ] s x := map_mu NNReal.toRealHom _ _

@[simp] lemma coe_comp_mu (s : Finset α) : (↑) ∘ μ_[ℝ≥0] s = μ_[ℝ] s := funext <| coe_mu _

end NNReal

namespace Mathlib.Meta.Positivity
open Lean Meta Qq Function

-- private abbrev TypeFunction (α K : Type*) := α → K

-- private alias ⟨_, mu_pos_of_nonempty⟩ := mu_pos
-- #check indicator_one
-- /-- Extension for the `positivity` tactic: an indicator is nonnegative, and positive if its
-- support is nonempty. -/
-- @[positivity indicator_one _]
-- def evalindicator_one : PositivityExt where eval {u π} zπ pπ e := do
--   let u1 ← mkFreshLevelMVar
--   let u2 ← mkFreshLevelMVar
--   let _ : u =QL max u1 u2 := ⟨⟩
--   match π, e with
--   | ~q(TypeFunction.{u2, u1} $α $K), ~q(@indicator_one _ _ $instα $instβ $s) =>
--     let so : Option Q(Finset.Nonempty $s) ← do -- TODO: It doesn't complain if we make a typo?
--       try
--         let _fi ← synthInstanceQ q(Fintype $α)
--         let _no ← synthInstanceQ q(Nonempty $α)
--         match s with
--         | ~q(@univ _ $fi) => pure (some q(Finset.univ_nonempty (α := $α)))
--         | _ => pure none
--       catch _ => do
--         let .some fv ← findLocalDeclWithType? q(Finset.Nonempty $s) | pure none
--         pure (some (.fvar fv))
--     assumeInstancesCommute
--     match so with
--     | .some (fi : Q(Finset.Nonempty $s)) =>
--       try
--         let instβnontriv ← synthInstanceQ q(Nontrivial $K)
--         assumeInstancesCommute
--         return .positive q(Finset.Nonempty.indicator_one_pos $fi)
--       catch _ => return .nonnegative q(indicator_one_nonneg.{u, u_1})

--     | none => return .nonnegative q(indicator_one_nonneg.{u, u_1})
--   | _ => throwError "not Finset.indicator_one"

-- TODO: Fix

-- /-- Extension for the `positivity` tactic: multiplication is nonnegative/positive/nonzero if both
-- multiplicands are. -/
-- @[positivity]
-- unsafe def positivity_indicator_one : expr → tactic strictness
--   | e@q(@indicator_one $(α) $(K) $(hα) $(hβ) $(s)) ↦
--     (do
--         let p ← to_expr ``(Finset.Nonempty $(s)) >>= find_assumption
--         positive <$> mk_mapp `` indicator_one_pos_of_nonempty [α, K, none, none, none, none, p])
--       do
--       nonnegative <$> mk_mapp `` indicator_one_nonneg [α, K, none, none, s]
--   | e@q(@mu $(α) $(K) $(hβ) $(hα) $(s)) ↦
--     (do
--         let p ← to_expr ``(Finset.Nonempty $(s)) >>= find_assumption
--         positive <$> mk_app `` mu_pos_of_nonempty [p]) $>
--       nonnegative <$> mk_mapp `` mu_nonneg [α, K, none, none, s]
--   | e ↦ pp e >>= fail ∘ format.bracket "The expression `"
--       "` isn't of the form `𝟭_[s, K]` or `μ_[K] s`"

-- variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {s : Finset α}

-- example : 0 ≤ 𝟭_[s, K] := by positivity
-- example : 0 ≤ μ_[K] s := by positivity
-- example (hs : s.Nonempty) : 0 < 𝟭_[s, K] := by positivity
-- example (hs : s.Nonempty) : 0 < μ_[K] s := by positivity

end Mathlib.Meta.Positivity
end

/- Source module: APAP.Prereqs.Convolution.Discrete.Basic -/
section
/-!
# Convolution

This file defines several versions of the discrete convolution of functions.

## Main declarations

* `ddconv`: Discrete convolution of two functions
* `dddconv`: Discrete difference convolution of two functions
* `iterConv`: Iterated convolution of a function

## Notation

* `f ∗ᵈ g`: Convolution
* `f ○ᵈ g`: Difference convolution
* `f ∗ᵈ^ n`: Iterated convolution

## Notes

Some lemmas could technically be generalised to a non-commutative semiring domain. Doesn't seem very
useful given that the codomain in applications is either `ℝ`, `ℝ≥0` or `ℂ`.

Similarly we could drop the commutativity assumption on the domain, but this is unneeded at this
point in time.

## TODO

Multiplicativise? Probably ugly and not very useful.
-/



local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

open Finset Fintype Function
open scoped BigOperators ComplexConjugate NNReal Pointwise translate Indicator mu

variable {G R γ : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-!
### Convolution of functions

In this section, we define the convolution `f ∗ᵈ g` and difference convolution `f ○ᵈ g` of functions
`f g : G → R`, and show how they interact.
-/

section CommSemiring
variable [CommSemiring R] {f g : G → R}

lemma indicator_one_ddconv_indicator_one_eq_sum (s t : Finset G) (a : G) :
    (𝟭_[s, R] ∗ᵈ 𝟭_[t]) a = #{x ∈ s ×ˢ t | x.1 + x.2 = a} := by
  simp only [ddconv_apply, Set.indicator_apply, ← ite_and, filter_comm, boole_mul, sum_boole]
  simp_rw [mem_coe, ← mem_product, filter_univ_mem]

lemma indicator_one_ddconv (s : Finset G) (f : G → R) : 𝟭_[s] ∗ᵈ f = ∑ a ∈ s, τ a f := by
  ext; simp [ddconv_eq_sum_sub', Set.indicator_apply]

lemma ddconv_indicator_one (f : G → R) (s : Finset G) : f ∗ᵈ 𝟭_[s] = ∑ a ∈ s, τ a f := by
  ext; simp [ddconv_eq_sum_sub, Set.indicator_apply]

lemma indicator_one_ddconv_indicator_one_eq_card_vadd_inter_neg (s t : Finset G) (a : G) :
    (𝟭_[s, R] ∗ᵈ 𝟭_[t]) a = #((-a +ᵥ s) ∩ -t) := by
  rw [← card_neg, neg_inter]
  simp [ddconv_indicator_one, Set.indicator_apply, inter_comm, ← filter_mem_eq_inter,
    ← neg_vadd_mem_iff, ← sub_eq_add_neg]

variable [StarRing R]

lemma indicator_one_dddconv_Set.indicator_apply (s t : Finset G) (a : G) :
    (𝟭_[s, R] ○ᵈ 𝟭_[t]) a = #{x ∈ s ×ˢ t | x.1 - x.2 = a} := by
  simp only [dddconv_apply, Set.indicator_apply, ← ite_and, filter_comm, boole_mul, sum_boole,
    apply_ite conj, map_one, map_zero, Pi.conj_apply]
  simp_rw [mem_coe, ← mem_product, filter_univ_mem]

lemma indicator_one_dddconv (s : Finset G) (f : G → R) : 𝟭_[s] ○ᵈ f = ∑ a ∈ s, τ a (conjneg f) := by
  ext; simp [dddconv_eq_sum_sub', Set.indicator_apply]

lemma dddconv_indicator_one_eq_sum (f : G → R) (s : Finset G) :
    f ○ᵈ 𝟭_[s] = ∑ a ∈ s, τ (-a) f := by
  ext; simp [dddconv_eq_sum_add, Set.indicator_apply]

lemma dddconv_indicator_one (f : G → R) (s : Finset G) : f ○ᵈ 𝟭_[s] = f ∗ᵈ 𝟭_[-s] := by
  rw [← ddconv_conjneg]
  simp

end CommSemiring

section Semifield
variable [Semifield R]

@[simp] lemma mu_univ_ddconv_mu_univ : μ_[R] (univ : Finset G) ∗ᵈ μ univ = μ univ := by
  ext; cases eq_or_ne (card G : R) 0 <;> simp [mu_apply, ddconv_eq_sum_add, card_univ, *]

lemma mu_ddconv (s : Finset G) (f : G → R) : μ s ∗ᵈ f = (#s : R)⁻¹ • ∑ a ∈ s, τ a f := by
  simp [mu, indicator_one_ddconv, smul_ddconv]

lemma ddconv_mu (f : G → R) (s : Finset G) : f ∗ᵈ μ s = (#s : R)⁻¹ • ∑ a ∈ s, τ a f := by
  simp [mu, ddconv_indicator_one, ddconv_smul]

variable [StarRing R]

@[simp] lemma mu_univ_dddconv_mu_univ : μ_[R] (univ : Finset G) ○ᵈ μ univ = μ univ := by
  ext; cases eq_or_ne (card G : R) 0 <;> simp [mu_apply, dddconv_eq_sum_add, card_univ, *]

lemma mu_dddconv (s : Finset G) (f : G → R) :
    μ s ○ᵈ f = (#s : R)⁻¹ • ∑ a ∈ s, τ a (conjneg f) := by
  simp [mu, indicator_one_dddconv, smul_dddconv]

lemma dddconv_mu (f : G → R) (s : Finset G) : f ○ᵈ μ s = (#s : R)⁻¹ • ∑ a ∈ s, τ (-a) f := by
  simp [mu, dddconv_indicator_one_eq_sum, dddconv_smul]

end Semifield

section Semifield
variable [Semifield R] [CharZero R]

lemma expect_ddconv (f g : G → R) : 𝔼 a, (f ∗ᵈ g) a = (∑ a, f a) * 𝔼 a, g a := by
  simp_rw [expect, sum_ddconv, mul_smul_comm]

lemma expect_ddconv' (f g : G → R) : 𝔼 a, (f ∗ᵈ g) a = (𝔼 a, f a) * ∑ a, g a := by
  simp_rw [expect, sum_ddconv, smul_mul_assoc]

variable [StarRing R]

lemma expect_dddconv (f g : G → R) : 𝔼 a, (f ○ᵈ g) a = (∑ a, f a) * 𝔼 a, conj (g a) := by
  simp_rw [expect, sum_dddconv, mul_smul_comm]

lemma expect_dddconv' (f g : G → R) : 𝔼 a, (f ○ᵈ g) a = (𝔼 a, f a) * ∑ a, conj (g a) := by
  simp_rw [expect, sum_dddconv, smul_mul_assoc]

end Semifield

section Field
variable [Field R] [CharZero R]

@[simp] lemma balance_ddconv (f g : G → R) : balance (f ∗ᵈ g) = balance f ∗ᵈ balance g := by
  simpa [balance, ddconv_sub, sub_ddconv, expect_ddconv]
    using! (mul_smul_comm _ _ _).trans (smul_mul_assoc _ _ _).symm

variable [StarRing R]

@[simp] lemma balance_dddconv (f g : G → R) : balance (f ○ᵈ g) = balance f ○ᵈ balance g := by
  simpa [balance, dddconv_sub, sub_dddconv, expect_dddconv, map_expect]
    using! (mul_smul_comm _ _ _).trans (smul_mul_assoc _ _ _).symm

end Field

/-! ### Iterated convolution -/

section CommSemiring
variable [CommSemiring R] {f g : G → R} {n : ℕ}

lemma indicator_one_iterConv_apply (s : Finset G) :
    ∀ (n : ℕ) (a : G), (𝟭_[s, R] ∗ᵈ^ n) a = #{x ∈ s ^^ n | ∑ i, x i = a}
  | 0, a => by simp [apply_ite card, eq_comm]
  | n + 1, a => by
    simp_rw [iterConv_succ', ddconv_eq_sum_sub', indicator_one_iterConv_apply, Set.indicator_apply,
      boole_mul, sum_ite, mem_coe, filter_univ_mem, sum_const_zero, add_zero, ← Nat.cast_sum,
      ← Finset.card_sigma]
    congr 1
    refine card_equiv ((Equiv.sigmaEquivProd ..).trans <| Fin.consEquiv fun _ ↦ G) ?_
    aesop (add simp [Fin.sum_cons, Fin.forall_fin_succ])

lemma indicator_one_iterConv_ddconv (s : Finset G) (n : ℕ) (f : G → R) :
    𝟭_[s] ∗ᵈ^ n ∗ᵈ f = ∑ a ∈ s ^^ n, τ (∑ i, a i) f := by
  ext b
  simp only [ddconv_eq_sum_sub', indicator_one_iterConv_apply, Finset.sum_apply, translate_apply,
    ← nsmul_eq_mul, ← sum_const, Finset.sum_fiberwise']

lemma ddconv_indicator_one_iterConv (f : G → R) (s : Finset G) (n : ℕ) :
    f ∗ᵈ 𝟭_[s] ∗ᵈ^ n = ∑ a ∈ s ^^ n, τ (∑ i, a i) f := by
  ext b
  simp only [ddconv_eq_sum_sub, indicator_one_iterConv_apply, Finset.sum_apply, translate_apply,
    ← nsmul_eq_mul', ← sum_const, Finset.sum_fiberwise']

variable [StarRing R]

lemma indicator_one_iterConv_dddconv (s : Finset G) (n : ℕ) (f : G → R) :
    𝟭_[s] ∗ᵈ^ n ○ᵈ f = ∑ a ∈ s ^^ n, τ (∑ i, a i) (conjneg f) := by
  rw [← ddconv_conjneg, indicator_one_iterConv_ddconv]

lemma dddconv_indicator_one_iterConv (f : G → R) (s : Finset G) (n : ℕ) :
    f ○ᵈ 𝟭_[s] ∗ᵈ^ n = ∑ a ∈ s ^^ n, τ (-∑ i, a i) f := by
  simp [← ddconv_conjneg, conjneg_iterConv, ← coe_neg, ddconv_indicator_one_iterConv, piFinset_neg]

end CommSemiring

section Semifield
variable [Semifield R] [CharZero R]

lemma mu_iterConv_ddconv (s : Finset G) (n : ℕ) (f : G → R) :
    μ s ∗ᵈ^ n ∗ᵈ f = 𝔼 a ∈ piFinset (fun _ : Fin n ↦ s), τ (∑ i, a i) f := by
  simp only [mu, smul_iterConv, inv_pow, smul_ddconv, indicator_one_iterConv_ddconv, expect,
    card_piFinset_const, Nat.cast_pow]
  rw [← NNRat.cast_smul_eq_nnqsmul R]
  push_cast
  rfl

lemma ddconv_mu_iterConv (f : G → R) (s : Finset G) (n : ℕ) :
    f ∗ᵈ μ s ∗ᵈ^ n = 𝔼 a ∈ piFinset (fun _ : Fin n ↦ s), τ (∑ i, a i) f := by
  rw [ddconv_comm, mu_iterConv_ddconv]

lemma Finset.dens_addSubgroup_preimage_vadd_eq_indicator_one_ddconv_mu (a : G) (B : Finset G)
    {S : Type*} [SetLike S G] [AddSubgroupClass S G] (V : S) [Fintype V] :
    ((-a +ᵥ B).preimage (↑) Set.injOn_subtype_val : Finset V).dens =
      (𝟭_[B, R] ∗ᵈ μ (V : Set G).toFinset) a := by
  rw [mu, ddconv_smul, Pi.smul_apply, indicator_one_ddconv_indicator_one_eq_card_vadd_inter_neg,
    nnratCast_dens, card_preimage, smul_eq_mul, inv_mul_eq_div]
  congr
  · congr 1 with x
    simp
  · simp

variable [StarRing R]

lemma mu_iterConv_dddconv (s : Finset G) (n : ℕ) (f : G → R) :
    μ s ∗ᵈ^ n ○ᵈ f = 𝔼 a ∈ piFinset (fun _ : Fin n ↦ s), τ (∑ i, a i) (conjneg f) := by
  rw [← ddconv_conjneg, mu_iterConv_ddconv]

lemma dddconv_mu_iterConv (f : G → R) (s : Finset G) (n : ℕ) :
    f ○ᵈ μ s ∗ᵈ^ n = 𝔼 a ∈ piFinset (fun _ : Fin n ↦ s), τ (-∑ i, a i) f := by
  simp_rw [← ddconv_conjneg, conjneg_iterConv, conjneg_mu, ddconv_mu_iterConv, piFinset_neg,
    expect_neg_index, Pi.neg_apply, sum_neg_distrib]

end Semifield

section Field
variable [Field R] [CharZero R]

@[simp] lemma balance_iterConv (f : G → R) : ∀ {n}, n ≠ 0 → balance (f ∗ᵈ^ n) = balance f ∗ᵈ^ n
  | 0, h => by cases h rfl
  | 1, _ => by simp
  | n + 2, _ => by simp [iterConv_succ _ (n + 1), balance_iterConv _ n.succ_ne_zero]

end Field
end

/- Source module: APAP.Prereqs.Energy -/
section
noncomputable section

open Finset Fintype Function MeasureTheory RCLike Real
open scoped Nat Indicator

variable {G : Type*} [AddCommGroup G] {s : Finset G}

def energy (n : ℕ) (s : Finset G) (ν : G → ℂ) : ℝ :=
  ∑ γ ∈ piFinset fun _ : Fin n ↦ s, ∑ δ ∈ piFinset fun _ : Fin n ↦ s, ‖ν (∑ i, γ i - ∑ i, δ i)‖

@[simp]
lemma energy_nonneg (n : ℕ) (s : Finset G) (ν : G → ℂ) : 0 ≤ energy n s ν := by
  unfold energy; positivity

lemma energy_nsmul (m n : ℕ) (s : Finset G) (ν : G → ℂ) :
    energy n s (m • ν) = m • energy n s ν := by
  simp only [energy, nsmul_eq_mul, mul_sum, Pi.natCast_def, Pi.mul_apply, norm_mul,
    Complex.norm_natCast]

@[simp] lemma energy_zero (s : Finset G) (ν : G → ℂ) : energy 0 s ν = ‖ν 0‖ := by simp [energy]

variable [DecidableEq G]

def boringEnergy (n : ℕ) (s : Finset G) : ℝ := energy n s trivChar

@[simp] lemma boringEnergy_zero (s : Finset G) : boringEnergy 0 s = 1 := by simp [boringEnergy]

lemma boringEnergy_eq [Fintype G] (n : ℕ) (s : Finset G) :
    boringEnergy n s = ∑ x, (𝟭_[(s : Set G)] ∗ᵈ^ n) x ^ 2 := by
  classical
  simp only [boringEnergy, energy, apply_ite norm, trivChar_apply, norm_one, norm_zero, sum_boole,
    sub_eq_zero]
  rw [← Finset.sum_fiberwise _ fun f : Fin n → G ↦ ∑ i, f i]
  congr with x
  rw [indicator_one_iterConv_apply, sq, ← nsmul_eq_mul, ← sum_const]
  congr! 4 with f hf
  simp_rw [(mem_filter.1 hf).2, eq_comm]

@[simp] lemma boringEnergy_one [Finite G] (s : Finset G) : boringEnergy 1 s = #s := by
  cases nonempty_fintype G; simp [boringEnergy_eq, Set.indicator_apply]

variable [Fintype G]

lemma cLpNorm_dft_indicator_one_pow [MeasurableSpace G] [DiscreteMeasurableSpace G] (n : ℕ)
    (s : Finset G) : ‖dft 𝟭_[(s : Set G)]‖ₙ_[↑(2 * n)] ^ (2 * n) = boringEnergy n s := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  refine Complex.ofReal_injective ?_
  calc
    _ = ⟪dft (𝟭_[(s : Set G)] ∗ᵈ^ n), dft (𝟭_[s] ∗ᵈ^ n)⟫ₙ_[ℂ] := ?_
    _ = ⟪𝟭_[(s : Set G), ℂ] ∗ᵈ^ n, 𝟭_[s] ∗ᵈ^ n⟫_[ℂ] := wInner_cWeight_dft _ _
    _ = _ := ?_
  · rw [cLpNorm_pow_eq_expect_norm (by positivity)]
    simp_rw [pow_mul', ← norm_pow _ n, Complex.ofReal_expect, Complex.ofReal_pow,
      ← Complex.conj_mul', wInner_cWeight_eq_expect, inner_apply', dft_iterConv_apply]
  · simp only [wInner_one_eq_sum, RCLike.inner_apply, boringEnergy_eq, Complex.ofReal_mul,
      Complex.ofReal_sum, sq, Complex.ofReal_iterConv,
      (((isSelfAdjoint_indicator_one _).iterConv _).apply _).conj_eq,
      Complex.ofReal_comp_indicator_one]

omit [DecidableEq G] in
lemma cL2Norm_dft_indicator_one [MeasurableSpace G] [DiscreteMeasurableSpace G] (s : Finset G) :
    ‖dft 𝟭_[(s : Set G)]‖ₙ_[2] = sqrt #s := by
  classical
  rw [eq_comm, sqrt_eq_iff_eq_sq (by positivity) (by positivity), eq_comm]
  simpa using cLpNorm_dft_indicator_one_pow 1 s
end

/- Source module: APAP.Prereqs.LargeSpec -/
section
/-!
# Large spectrum of a function
-/



open Finset Fintype
open scoped ComplexConjugate NNReal

variable {G : Type*} [AddCommGroup G] [Fintype G] [MeasurableSpace G] {f : G → ℂ} {η : ℝ}
  {ψ : AddChar G ℂ} {Δ : Finset (AddChar G ℂ)} {m : ℕ}

/-- The `η`-large spectrum of a function. -/
noncomputable def largeSpec (f : G → ℂ) (η : ℝ) : Finset (AddChar G ℂ) :=
  {ψ | η * ‖f‖_[1] ≤ ‖dft f ψ‖}

@[simp] lemma mem_largeSpec : ψ ∈ largeSpec f η ↔ η * ‖f‖_[1] ≤ ‖dft f ψ‖ := by simp [largeSpec]

lemma largeSpec_anti (f : G → ℂ) : Antitone (largeSpec f) := fun η ν h ψ ↦ by
  simp_rw [mem_largeSpec]; exact (mul_le_mul_of_nonneg_right h (by positivity)).trans

@[simp] lemma largeSpec_zero_left (η : ℝ) : largeSpec (0 : G → ℂ) η = univ := by simp [largeSpec]
@[simp] lemma largeSpec_zero_right (f : G → ℂ) : largeSpec f 0 = univ := by simp [largeSpec]
end

/- Source module: AddCombi.Mathlib.Algebra.Order.Ring.NNRat -/
section
namespace NNRat
variable {K : Type*} [DivisionRing K] [CharZero K]

@[simp] lemma cast_sub {p q : ℚ≥0} (h : p ≤ q) : (↑(q - p) : K) = q - p := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact tsub_add_cancel_of_le h

end NNRat
end

/- Source module: AddCombi.Mathlib.Data.Finset.Density -/
section
namespace Finset
variable {K α β : Type*} [DivisionRing K] [CharZero K] [Fintype α] [Fintype β]
  {s t : Finset α} {a : α}


@[simp] lemma dens_product (s : Finset α) (t : Finset β) : (s ×ˢ t).dens = s.dens * t.dens := by
  simp [dens, mul_div_mul_comm]

variable [DecidableEq α]

lemma dens_union_eq_dens_add_dens : (s ∪ t).dens = s.dens + t.dens ↔ Disjoint s t := by
  rw [← dens_union_add_dens_inter]; simp [disjoint_iff_inter_eq_empty]

@[grind =]
lemma dens_sdiff_of_subset (h : s ⊆ t) : (t \ s).dens = t.dens - s.dens := by
  suffices (t \ s).dens = (t \ s ∪ s).dens - s.dens by rwa [sdiff_union_of_subset h] at this
  rw [dens_union_of_disjoint sdiff_disjoint, add_tsub_cancel_right]

lemma cast_dens_inter : ((s ∩ t).dens : K) = s.dens + t.dens - (s ∪ t).dens := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact dens_inter_add_dens_union ..

lemma cast_dens_union : ((s ∪ t).dens : K) = s.dens + t.dens - (s ∩ t).dens := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact dens_union_add_dens_inter ..

lemma cast_dens_sdiff (h : s ⊆ t) : ((t \ s).dens : K) = t.dens - s.dens := by
  rw [dens_sdiff_of_subset h, NNRat.cast_sub (dens_mono h)]

end Finset
end

/- Source module: AddCombi.Mathlib.Combinatorics.Additive.Energy -/
section
/-
Copyright (c) 2022 Yaël Dillies, Ella Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Ella Yu
-/










/-!
# Additive energy

This file defines the additive energy of two finsets of a group. This is a central quantity in
additive combinatorics.

## Main declarations

* `Finset.addEnergy'`: The additive energy of two finsets in an additive group.
* `Finset.mulEnergy'`: The multiplicative energy of two finsets in a group.

## Notation

The following notations are defined in the `Combinatorics.Additive` scope:
* `E[s, t]` for `Finset.addEnergy' s t`.
* `Eₘ[s, t]` for `Finset.mulEnergy' s t`.
* `E[s]` for `E[s, s]`.
* `Eₘ[s]` for `Eₘ[s, s]`.

## TODO

It's possibly interesting to have
`(s ×ˢ s) ×ˢ t ×ˢ t).filter (fun x : (G × G) × G × G ↦ x.1.1 * x.2.1 = x.1.2 * x.2.2)`
(whose density in `G × G × G` is `mulEnergy' s t`) as a standalone definition.
-/

open scoped BigOperators Pointwise



variable {G : Type*} [Fintype G] [DecidableEq G]

namespace Finset
section Group
variable [Group G] {s s₁ s₂ t t₁ t₂ : Finset G}

/-- The multiplicative energy `Eₘ[s, t]` of two finsets `s` and `t` in a group is the number of
quadruples `(a₁, a₂, b₁, b₂) ∈ s × s × t × t` such that `a₁ * b₁ = a₂ * b₂`.

The notation `Eₘ[s, t]` is available in scope `Combinatorics.Additive`. -/
@[to_additive
/-- The additive energy `E[s, t]` of two finsets `s` and `t` in a group is the number of quadruples
`(a₁, a₂, b₁, b₂) ∈ s × s × t × t` such that `a₁ + b₁ = a₂ + b₂`.

The notation `E[s, t]` is available in scope `Combinatorics.Additive`. -/]
def mulEnergy' (s t : Finset G) : ℚ≥0 :=
  #{x ∈ ((s ×ˢ s) ×ˢ t ×ˢ t) | x.1.1 * x.2.1 = x.1.2 * x.2.2} / Fintype.card G ^ 3

/-- The multiplicative energy of two finsets `s` and `t` in a group is the number of quadruples
`(a₁, a₂, b₁, b₂) ∈ s × s × t × t` such that `a₁ * b₁ = a₂ * b₂`. -/
scoped[Combinatorics.Additive'] notation3:max "Eₘ[" s ", " t "]" => Finset.mulEnergy' s t

/-- The additive energy of two finsets `s` and `t` in a group is the number of quadruples
`(a₁, a₂, b₁, b₂) ∈ s × s × t × t` such that `a₁ + b₁ = a₂ + b₂`. -/
scoped[Combinatorics.Additive'] notation3:max "E[" s ", " t "]" => Finset.addEnergy' s t

/-- The multiplicative energy of a finset `s` in a group is the number of quadruples
`(a₁, a₂, b₁, b₂) ∈ s × s × s × s` such that `a₁ * b₁ = a₂ * b₂`. -/
scoped[Combinatorics.Additive'] notation3:max "Eₘ[" s "]" => Finset.mulEnergy' s s

/-- The additive energy of a finset `s` in a group is the number of quadruples
`(a₁, a₂, b₁, b₂) ∈ s × s × s × s` such that `a₁ + b₁ = a₂ + b₂`. -/
scoped[Combinatorics.Additive'] notation3:max "E[" s "]" => Finset.addEnergy' s s

open scoped Combinatorics.Additive'

@[to_additive (attr := gcongr)]
lemma mulEnergy'_mono (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) : Eₘ[s₁, t₁] ≤ Eₘ[s₂, t₂] := by
  unfold mulEnergy'; gcongr

@[to_additive] lemma mulEnergy'_mono_left (hs : s₁ ⊆ s₂) : Eₘ[s₁, t] ≤ Eₘ[s₂, t] :=
  mulEnergy'_mono hs Subset.rfl

@[to_additive] lemma mulEnergy'_mono_right (ht : t₁ ⊆ t₂) : Eₘ[s, t₁] ≤ Eₘ[s, t₂] :=
  mulEnergy'_mono Subset.rfl ht

@[to_additive] lemma dens_mul_dens_le_mulEnergy' : s.dens * t.dens / Fintype.card G ≤ Eₘ[s, t] := by
  rw [← dens_product]
  simp only [dens, ← Nat.cast_mul, Fintype.card_prod, div_div, mulEnergy', pow_succ, pow_zero,
    one_mul]
  gcongr
  exact card_le_card_of_injOn (fun x => ((x.1, x.1), x.2, x.2)) (by simp [Set.MapsTo]) (by simp)

@[to_additive] lemma dens_sq_le_mulEnergy'_self : s.dens ^ 2 / Fintype.card G ≤ Eₘ[s] :=
  sq s.dens ▸ dens_mul_dens_le_mulEnergy'

@[to_additive] lemma mulEnergy'_pos (hs : s.Nonempty) (ht : t.Nonempty) : 0 < Eₘ[s, t] := by
  grw [← dens_mul_dens_le_mulEnergy']; positivity

@[to_additive] lemma mulEnergy'_self_pos (hs : s.Nonempty) : 0 < Eₘ[s] :=
  mulEnergy'_pos hs hs

variable (s t)

@[to_additive (attr := simp)] lemma mulEnergy'_empty_left : Eₘ[∅, t] = 0 := by simp [mulEnergy']
@[to_additive (attr := simp)] lemma mulEnergy'_empty_right : Eₘ[s, ∅] = 0 := by simp [mulEnergy']

variable {s t}

@[to_additive (attr := simp)]
lemma mulEnergy'_pos_iff : 0 < Eₘ[s, t] ↔ s.Nonempty ∧ t.Nonempty where
  mp h := by by_contra! +distrib rfl | rfl <;> simp at h
  mpr h := mulEnergy'_pos h.1 h.2

@[to_additive (attr := simp)]
lemma mulEnergy'_eq_zero_iff : Eₘ[s, t] = 0 ↔ s = ∅ ∨ t = ∅ := by
  simp [← zero_le.not_lt_iff_eq', imp_iff_or_not, or_comm]

@[to_additive] lemma mulEnergy'_self_pos_iff : 0 < Eₘ[s] ↔ s.Nonempty := by
  simp

@[to_additive] lemma mulEnergy'_self_eq_zero_iff : Eₘ[s] = 0 ↔ s = ∅ := by
  simp

lemma addEnergy'_eq_card_filter {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]
    (s t : Finset G) :
    E[s, t] =
      #{x ∈ ((s ×ˢ t) ×ˢ s ×ˢ t) | x.1.1 + x.1.2 = x.2.1 + x.2.2} / Fintype.card G ^ 3 := by
  unfold addEnergy'
  congr 2
  exact card_equiv (.prodProdProdComm _ _ _ _) (by simp [and_and_and_comm])

-- TODO: Why does `to_additive` fail here?
@[to_additive existing] lemma mulEnergy'_eq_card_filter (s t : Finset G) :
    Eₘ[s, t] =
      #{x ∈ ((s ×ˢ t) ×ˢ s ×ˢ t) | x.1.1 * x.1.2 = x.2.1 * x.2.2} / Fintype.card G ^ 3 := by
  unfold mulEnergy'
  congr 2
  exact card_equiv (.prodProdProdComm _ _ _ _) (by simp [and_and_and_comm])

set_option backward.isDefEq.respectTransparency false in
lemma addEnergy'_eq_sum_sq' {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G] (s t : Finset G) :
    E[s, t] = (∑ a ∈ s + t, s.addConvolution t a ^ 2) / Fintype.card G ^ 3 := by
  simp_rw [addEnergy'_eq_card_filter, sq, addConvolution, ← card_product]
  rw [← card_disjiUnion]
  swap
  · aesop (add simp [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left])
  · congr
    aesop (add safe apply add_mem_add)

set_option backward.isDefEq.respectTransparency false in
@[to_additive existing] lemma mulEnergy'_eq_sum_sq' (s t : Finset G) :
    Eₘ[s, t] = (∑ a ∈ s * t, s.convolution t a ^ 2) / Fintype.card G ^ 3 := by
  simp_rw [mulEnergy'_eq_card_filter, sq, convolution, ← card_product]
  rw [← card_disjiUnion]
  swap
  · aesop (add simp [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left])
  · congr
    aesop (add safe apply mul_mem_mul)

lemma addEnergy'_eq_sum_sq {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G] (s t : Finset G) :
    E[s, t] = (∑ a, #{xy ∈ s ×ˢ t | xy.1 + xy.2 = a} ^ 2) / Fintype.card G ^ 3 := by
  rw [addEnergy'_eq_sum_sq']
  congr 2
  exact Fintype.sum_subset <| by simp

@[to_additive existing] lemma mulEnergy'_eq_sum_sq (s t : Finset G) :
    Eₘ[s, t] = (∑ a, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} ^ 2) / Fintype.card G ^ 3 := by
  rw [mulEnergy'_eq_sum_sq']
  congr 2
  exact Fintype.sum_subset <| by simp

@[to_additive card_sq_le_card_mul_addEnergy']
lemma card_sq_le_card_mul_mulEnergy' (s t u : Finset G) :
    {xy ∈ s ×ˢ t | xy.1 * xy.2 ∈ u}.dens ^ 2 ≤ u.dens * Eₘ[s, t] := by
  simp only [dens, Fintype.card_prod, Nat.cast_mul, mulEnergy'_eq_sum_sq', Nat.cast_sum,
    Nat.cast_pow]
  field_simp
  norm_cast
  calc
    _ = (∑ c ∈ u, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = c}) ^ 2 := by
        rw [← sum_card_fiberwise_eq_card_filter]
    _ ≤ #u * ∑ c ∈ u, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = c} ^ 2 := by
        simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) _ 1 _
    _ ≤ #u * ∑ c ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = c} ^ 2 := by
        refine mul_le_mul_right (sum_le_sum_of_ne_zero ?_) _
        aesop (add simp [filter_eq_empty_iff]) (add safe apply mul_mem_mul)

@[to_additive le_card_add_mul_addEnergy'] lemma le_card_mul_mul_mulEnergy' (s t : Finset G) :
    s.dens ^ 2 * t.dens ^ 2 ≤ (s * t).dens * Eₘ[s, t] := by
  grw [← card_sq_le_card_mul_mulEnergy']
  simp only [dens, Fintype.card_prod, Nat.cast_mul]
  field_simp
  norm_cast
  rw [filter_eq_self.2, card_product, mul_pow]; aesop (add safe apply mul_mem_mul)

end Group

open scoped Combinatorics.Additive'

section CommGroup
variable [CommGroup G]

@[to_additive] lemma mulEnergy'_comm (s t : Finset G) : Eₘ[s, t] = Eₘ[t, s] := by
  rw [mulEnergy', ← Finset.card_map (Equiv.prodComm _ _).toEmbedding, map_filter]
  simp [-Finset.card_map, mulEnergy', mul_comm, map_eq_image]

end CommGroup

section CommGroup
variable [CommGroup G] (s t : Finset G)

@[to_additive (attr := simp)]
lemma mulEnergy'_univ_left : Eₘ[univ, t] = t.dens ^ 2 := by
  simp only [mulEnergy', univ_product_univ, dens]
  field_simp
  norm_cast
  simp only [Fintype.card, sq, ← card_product]
  let f : G × G × G → (G × G) × G × G := fun x => ((x.1 * x.2.2, x.1 * x.2.1), x.2)
  have : (↑((univ : Finset G) ×ˢ t ×ˢ t) : Set (G × G × G)).InjOn f := by aesop
  rw [← card_image_of_injOn this]
  congr with a
  simp only [mem_filter, mem_product, mem_univ, true_and, mem_image,
    Prod.exists]
  refine ⟨fun h => ⟨a.1.1 * a.2.2⁻¹, _, _, h.1, by simp [f, mul_right_comm, h.2]⟩, ?_⟩
  grind

@[to_additive (attr := simp)]
lemma mulEnergy'_univ_right : Eₘ[s, univ] = s.dens ^ 2 := by
  rw [mulEnergy'_comm, mulEnergy'_univ_left]

end CommGroup
end Finset
end

/- Source module: AddCombi.Convolution.Finite.Defs -/
section
/-
Copyright (c) 2023 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/

















/-!
# Convolution in the compact normalisation

This file defines several versions of the discrete convolution of functions with the compact
normalisation.

## Main declarations

* `conv`: Discrete convolution of two functions in the compact normalisation
* `dconv`: Discrete difference convolution of two functions in the compact normalisation
* `iterConv`: Iterated convolution of a function in the compact normalisation

## Notation

* `f ∗ g`: Convolution
* `f ○ g`: Difference convolution
* `f ∗^ n`: Iterated convolution

## Notes

Some lemmas could technically be generalised to a division ring. Doesn't seem very useful given that
the codomain in applications is either `ℝ`, `ℝ≥0` or `ℂ`.

Similarly we could drop the commutativity assumption on the domain, but this is unneeded at this
point in time.
-/



open Finset Fintype Function
open scoped BigOperators ComplexConjugate NNReal Pointwise translate Indicator
  Combinatorics.Additive'

local notation a " /ℚ " q => (q : ℚ≥0)⁻¹ • a

variable {G H K L : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

section Semifield
variable [Semifield K] [CharZero K] {f g : G → K}

/-- Compact convolution on a finite group.

The value of `f ∗ g` at `a` is the average of the value of `f b * g c` over `b + c = a`. -/
 def conv (f g : G → K) : G → K := fun a ↦ 𝔼 x : G × G with x.1 + x.2 = a, f x.1 * g x.2

@[inherit_doc] infixl:71 " ∗ " => conv

lemma conv_apply (f g : G → K) (a : G) :
    (f ∗ g) a = 𝔼 x : G × G with x.1 + x.2 = a, f x.1 * g x.2 := rfl

lemma conv_eq_smul_sum (f g : G → K) (a : G) :
    (f ∗ g) a = (∑ x : G × G with x.1 + x.2 = a, f x.1 * g x.2) /ℚ Fintype.card G := by
  simp [conv_apply, expect, ← univ_product_univ, card_add_eq]

@[simp] lemma conv_zero (f : G → K) : f ∗ 0 = 0 := by ext; simp [conv_apply]
@[simp] lemma zero_conv (f : G → K) : 0 ∗ f = 0 := by ext; simp [conv_apply]

lemma conv_add (f g h : G → K) : f ∗ (g + h) = f ∗ g + f ∗ h := by
  ext; simp [conv_apply, mul_add, expect_add_distrib]

lemma add_conv (f g h : G → K) : (f + g) ∗ h = f ∗ h + g ∗ h := by
  ext; simp [conv_apply, add_mul, expect_add_distrib]

lemma smul_conv [DistribSMul H K] [IsScalarTower H K K] [SMulCommClass H K K] (c : H)
    (f g : G → K) : c • f ∗ g = c • (f ∗ g) := by
  have := SMulCommClass.symm H K K
  ext a
  simp only [Pi.smul_apply, smul_expect, conv_apply, smul_mul_assoc]

lemma conv_smul [DistribSMul H K] [SMulCommClass H K K] (c : H)
    (f g : G → K) : f ∗ c • g = c • (f ∗ g) := by
  have := SMulCommClass.symm H K K
  ext a
  simp only [Pi.smul_apply, smul_expect, conv_apply, mul_smul_comm]

alias smul_conv_assoc := smul_conv
alias smul_conv_left_comm := conv_smul

@[simp] lemma translate_conv (a : G) (f g : G → K) : τ a f ∗ g = τ a (f ∗ g) :=
  funext fun b ↦ expect_equiv ((Equiv.subRight a).prodCongr <| Equiv.refl _)
    (by simp [sub_add_eq_add_sub]) (by simp)

@[simp] lemma conv_translate (a : G) (f g : G → K) : f ∗ τ a g = τ a (f ∗ g) :=
  funext fun b ↦ expect_equiv ((Equiv.refl _).prodCongr <| Equiv.subRight a)
    (by simp [← add_sub_assoc]) (by simp)

lemma conv_comm (f g : G → K) : f ∗ g = g ∗ f :=
  funext fun a ↦ Finset.expect_equiv (Equiv.prodComm _ _) (by simp [add_comm]) (by simp [mul_comm])

lemma mul_smul_conv_comm [Monoid H] [DistribMulAction H K] [IsScalarTower H K K]
    [SMulCommClass H K K] (c d : H) (f g : G → K) : (c * d) • (f ∗ g) = c • f ∗ d • g := by
  rw [smul_conv, conv_smul, mul_smul]

lemma conv_assoc (f g h : G → K) : f ∗ g ∗ h = f ∗ (g ∗ h) := by
  ext a
  simp only [conv_eq_smul_sum, mul_smul_comm, smul_mul_assoc, ← smul_sum, sum_mul, mul_sum,
    Finset.sum_sigma']
  congr! 2
  apply sum_nbij' (fun ⟨(_b, c), (d, e)⟩ ↦ ⟨(d, e + c), (e, c)⟩)
    (fun ⟨(b, _c), (d, e)⟩ ↦ ⟨(b + d, e), (b, d)⟩) <;> grind

lemma conv_right_comm (f g h : G → K) : f ∗ g ∗ h = f ∗ h ∗ g := by
  rw [conv_assoc, conv_assoc, conv_comm g]

lemma conv_left_comm (f g h : G → K) : f ∗ (g ∗ h) = g ∗ (f ∗ h) := by
  rw [← conv_assoc, ← conv_assoc, conv_comm g]

lemma conv_conv_conv_comm (f g h i : G → K) : f ∗ g ∗ (h ∗ i) = f ∗ h ∗ (g ∗ i) := by
  rw [conv_assoc, conv_assoc, conv_left_comm g]

lemma map_conv [Semifield L] [CharZero L] (m : K →+* L) (f g : G → K) (a : G) : m
    ((f ∗ g) a) = (m ∘ f ∗ m ∘ g) a := by
  simp_rw [conv_apply, map_expect, map_mul, Function.comp_apply]

lemma comp_conv [Semifield L] [CharZero L] (m : K →+* L) (f g : G → K) :
    m ∘ (f ∗ g) = m ∘ f ∗ m ∘ g := funext <| map_conv _ _ _

lemma conv_eq_expect_sub (f g : G → K) (a : G) : (f ∗ g) a = 𝔼 t, f (a - t) * g t := by
  rw [conv_apply]
  refine expect_nbij (fun x ↦ x.2) (fun x _ ↦ mem_univ _) ?_ ?_ fun b _ ↦
    ⟨(a - b, b), mem_filter.2 ⟨mem_univ _, sub_add_cancel _ _⟩, rfl⟩
  any_goals unfold Set.InjOn
  all_goals aesop

lemma conv_eq_expect_add (f g : G → K) (a : G) : (f ∗ g) a = 𝔼 t, f (a + t) * g (-t) :=
  (conv_eq_expect_sub _ _ _).trans <| Fintype.expect_equiv (Equiv.neg _) _ _ fun t ↦ by
    simp only [sub_eq_add_neg, Equiv.neg_apply, neg_neg]

lemma conv_eq_expect_sub' (f g : G → K) (a : G) : (f ∗ g) a = 𝔼 t, f t * g (a - t) := by
  rw [conv_comm, conv_eq_expect_sub]; grind

lemma conv_eq_expect_add' (f g : G → K) (a : G) : (f ∗ g) a = 𝔼 t, f (-t) * g (a + t) := by
  rw [conv_comm, conv_eq_expect_add]; grind

lemma conv_apply_add (f g : G → K) (a b : G) : (f ∗ g) (a + b) = 𝔼 t, f (a + t) * g (b - t) :=
  (conv_eq_expect_sub _ _ _).trans <| Fintype.expect_equiv (Equiv.subLeft b) _ _ fun t ↦ by
    simp [add_sub_assoc]

lemma expect_conv_mul (f g h : G → K) :
    𝔼 a, (f ∗ g) a * h a = 𝔼 a, 𝔼 b, f a * g b * h (a + b) := by
  simp_rw [conv_eq_expect_sub', expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun x _ ↦ Fintype.expect_equiv (Equiv.subRight x) _ _ fun y ↦ by simp

lemma expect_conv (f g : G → K) : 𝔼 a, (f ∗ g) a = (𝔼 a, f a) * 𝔼 a, g a := by
  simpa only [Fintype.expect_mul_expect, Pi.one_apply, mul_one] using expect_conv_mul f g 1

@[simp] lemma conv_const (f : G → K) (b : K) : f ∗ const _ b = const _ ((𝔼 x, f x) * b) := by
  ext; simp [conv_eq_expect_sub', expect_mul]

@[simp] lemma const_conv (b : K) (f : G → K) : const _ b ∗ f = const _ (b * 𝔼 x, f x) := by
  ext; simp [conv_eq_expect_sub, mul_expect]

lemma support_conv_subset (f g : G → K) : support (f ∗ g) ⊆ support f + support g := by
  rintro a ha
  obtain ⟨x, hx, h⟩ := exists_ne_zero_of_expect_ne_zero ha
  exact ⟨_, left_ne_zero_of_mul h, _, right_ne_zero_of_mul h, (mem_filter.1 hx).2⟩

lemma indicator_one_conv (s : Finset G) (f : G → K) :
    𝟭_[s] ∗ f = (∑ a ∈ s, τ a f) /ℚ Fintype.card G := by
  ext; simp [conv_eq_expect_sub', Set.indicator_apply, expect]

lemma conv_indicator_one (f : G → K) (s : Finset G) :
    f ∗ 𝟭_[s] = (∑ a ∈ s, τ a f) /ℚ Fintype.card G := by
  ext; simp [conv_eq_expect_sub, Set.indicator_apply, expect]

lemma indicator_one_conv_indicator_one_eq_dens (s t : Finset G) (a : G) :
    (𝟭_[s, K] ∗ 𝟭_[t]) a = (s ∩ (a +ᵥ -t)).dens := by
  rw [← dens_vadd_finset (-a), ← dens_neg, inter_comm, neg_vadd_finset_distrib,
    neg_inter, vadd_finset_inter]
  simp [conv_indicator_one, Set.indicator_apply, NNRat.smul_def, dens, div_eq_inv_mul,
    ← filter_mem_eq_inter, ← neg_vadd_mem_iff, sub_eq_add_neg]

variable [StarRing K]

/-- Compact difference convolution on a finite group.

The value of `f ∗ g` at `a` is the average of the value of `f b * g c` over `b - c = a`. -/

def dconv (f g : G → K) : G → K := fun a ↦ 𝔼 x : G × G with x.1 - x.2 = a, f x.1 * conj g x.2

@[inherit_doc] infixl:71 " ○ " => dconv

lemma dconv_apply (f g : G → K) (a : G) :
    (f ○ g) a = 𝔼 x : G × G with x.1 - x.2 = a, f x.1 * conj g x.2 := rfl

lemma dconv_eq_smul_sum (f g : G → K) (a : G) :
    (f ○ g) a = (∑ x : G × G with x.1 - x.2 = a, f x.1 * conj g x.2) /ℚ Fintype.card G := by
  simp [dconv_apply, expect, ← univ_product_univ, card_sub_eq]

@[simp] lemma conv_conjneg (f g : G → K) : f ∗ conjneg g = f ○ g :=
  funext fun a ↦ expect_bij (fun x _ ↦ (x.1, -x.2)) (fun x hx ↦ by simpa using hx) (fun x _ ↦ rfl)
    (fun x y _ _ h ↦ by grind) fun x hx ↦
      ⟨(x.1, -x.2), by grind, by simp⟩

@[simp] lemma dconv_conjneg (f g : G → K) : f ○ conjneg g = f ∗ g := by
  rw [← conv_conjneg, conjneg_conjneg]

@[simp] lemma translate_dconv (a : G) (f g : G → K) : τ a f ○ g = τ a (f ○ g) :=
  funext fun b ↦ expect_equiv ((Equiv.subRight a).prodCongr <| Equiv.refl _)
    (by simp [sub_right_comm _ a]) (by simp)

@[simp] lemma dconv_translate (a : G) (f g : G → K) : f ○ τ a g = τ (-a) (f ○ g) :=
  funext fun b ↦ expect_equiv ((Equiv.refl _).prodCongr <| Equiv.subRight a)
    (by simp [sub_sub_eq_add_sub, ← sub_add_eq_add_sub]) (by simp)

@[simp] lemma conj_conv (f g : G → K) : conj (f ∗ g) = conj f ∗ conj g :=
  funext fun a ↦ by simp only [Pi.conj_apply, conv_apply, map_expect, map_mul]

@[simp] lemma conj_dconv (f g : G → K) : conj (f ○ g) = conj f ○ conj g := by
  simp_rw [← conv_conjneg, conj_conv, conjneg_conj]

lemma IsSelfAdjoint.conv (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) : IsSelfAdjoint (f ∗ g) :=
  (conj_conv _ _).trans <| congr_arg₂ _ hf hg

lemma IsSelfAdjoint.dconv (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) : IsSelfAdjoint (f ○ g) :=
  (conj_dconv _ _).trans <| congr_arg₂ _ hf hg

@[simp] lemma conjneg_conv (f g : G → K) : conjneg (f ∗ g) = conjneg f ∗ conjneg g := by
  funext a
  simp only [conv_apply, conjneg_apply, map_expect, map_mul]
  exact Finset.expect_equiv (Equiv.neg (G × G)) (by simp [eq_comm, ← neg_eq_iff_eq_neg, add_comm])
    (by simp)

@[simp] lemma conjneg_dconv (f g : G → K) : conjneg (f ○ g) = g ○ f := by
  simp_rw [← conv_conjneg, conjneg_conv, conjneg_conjneg, conv_comm]

@[simp] lemma dconv_zero (f : G → K) : f ○ 0 = 0 := by simp [← conv_conjneg]
@[simp] lemma zero_dconv (f : G → K) : 0 ○ f = 0 := by rw [← conv_conjneg]; simp [-conv_conjneg]

lemma dconv_add (f g h : G → K) : f ○ (g + h) = f ○ g + f ○ h := by
  simp_rw [← conv_conjneg, conjneg_add, conv_add]

lemma add_dconv (f g h : G → K) : (f + g) ○ h = f ○ h + g ○ h := by
  simp_rw [← conv_conjneg, add_conv]

lemma smul_dconv [DistribSMul H K] [IsScalarTower H K K] [SMulCommClass H K K] (c : H)
    (f g : G → K) : c • f ○ g = c • (f ○ g) := by
  have := SMulCommClass.symm H K K
  ext a
  simp only [Pi.smul_apply, smul_expect, dconv_apply, smul_mul_assoc]

lemma dconv_smul [Star H] [DistribSMul H K] [SMulCommClass H K K]
    [StarModule H K] (c : H) (f g : G → K) : f ○ c • g = star c • (f ○ g) := by
  have := SMulCommClass.symm H K K
  ext a
  simp only [Pi.smul_apply, smul_expect, dconv_apply, mul_smul_comm, starRingEnd_apply, star_smul]

alias smul_dconv_assoc := smul_dconv
alias smul_dconv_left_comm := dconv_smul

lemma conv_dconv_conv_comm (f g h i : G → K) : f ∗ g ○ (h ∗ i) = f ○ h ∗ (g ○ i) := by
  simp_rw [← conv_conjneg, conjneg_conv, conv_conv_conv_comm]

lemma dconv_conv_dconv_comm (f g h i : G → K) : f ○ g ∗ (h ○ i) = f ∗ h ○ (g ∗ i) :=
  (conv_dconv_conv_comm f h g i).symm

lemma dconv_dconv_dconv_comm (f g h i : G → K) : f ○ g ○ (h ○ i) = f ○ h ○ (g ○ i) := by
  simp_rw [← conv_conjneg, conjneg_conv, conv_conv_conv_comm]

--TODO: Can we generalise to star ring homs?
-- lemma map_dconv (f g : G → ℝ≥0) (a : G) : (↑((f ○ g) a) : ℝ) = ((↑) ∘ f ○ (↑) ∘ g) a := by
--   simp_rw [dconv_apply, NNReal.coe_expect, NNReal.coe_mul, starRingEnd_apply, star_trivial,
--     Function.comp_apply]

lemma dconv_eq_expect_add (f g : G → K) (a : G) : (f ○ g) a = 𝔼 t, f (a + t) * conj (g t) := by
  simp [← conv_conjneg, conv_eq_expect_add]

lemma dconv_eq_expect_sub (f g : G → K) (a : G) : (f ○ g) a = 𝔼 t, f t * conj (g (t - a)) := by
  simp [← conv_conjneg, conv_eq_expect_sub']

lemma dconv_apply_neg (f g : G → K) (a : G) : (f ○ g) (-a) = conj ((g ○ f) a) := by
  rw [← conjneg_dconv f, conjneg_apply, Complex.conj_conj]

lemma dconv_apply_sub (f g : G → K) (a b : G) :
    (f ○ g) (a - b) = 𝔼 t, f (a + t) * conj (g (b + t)) := by
  simp [← conv_conjneg, sub_eq_add_neg, conv_apply_add, add_comm]

lemma expect_dconv_mul (f g h : G → K) :
    𝔼 a, (f ○ g) a * h a = 𝔼 a, 𝔼 b, f a * conj (g b) * h (a - b) := by
  simp_rw [dconv_eq_expect_sub, expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun x _ ↦ Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y ↦ by simp

lemma expect_dconv (f g : G → K) : 𝔼 a, (f ○ g) a = (𝔼 a, f a) * 𝔼 a, conj (g a) := by
  simpa only [Fintype.expect_mul_expect, Pi.one_apply, mul_one] using expect_dconv_mul f g 1

@[simp]
lemma dconv_const (f : G → K) (b : K) : f ○ const _ b = const _ ((𝔼 x, f x) * conj b) := by
  ext; simp [dconv_eq_expect_sub, expect_mul]

@[simp]
lemma const_dconv (b : K) (f : G → K) : const _ b ○ f = const _ (b * 𝔼 x, conj (f x)) := by
  ext; simp [dconv_eq_expect_add, mul_expect]

lemma support_dconv_subset (f g : G → K) : support (f ○ g) ⊆ support f - support g := by
  simpa [sub_eq_add_neg] using support_conv_subset f (conjneg g)

lemma indicator_one_dconv (s : Finset G) (f : G → K) :
    𝟭_[s] ○ f = (∑ a ∈ s, τ a (conjneg f)) /ℚ Fintype.card G := by
  ext; simp [dconv_eq_expect_sub, Set.indicator_apply, expect]

lemma dconv_indicator_one (f : G → K) (s : Finset G) :
    f ○ 𝟭_[s] = (∑ a ∈ s, τ (-a) f) /ℚ Fintype.card G := by
  ext; simp [dconv_eq_expect_add, Set.indicator_apply, expect]

lemma indicator_one_dconv_indicator_one_eq_dens (s t : Finset G) (a : G) :
    (𝟭_[s, K] ○ 𝟭_[t]) a = (s ∩ (a +ᵥ t)).dens := by
  rw [← dens_vadd_finset (-a), inter_comm, vadd_finset_inter]
  simp [dconv_indicator_one, Set.indicator_apply, NNRat.smul_def, dens, div_eq_inv_mul,
    ← filter_mem_eq_inter, ← neg_vadd_mem_iff, sub_eq_add_neg]

lemma indicator_one_dconv_indicator_one_eq_addConvolution_div (s t : Finset G) (a : G) :
    (𝟭_[s, K] ○ 𝟭_[t]) a = s.addConvolution (-t) a / card G := by
  rw [indicator_one_dconv_indicator_one_eq_dens, dens, card_inter_vadd]
  simp

lemma expect_indicator_one_dconv_indicator_one (s t : Finset G) :
    𝔼 a, (𝟭_[(s : Set G), K] ○ 𝟭_[t]) a = s.dens * t.dens := by
  simp [expect_dconv, Set.conj_indicator_one_apply]; simp [← Pi.one_def]

lemma expect_indicator_one_dconv_indicator_sq (s t : Finset G) :
    𝔼 x, (𝟭_[(s : Set G), K] ○ 𝟭_[t]) x ^ 2 = E[s, t] := by
  suffices
      ∑ x, #{yz ∈ s ×ˢ t | yz.1 - yz.2 = x} ^ 2 =
        #{x ∈ (s ×ˢ s) ×ˢ t ×ˢ t | x.1.1 + x.2.1 = x.1.2 + x.2.2} by
    simp only [expect, card_univ, indicator_one_dconv_indicator_one_eq_dens, dens, NNRat.cast_div,
      NNRat.cast_natCast, sq, div_mul_div_comm, ← sum_div, NNRat.smul_def, NNRat.cast_inv,
      addEnergy', NNRat.cast_pow, card_inter_vadd, ← card_sub_eq]
    field_simp
    norm_cast
  simp only [card_eq_sum_ones, sq, Finset.sum_mul_sum, sum_filter, sum_product, boole_mul,
    univ.sum_comm, Finset.sum_ite_eq, mem_univ, ite_true, sub_eq_sub_iff_add_eq_add]
  exact sum_comm

end Semifield

section Field
variable [Field K] [CharZero K]

@[simp] lemma conv_neg (f g : G → K) : f ∗ -g = -(f ∗ g) := by ext; simp [conv_apply]
@[simp] lemma neg_conv (f g : G → K) : -f ∗ g = -(f ∗ g) := by ext; simp [conv_apply]

lemma conv_sub (f g h : G → K) : f ∗ (g - h) = f ∗ g - f ∗ h := by
  simp only [sub_eq_add_neg, conv_add, conv_neg]

lemma sub_conv (f g h : G → K) : (f - g) ∗ h = f ∗ h - g ∗ h := by
  simp only [sub_eq_add_neg, add_conv, neg_conv]

@[simp] lemma balance_conv (f g : G → K) : balance (f ∗ g) = balance f ∗ balance g := by
  simp [balance, conv_sub, sub_conv, expect_conv, expect_sub_distrib]

variable [StarRing K]

@[simp] lemma dconv_neg (f g : G → K) : f ○ -g = -(f ○ g) := by ext; simp [dconv_apply]
@[simp] lemma neg_dconv (f g : G → K) : -f ○ g = -(f ○ g) := by ext; simp [dconv_apply]

lemma dconv_sub (f g h : G → K) : f ○ (g - h) = f ○ g - f ○ h := by
  simp only [sub_eq_add_neg, dconv_add, dconv_neg]

lemma sub_dconv (f g h : G → K) : (f - g) ○ h = f ○ h - g ○ h := by
  simp only [sub_eq_add_neg, add_dconv, neg_dconv]

@[simp] lemma balance_dconv (f g : G → K) : balance (f ○ g) = balance f ○ balance g := by
  simp [balance, dconv_sub, sub_dconv, expect_dconv, map_expect, expect_sub_distrib]

end Field

namespace RCLike
variable {𝕜 : Type} [RCLike 𝕜] (f g : G → ℝ) (a : G)

@[simp, norm_cast] lemma coe_conv : (f ∗ g) a = ((↑) ∘ f ∗ (↑) ∘ g : G → 𝕜) a :=
  map_conv (algebraMap ℝ 𝕜) ..

@[simp, norm_cast] lemma coe_dconv : (f ○ g) a = ((↑) ∘ f ○ (↑) ∘ g : G → 𝕜) a := by
  simp [dconv_apply]

@[simp]
lemma coe_comp_conv : ofReal ∘ (f ∗ g) = ((↑) ∘ f ∗ (↑) ∘ g : G → 𝕜) := funext <| coe_conv _ _

@[simp]
lemma coe_comp_dconv : ofReal ∘ (f ○ g) = ((↑) ∘ f ○ (↑) ∘ g : G → 𝕜) := funext <| coe_dconv _ _

end RCLike

namespace Complex
variable (f g : G → ℝ) (a : G)

@[simp, norm_cast]
lemma coe_conv : (f ∗ g) a = ((↑) ∘ f ∗ (↑) ∘ g : G → ℂ) a := RCLike.coe_conv _ _ _

@[simp, norm_cast]
lemma coe_dconv : (f ○ g) a = ((↑) ∘ f ○ (↑) ∘ g : G → ℂ) a := RCLike.coe_dconv _ _ _

@[simp] lemma ofReal_comp_conv : ofReal ∘ (f ∗ g) = ((↑) ∘ f ∗ (↑) ∘ g : G → ℂ) :=
  funext <| coe_conv _ _

@[simp] lemma ofReal_comp_dconv : ofReal ∘ (f ○ g) = ((↑) ∘ f ○ (↑) ∘ g : G → ℂ) :=
  funext <| coe_dconv _ _

end Complex

namespace NNReal
variable (f g : G → ℝ≥0) (a : G)

@[simp, norm_cast]
lemma coe_conv : (f ∗ g) a = ((↑) ∘ f ∗ (↑) ∘ g : G → ℝ) a := map_conv NNReal.toRealHom _ _ _

@[simp, norm_cast]
lemma coe_dconv : (f ○ g) a = ((↑) ∘ f ○ (↑) ∘ g : G → ℝ) a := by simp [dconv_apply, coe_expect]

@[simp]
lemma coe_comp_conv : ((↑) : _ → ℝ) ∘ (f ∗ g) = (↑) ∘ f ∗ (↑) ∘ g := funext <| coe_conv _ _

@[simp]
lemma coe_comp_dconv : ((↑) : _ → ℝ) ∘ (f ○ g) = (↑) ∘ f ○ (↑) ∘ g := funext <| coe_dconv _ _

end NNReal
end

/- Source module: APAP.Prereqs.Convolution.Compact -/
section
/-!
# Convolution in the compact normalisation

This file defines several versions of the discrete convolution of functions with the compact
normalisation.

## Main declarations

* `conv`: Discrete convolution of two functions in the compact normalisation
* `dconv`: Discrete difference convolution of two functions in the compact normalisation
* `iterCConv`: Iterated convolution of a function in the compact normalisation

## Notation

* `f ∗ g`: Convolution
* `f ○ g`: Difference convolution
* `f ∗^ₙ n`: Iterated convolution

## Notes

Some lemmas could technically be generalised to a division ring. Doesn't seem very useful given that
the codomain in applications is either `ℝ`, `ℝ≥0` or `ℂ`.

Similarly we could drop the commutativity assumption on the domain, but this is unneeded at this
point in time.
-/



open Finset Fintype Function
open scoped BigOperators ComplexConjugate NNReal Pointwise Indicator translate

local notation a " /ℚ " q => (q : ℚ≥0)⁻¹ • a

variable {G H R S : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-!
### Convolution of functions

In this section, we define the convolution `f ∗ g` and difference convolution `f ○ g` of functions
`f g : G → R`, and show how they interact.
-/

/-! ### Trivial character -/

section Semifield
variable [Semifield R]

/-- The trivial character. -/
def trivNChar : G → R := fun a ↦ if a = 0 then card G else 0

@[simp] lemma trivNChar_apply (a : G) : (trivNChar a : R) = if a = 0 then (card G : R) else 0 := rfl

variable [StarRing R]

@[simp] lemma conj_trivNChar : conj (trivNChar : G → R) = trivNChar := by
  ext; simp; split_ifs <;> simp

@[simp] lemma conjneg_trivNChar : conjneg (trivNChar : G → R) = trivNChar := by
  ext; simp; split_ifs <;> simp

@[simp] lemma isSelfAdjoint_trivNChar : IsSelfAdjoint (trivNChar : G → R) := conj_trivNChar

end Semifield

/-! ### Convolution -/

section Semifield
variable [Semifield R] [CharZero R] {f g : G → R}

lemma conv_apply_eq_smul_ddconv (f g : G → R) (a : G) :
    (f ∗ g) a = (f ∗ᵈ g) a /ℚ Fintype.card G := by
  rw [conv_apply, expect, eq_comm]
  congr 3
  refine card_nbij' (fun b ↦ (b, a - b)) Prod.fst ?_ ?_ ?_ ?_ <;>
    simp [Set.LeftInvOn, Set.MapsTo, eq_sub_iff_add_eq', eq_comm]

lemma conv_eq_smul_ddconv (f g : G → R) : f ∗ g = (f ∗ᵈ g) /ℚ Fintype.card G :=
  funext <| conv_apply_eq_smul_ddconv _ _

@[simp] lemma conv_trivNChar (f : G → R) : f ∗ trivNChar = f := by
  ext a; simp [conv_eq_expect_sub, card_univ, NNRat.smul_def, mul_comm]

@[simp] lemma trivNChar_conv (f : G → R) : trivNChar ∗ f = f := by
  rw [conv_comm, conv_trivNChar]

variable [StarRing R]

lemma dconv_apply_eq_smul_dddconv (f g : G → R) (a : G) :
    (f ○ g) a = (f ○ᵈ g) a /ℚ Fintype.card G := by
  rw [dconv_apply, expect, eq_comm]
  congr 3
  refine card_nbij' (fun b ↦ (a + b, b)) Prod.snd ?_ ?_ ?_ ?_ <;>
    simp [Set.MapsTo, Set.LeftInvOn, eq_sub_iff_add_eq, eq_comm]

lemma dconv_eq_smul_dddconv (f g : G → R) : (f ○ g) = (f ○ᵈ g) /ℚ Fintype.card G :=
  funext <| dconv_apply_eq_smul_dddconv _ _

@[simp] lemma dconv_trivNChar (f : G → R) : f ○ trivNChar = f := by
  rw [← conv_conjneg, conjneg_trivNChar, conv_trivNChar]

@[simp] lemma trivNChar_dconv (f : G → R) : trivNChar ○ f = conjneg f := by
  rw [← conv_conjneg, trivNChar_conv]

-- lemma indicator_one_conv_Set.indicator_apply (s t : Finset G) (a : G) :
--     (𝟭_[s, R] ∗ 𝟭_[t]) a = ((s ×ˢ t).filter fun x : G × G ↦ x.1 + x.2 = a).card := by
--   simp only [conv_apply, Set.indicator_apply, ← ite_and, filter_comm, boole_mul, expect_boole]
--   simp_rw [← mem_product, filter_univ_mem]

-- lemma indicator_one_dconv_Set.indicator_apply (s t : Finset G) (a : G) :
--     (𝟭_[s, R] ○ 𝟭_[t]) a = ((s ×ˢ t).filter fun x : G × G ↦ x.1 - x.2 = a).card := by
--   simp only [dconv_apply, Set.indicator_apply, ← ite_and, filter_comm, boole_mul, expect_boole,
--     apply_ite conj, map_one, map_zero, Pi.conj_apply]
--   simp_rw [← mem_product, filter_univ_mem]

end Semifield

section Semifield
variable [Semifield R] [CharZero R]

@[simp] lemma one_conv_one : (1 : G → R) ∗ 1 = 1 := by ext; simp [conv_eq_expect_add, *]

variable [StarRing R]

@[simp] lemma one_dconv_one : (1 : G → R) ○ 1 = 1 := by ext; simp [dconv_eq_expect_add, *]

end Semifield

/-! ### Iterated convolution -/

section Semifield
variable [Semifield R] [CharZero R] {f g : G → R} {n : ℕ}

/-- Iterated convolution. -/
def iterCConv (f : G → R) : ℕ → G → R
  | 0 => trivNChar
  | n + 1 => iterCConv f n ∗ f

infixl:78 " ∗^ₙ " => iterCConv

@[simp] lemma iterCConv_zero (f : G → R) : f ∗^ₙ 0 = trivNChar := rfl
@[simp] lemma iterCConv_one (f : G → R) : f ∗^ₙ 1 = f := trivNChar_conv _

lemma iterCConv_succ (f : G → R) (n : ℕ) : f ∗^ₙ (n + 1) = f ∗^ₙ n ∗ f := rfl
lemma iterCConv_succ' (f : G → R) (n : ℕ) : f ∗^ₙ (n + 1) = f ∗ f ∗^ₙ n := conv_comm _ _

lemma iterCConv_add (f : G → R) (m : ℕ) : ∀ n, f ∗^ₙ (m + n) = f ∗^ₙ m ∗ f ∗^ₙ n
  | 0 => by simp
  | n + 1 => by simp [← add_assoc, iterCConv_succ', iterCConv_add, conv_left_comm]

lemma iterCConv_mul (f : G → R) (m : ℕ) : ∀ n : ℕ, f ∗^ₙ (m * n) = f ∗^ₙ m ∗^ₙ n
  | 0 => rfl
  | n + 1 => by simp [mul_add_one, iterCConv_succ, iterCConv_add, iterCConv_mul]

lemma iterCConv_mul' (f : G → R) (m n : ℕ) : f ∗^ₙ (m * n) = f ∗^ₙ n ∗^ₙ m := by
  rw [mul_comm, iterCConv_mul]

lemma iterCConv_conv_distrib (f g : G → R) : ∀ n, (f ∗ g) ∗^ₙ n = f ∗^ₙ n ∗ g ∗^ₙ n
  | 0 => (conv_trivNChar _).symm
  | n + 1 => by simp_rw [iterCConv_succ, iterCConv_conv_distrib, conv_conv_conv_comm]

@[simp] lemma zero_iterCConv : ∀ {n}, n ≠ 0 → (0 : G → R) ∗^ₙ n = 0
  | 0, hn => by cases hn rfl
  | n + 1, _ => conv_zero _

@[simp] lemma smul_iterCConv [Monoid H] [DistribMulAction H R] [IsScalarTower H R R]
    [SMulCommClass H R R] (c : H) (f : G → R) : ∀ n, (c • f) ∗^ₙ n = c ^ n • f ∗^ₙ n
  | 0 => by simp
  | n + 1 => by simp_rw [iterCConv_succ, smul_iterCConv _ _ n, pow_succ, mul_smul_conv_comm]

lemma comp_iterCConv [Semifield S] [CharZero S] (m : R →+* S) (f : G → R) :
    ∀ n, m ∘ (f ∗^ₙ n) = m ∘ f ∗^ₙ n
  | 0 => by ext; simp; split_ifs <;> simp
  | n + 1 => by simp [iterCConv_succ, comp_conv, comp_iterCConv]

lemma expect_iterCConv (f : G → R) : ∀ n, 𝔼 a, (f ∗^ₙ n) a = (𝔼 a, f a) ^ n
  | 0 => by simp [card_univ, NNRat.smul_def]
  | n + 1 => by simp only [iterCConv_succ, expect_conv, expect_iterCConv, pow_succ]

@[simp] lemma iterCConv_trivNChar : ∀ n, (trivNChar : G → R) ∗^ₙ n = trivNChar
  | 0 => rfl
  | _n + 1 => (conv_trivNChar _).trans <| iterCConv_trivNChar _

lemma support_iterCConv_subset (f : G → R) : ∀ n, support (f ∗^ₙ n) ⊆ n • support f
  | 0 => by
    simp only [iterCConv_zero, zero_smul, support_subset_iff, Ne, ite_eq_right_iff, exists_prop,
      not_forall, Set.mem_zero, and_imp, forall_eq, imp_true_iff, trivNChar_apply]
  | n + 1 =>
    (support_conv_subset _ _).trans <| Set.add_subset_add_right <| support_iterCConv_subset _ _

lemma map_iterCConv [Semifield S] [CharZero S] (m : R →+* S) (f : G → R) (a : G)
    (n : ℕ) : m ((f ∗^ₙ n) a) = (m ∘ f ∗^ₙ n) a := congr_fun (comp_iterCConv m _ _) _

variable [StarRing R]

@[simp] lemma conj_iterCConv (f : G → R) : ∀ n, conj (f ∗^ₙ n) = conj f ∗^ₙ n
  | 0 => by simp
  | n + 1 => by simp [iterCConv_succ, conj_iterCConv]

@[simp] lemma conjneg_iterCConv (f : G → R) : ∀ n, conjneg (f ∗^ₙ n) = conjneg f ∗^ₙ n
  | 0 => by simp
  | n + 1 => by simp [iterCConv_succ, conjneg_iterCConv]

lemma iterCConv_dconv_distrib (f g : G → R) : ∀ n, (f ○ g) ∗^ₙ n = f ∗^ₙ n ○ g ∗^ₙ n
  | 0 => (dconv_trivNChar _).symm
  | n + 1 => by simp_rw [iterCConv_succ, iterCConv_dconv_distrib, conv_dconv_conv_comm]

-- lemma indicator_one_iterCConv_apply (s : Finset G) (n : ℕ) (a : G) :
--     (𝟭_[ℝ] s ∗^ₙ n) a = #{x ∈ piFinset fun _i ↦ s | ∑ i, x i = a} := by
--   induction' n with n ih generalizing a
--   · simp [apply_ite card, eq_comm]
--   simp_rw [iterCConv_succ, conv_eq_expect_sub', ih, Set.indicator_apply, boole_mul, expect_ite,
--     filter_univ_mem, expect_const_zero, add_zero, ← Nat.cast_expect, ← Finset.card_sigma,
--     Nat.cast_inj]
--   refine Finset.card_bij (fun f _ ↦ Fin.cons f.1 f.2) _ _ _
--   · simp only [Fin.expect_cons, eq_sub_iff_add_eq', mem_sigma, mem_filter, mem_piFinset, and_imp]
--     refine fun bf hb hf ha ↦ ⟨Fin.cases _ _, ha⟩
--     · exact hb
--     · simpa only [Fin.cons_succ]
--   · simp only [Sigma.ext_iff, Fin.cons_eq_cons, heq_iff_eq, imp_self, imp_true_iff, forall_const,
--       Sigma.forall]
--   · simp only [mem_filter, mem_piFinset, mem_sigma, exists_prop, Sigma.exists, and_imp,
--       eq_sub_iff_add_eq', and_assoc]
--     exact fun f hf ha ↦
--       ⟨f 0, Fin.tail f, hf _, fun _ ↦ hf _, (Fin.expect_univ_succ _).symm.trans ha,
--         Fin.cons_self_tail _⟩

end Semifield

section Field
variable [Field R] [CharZero R]

@[simp] lemma balance_iterCConv (f : G → R) : ∀ {n}, n ≠ 0 → balance (f ∗^ₙ n) = balance f ∗^ₙ n
  | 0, h => by cases h rfl
  | 1, _ => by simp
  | n + 2, _ => by simp [iterCConv_succ _ (n + 1), balance_iterCConv _ n.succ_ne_zero]

end Field

namespace NNReal
variable {f : G → ℝ≥0}

@[simp, norm_cast]
lemma coe_iterCConv (f : G → ℝ≥0) (n : ℕ) (a : G) : (↑((f ∗^ₙ n) a) : ℝ) = ((↑) ∘ f ∗^ₙ n) a :=
  map_iterCConv NNReal.toRealHom _ _ _

end NNReal
end

/- Source module: APAP.Prereqs.FourierTransform.Compact -/
section
/-!
# Compact Fourier transform

This file defines the compact Fourier transform for finite groups and shows the
Parseval-Plancherel identity and Fourier inversion formula for it.
-/



noncomputable section

open AddChar Finset Fintype Function MeasureTheory RCLike
open scoped ComplexConjugate ComplexOrder Indicator

variable {G γ : Type*} [AddCommGroup G] [Fintype G] {f : G → ℂ} {ψ : AddChar G ℂ} {n : ℕ}

/-- The discrete Fourier transform. -/
def cft (f : G → ℂ) : AddChar G ℂ → ℂ := fun ψ ↦ ⟪ψ, f⟫ₙ_[ℂ]

lemma cft_apply (f : G → ℂ) (ψ : AddChar G ℂ) : cft f ψ = ⟪ψ, f⟫ₙ_[ℂ] := rfl

@[simp] lemma cft_zero : cft (0 : G → ℂ) = 0 := by ext; simp [cft_apply]

@[simp] lemma cft_add (f g : G → ℂ) : cft (f + g) = cft f + cft g := by
  ext; simp [wInner_add_right, cft_apply]

@[simp] lemma cft_neg (f : G → ℂ) : cft (-f) = - cft f := by ext; simp [cft_apply]

@[simp] lemma cft_sub (f g : G → ℂ) : cft (f - g) = cft f - cft g := by
  ext; simp [wInner_sub_right, cft_apply]

@[simp] lemma cft_const (a : ℂ) (hψ : ψ ≠ 0) : cft (const G a) ψ = 0 := by
  simp only [cft_apply, wInner_cWeight_eq_expect, inner_apply', const_apply, ← expect_mul,
    ← map_expect, expect_eq_zero_iff_ne_zero.2 hψ, map_zero, zero_mul]

@[simp] lemma cft_smul {𝕝 : Type*} [CommSemiring 𝕝] [StarRing 𝕝] [Algebra 𝕝 ℂ] [StarModule 𝕝 ℂ]
    [IsScalarTower 𝕝 ℂ ℂ] (c : 𝕝) (f : G → ℂ) :  cft (c • f) = c • cft f := by
  ext; simp [wInner_smul_right, cft_apply]

/-- **Parseval-Plancherel identity** for the discrete Fourier transform. -/
@[simp] lemma wInner_one_cft (f g : G → ℂ) : ⟪cft f, cft g⟫_[ℂ] = ⟪f, g⟫ₙ_[ℂ] := by
  classical
  unfold cft
  simp_rw [wInner_one_eq_sum, wInner_cWeight_eq_expect, inner_apply', map_expect, map_mul,
    starRingEnd_self_apply, expect_mul, mul_expect, ← expect_sum_comm,
    mul_mul_mul_comm _ (conj <| f _), ← sum_mul, ← AddChar.inv_apply_eq_conj, ← map_neg_eq_inv,
    ← map_add_eq_mul, AddChar.sum_apply_eq_ite]
  simp [add_neg_eq_zero, card_univ, Fintype.card_ne_zero, NNRat.smul_def]

/-- **Parseval-Plancherel identity** for the discrete Fourier transform. -/
@[simp] lemma dL2Norm_cft [MeasurableSpace G] [DiscreteMeasurableSpace G] (f : G → ℂ) :
    ‖cft f‖_[2] = ‖f‖ₙ_[2] := by
  refine (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).1 <| Complex.ofReal_injective ?_
  push_cast
  simpa [cLpNorm, dLpNorm, RCLike.wInner_cWeight_self, wInner_one_self] using wInner_one_cft f f

/-- **Fourier inversion** for the discrete Fourier transform. -/
lemma cft_inversion (f : G → ℂ) (a : G) : ∑ ψ, cft f ψ * ψ a = f a := by
  classical
  simp_rw [cft, wInner_cWeight_eq_expect, inner_apply', expect_mul, ← expect_sum_comm,
    mul_right_comm _ (f _), ← sum_mul, ← AddChar.inv_apply_eq_conj, inv_mul_eq_div,
    ← map_sub_eq_div, AddChar.sum_apply_eq_ite, sub_eq_zero, ite_mul, zero_mul,
    Fintype.expect_ite_eq]
  simp [NNRat.smul_def (K := ℂ), Fintype.card_ne_zero]

/-- **Fourier inversion** for the discrete Fourier transform. -/
lemma cft_inversion' (f : G → ℂ) : ∑ ψ, cft f ψ • ⇑ψ = f := by ext; simpa using cft_inversion _ _

lemma dft_cft_doubleDualEmb (f : G → ℂ) (a : G) : dft (cft f) (doubleDualEmb a) = f (-a) := by
  simp [← cft_inversion f (-a), dft_apply, wInner_one_eq_sum, map_neg_eq_inv,
    AddChar.inv_apply_eq_conj]

lemma cft_dft_doubleDualEmb (f : G → ℂ) (a : G) : cft (dft f) (doubleDualEmb a) = f (-a) := by
  simp [← dft_inversion f (-a), cft_apply, wInner_cWeight_eq_expect, map_neg_eq_inv,
    AddChar.inv_apply_eq_conj]

lemma dft_cft (f : G → ℂ) : dft (cft f) = f ∘ doubleDualEquiv.symm ∘ Neg.neg := by
  ext; simp [← dft_cft_doubleDualEmb]

lemma cft_dft (f : G → ℂ) : cft (dft f) = f ∘ doubleDualEquiv.symm ∘ Neg.neg := by
  ext; simp [← cft_dft_doubleDualEmb]

lemma cft_injective : Injective (cft : (G → ℂ) → AddChar G ℂ → ℂ) := fun f g h ↦
  funext fun a ↦ (cft_inversion _ _).symm.trans <| by rw [h, cft_inversion]

lemma cft_inv (ψ : AddChar G ℂ) (hf : IsSelfAdjoint f) : cft f ψ⁻¹ = conj (cft f ψ) := by
  simp_rw [cft_apply, wInner_cWeight_eq_expect, inner_apply, map_expect, AddChar.inv_apply',
    map_mul, AddChar.inv_apply_eq_conj, Complex.conj_conj, (hf.apply _).conj_eq]

@[simp]
lemma cft_conj (f : G → ℂ) (ψ : AddChar G ℂ) : cft (conj f) ψ = conj (cft f ψ⁻¹) := by
  simp only [cft_apply, wInner_cWeight_eq_expect, inner_apply, map_expect, map_mul, ← inv_apply',
    ← inv_apply_eq_conj, inv_inv, Pi.conj_apply]

lemma cft_conjneg_apply (f : G → ℂ) (ψ : AddChar G ℂ) : cft (conjneg f) ψ = conj (cft f ψ) := by
  simp only [cft_apply, wInner_cWeight_eq_expect, inner_apply, conjneg_apply, map_expect, map_mul,
    RCLike.conj_conj]
  refine Fintype.expect_equiv (Equiv.neg _) _ _ fun i ↦ ?_
  simp only [Equiv.neg_apply, ← inv_apply_eq_conj, ← inv_apply', inv_apply]

@[simp]
lemma cft_conjneg (f : G → ℂ) : cft (conjneg f) = conj (cft f) := funext <| cft_conjneg_apply _

@[simp] lemma cft_balance (f : G → ℂ) (hψ : ψ ≠ 0) : cft (balance f) ψ = cft f ψ := by
  simp only [balance, Pi.sub_apply, cft_sub, cft_const _ hψ, sub_zero]

@[simp] lemma cft_trivNChar [DecidableEq G] : cft (trivNChar : G → ℂ) = 1 := by
  ext; simp [cft_apply, wInner_cWeight_eq_expect, NNRat.smul_def]

@[simp] lemma cft_one : cft (1 : G → ℂ) = trivChar :=
  dft_injective <| by classical rw [dft_trivChar, dft_cft, Pi.one_comp]

@[simp] lemma cft_indicator_one_zero (s : Finset G) : cft 𝟭_[(s : Set G)] 0 = s.dens := by
  simp [cft_apply, wInner_cWeight_eq_expect, inner_apply, expect_indicator_one, ← Pi.one_def,
    map_one, dens, div_eq_inv_mul]

variable [DecidableEq G]

lemma cft_conv_apply (f g : G → ℂ) (ψ : AddChar G ℂ) : cft (f ∗ g) ψ = cft f ψ * cft g ψ := by
  simp_rw [cft, wInner_cWeight_eq_expect, inner_apply, conv_eq_expect_sub', mul_expect, expect_mul,
    ← expect_product', univ_product_univ]
  refine Fintype.expect_equiv ((Equiv.prodComm _ _).trans <|
    ((Equiv.refl _).prodShear Equiv.subRight).trans <| Equiv.prodComm _ _)  _ _ fun (a, b) ↦ ?_
  simp [mul_mul_mul_comm, ← map_mul, ← map_add_eq_mul]

lemma cft_dconv_apply (f g : G → ℂ) (ψ : AddChar G ℂ) :
    cft (f ○ g) ψ = cft f ψ * conj (cft g ψ) := by
  rw [← conv_conjneg, cft_conv_apply, cft_conjneg_apply]

@[simp] lemma cft_conv (f g : G → ℂ) : cft (f ∗ g) = cft f * cft g :=
  funext <| cft_conv_apply _ _

@[simp]
lemma cft_dconv (f g : G → ℂ) : cft (f ○ g) = cft f * conj (cft g) :=
  funext <| cft_dconv_apply _ _

@[simp] lemma cft_iterCConv (f : G → ℂ) : ∀ n, cft (f ∗^ₙ n) = cft f ^ n
  | 0 => cft_trivNChar
  | n + 1 => by simp [iterCConv_succ, pow_succ, cft_iterCConv]

@[simp] lemma cft_iterCConv_apply (f : G → ℂ) (n : ℕ) (ψ : AddChar G ℂ) :
    cft (f ∗^ₙ n) ψ = cft f ψ ^ n := congr_fun (cft_iterCConv _ _) _

-- lemma dL2Norm_iterCConv (f : G → ℂ) (n : ℕ) : ‖f ∗^ₙ n‖ₙ_[2] = ‖f ^ n‖_[2] := by
--   rw [← dL2Norm_cft, cft_iterCConv, ← ENNReal.coe_two, dLpNorm_pow]
--   norm_cast
--   refine (sq_eq_sq₀ (by positivity) <| by positivity).1 ?_
--   rw [← ENNReal.coe_two, dLpNorm_pow, ← pow_mul', ← Complex.ofReal_inj]
--   push_cast
--   simp_rw [pow_mul, ← Complex.mul_conj', conj_iterConv_apply, mul_pow]
end

/- Source module: APAP.Prereqs.Rudin -/
section
/-!
# Rudin's inequality
-/



open Finset hiding card
open Fintype (card)
open Function Real MeasureTheory
open Complex (I re im)
open scoped BigOperators Nat NNReal ENNReal ComplexConjugate ComplexOrder

variable {G : Type*} [Fintype G] [AddCommGroup G] {p : ℕ}

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- **Rudin's inequality**, exponential form. -/
lemma rudin_exp_ineq (f : G → ℂ) (hf : AddDissociated <| support <| cft f) :
    𝔼 a, exp (f a).re ≤ exp (‖f‖ₙ_[2] ^ 2 / 2) := by
  have (z : ℂ) : exp (re z) ≤ cosh ‖z‖ + re (z / ‖z‖) * sinh ‖z‖ :=
    calc
      _ = _ := by obtain rfl | hz := eq_or_ne z 0 <;> simp [*]
      _ ≤ _ := exp_mul_le_cosh_add_mul_sinh (by simpa using z.abs_re_div_norm_le_one) _
  choose c hc hcf using fun ψ ↦ Complex.exists_norm_mul_eq_self (cft f ψ)
  have hc₀ (ψ) : c ψ ≠ 0 := fun h ↦ by simpa [h] using hc ψ
  have (a : G) :
    exp (f a).re ≤ ∏ ψ, (cosh ‖cft f ψ‖ + (c ψ * sinh ‖cft f ψ‖ * ψ a).re) :=
    calc
      _ = ∏ ψ, exp ((cft f ψ * ψ a).re) := by simp_rw [← exp_sum, ← Complex.re_sum, cft_inversion]
      _ ≤ ∏ ψ, (cosh ‖cft f ψ * ψ a‖ +
          (cft f ψ * ψ a / ‖cft f ψ * ψ a‖).re * sinh ‖cft f ψ * ψ a‖) := by gcongr; exact this _
      _ = ∏ ψ, (cosh ‖cft f ψ‖ + (c ψ * (cft f ψ * ψ a)
            / (c ψ * ↑‖cft f ψ‖)).re * sinh ‖cft f ψ‖) := by
          simp_rw [norm_mul, AddChar.norm_apply, mul_one, mul_div_mul_left _ _ (hc₀ _)]
      _ = _ := by
          congr with ψ
          obtain hψ | hψ := eq_or_ne (cft f ψ) 0
          · simp [hψ]
          · simp only [hcf, mul_left_comm (c _), mul_div_cancel_left₀ _ hψ, ← Complex.re_mul_ofReal,
              mul_right_comm]
  calc
    _ ≤ 𝔼 a, ∏ ψ, (cosh ‖cft f ψ‖ + (c ψ * sinh ‖cft f ψ‖ * ψ a).re) :=
        expect_le_expect fun _ _ ↦ this _
    _ = ∏ ψ, cosh ‖cft f ψ‖ :=
        AddDissociated.randomisation _ _ <| by simpa [-Complex.ofReal_sinh, hc₀]
    _ ≤ ∏ ψ, exp (‖cft f ψ‖ ^ 2 / 2) := by gcongr; exact cosh_le_exp_half_sq _
    _ = _ := by simp_rw [← exp_sum, ← sum_div, ← dL2Norm_cft, dL2Norm_sq_eq_sum_norm]

/-- **Rudin's inequality**, exponential form with absolute values. -/
lemma rudin_exp_abs_ineq (f : G → ℂ) (hf : AddDissociated <| support <| cft f) :
    𝔼 a, exp |(f a).re| ≤ 2 * exp (‖f‖ₙ_[2] ^ 2 / 2) := by
  calc
    _ ≤ 𝔼 a, (exp (f a).re + exp (-f a).re) := expect_le_expect fun _ _ ↦ exp_abs_le _
    _ = 𝔼 a, exp (f a).re + 𝔼 a, exp ((-f) a).re := by simp [expect_add_distrib]
    _ ≤ exp (‖f‖ₙ_[2] ^ 2 / 2) + exp (‖-f‖ₙ_[2] ^ 2 / 2) :=
        add_le_add (rudin_exp_ineq f hf) (rudin_exp_ineq (-f) <| by simpa using hf)
    _ = _ := by simp [two_mul]

set_option backward.isDefEq.respectTransparency false in
private lemma rudin_ineq_aux (hp : 2 ≤ p) (f : G → ℂ) (hf : AddDissociated <| support <| cft f) :
    ‖re ∘ f‖ₙ_[p] ≤ 2 * exp 2⁻¹ * sqrt p * ‖f‖ₙ_[2] := by
  wlog hfp : ‖f‖ₙ_[2] = sqrt p with H
  · obtain rfl | hf := eq_or_ne f 0
    · simp
    specialize H hp ((sqrt p / ‖f‖ₙ_[2]) • f) ?_
    · rwa [cft_smul, support_const_smul_of_ne_zero]
      positivity
    have : 0 < ‖f‖ₙ_[2] := (cLpNorm_pos two_ne_zero).2 hf
    have : 0 < √ p := by positivity
    simp_rw [Function.comp_def, Pi.smul_apply, Complex.smul_re, ← Pi.smul_def] at H
    simpa [cLpNorm_const_smul, sqrt_pos.2, ← mul_div_right_comm, mul_comm √_,
      div_le_iff₀, mul_right_comm, abs_of_nonneg, Function.comp_def, *] using H
  have hp₀ : p ≠ 0 := by positivity
  have : (‖re ∘ f‖ₙ_[↑p] / p) ^ p ≤ (2 * exp 2⁻¹) ^ p := by
    calc
      _ = 𝔼 a, |(f a).re| ^ p / p ^ p := by
          simp [div_pow, cLpNorm_pow_eq_expect_norm hp₀, expect_div]
      _ ≤ 𝔼 a, |(f a).re| ^ p / p ! := by gcongr; norm_cast; exact p.factorial_le_pow
      _ ≤ 𝔼 a, exp |(f a).re| := by gcongr; exact pow_div_factorial_le_exp _ (abs_nonneg _) _
      _ ≤ _ := rudin_exp_abs_ineq f hf
      _ ≤ 2 ^ p * exp (‖f‖ₙ_[2] ^ 2 / 2) := by gcongr; exact le_self_pow₀ one_le_two hp₀
      _ = (2 * exp 2⁻¹) ^ p := by
          rw [hfp, sq_sqrt, mul_pow, ← exp_nsmul, nsmul_eq_mul, div_eq_mul_inv]; positivity
  refine le_of_pow_le_pow_left₀ hp₀ (by positivity) ?_
  rwa [hfp, mul_assoc, mul_self_sqrt, mul_pow, ← div_le_iff₀, ← div_pow]
  all_goals positivity

/-- **Rudin's inequality**, usual form. -/
lemma rudin_ineq (hp : 2 ≤ p) (f : G → ℂ) (hf : AddDissociated <| support <| cft f) :
    ‖f‖ₙ_[p] ≤ 4 * exp 2⁻¹ * sqrt p * ‖f‖ₙ_[2] := by
  have hp₁ : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast one_le_two.trans hp
  calc
    (‖f‖ₙ_[p] : ℝ) = ‖(fun a ↦ ((f a).re : ℂ)) + I • (fun a ↦ ((f a).im : ℂ))‖ₙ_[p]
      := by congr with a; simp [mul_comm I]
    _ ≤ ‖fun a ↦ ((f a).re : ℂ)‖ₙ_[p] + ‖I • (fun a ↦ ((f a).im : ℂ))‖ₙ_[p]
      := cLpNorm_add_le hp₁
    _ = ‖re ∘ f‖ₙ_[p] + ‖re ∘ ((-I) • f)‖ₙ_[p] := by
        rw [cLpNorm_const_smul, Complex.norm_I, one_mul, ← Complex.cLpNorm_coe_comp,
          ← Complex.cLpNorm_coe_comp]
        congr
        ext a : 1
        simp
    _ ≤ 2 * exp 2⁻¹ * sqrt p * ‖f‖ₙ_[2] + 2 * exp 2⁻¹ * sqrt p * ‖(-I) • f‖ₙ_[2]
      := add_le_add (rudin_ineq_aux hp _ hf) <| rudin_ineq_aux hp _ <| by
        rwa [cft_smul, support_const_smul_of_ne_zero]; simp
    _ = 4 * exp 2⁻¹ * sqrt p * ‖f‖ₙ_[2] := by
        rw [cLpNorm_const_smul, norm_neg, Complex.norm_I, one_mul]; ring
end

/- Source module: APAP.Prereqs.Chang -/
section
/-!
# Chang's lemma
-/



open Finset Fintype Function MeasureTheory RCLike Real
open scoped ComplexConjugate ComplexOrder NNReal Indicator

variable {G : Type*} [AddCommGroup G] {f : G → ℂ} {x η : ℝ} {ψ : AddChar G ℂ}
  {Δ : Finset (AddChar G ℂ)} {m : ℕ}

local notation "𝓛" x:arg => 1 + log x⁻¹

private lemma curlog_pos (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : 0 < 𝓛 x := by
  obtain rfl | hx₀ := hx₀.eq_or_lt
  · simp
  have : 0 ≤ log x⁻¹ := by bound
  positivity

private lemma rpow_inv_neg_curlog_le (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : x⁻¹ ^ (𝓛 x)⁻¹ ≤ exp 1 := by
  obtain rfl | hx₀ := hx₀.eq_or_lt
  · simp only [inv_zero, log_zero, add_zero, inv_one, rpow_one]; positivity
  obtain rfl | hx₁ := hx₁.eq_or_lt
  · simp
  have hx := (one_lt_inv₀ hx₀).2 hx₁
  calc
    x⁻¹ ^ (𝓛 x)⁻¹ ≤ x⁻¹ ^ (log x⁻¹)⁻¹ := by
      gcongr
      · exact hx.le
      · exact log_pos hx
      · simp
    _ ≤ exp 1 := x⁻¹.rpow_inv_log_le_exp_one

noncomputable def changConst : ℝ := 32 * exp 1

lemma one_lt_changConst : 1 < changConst := by unfold changConst; bound

lemma changConst_pos : 0 < changConst := zero_lt_one.trans one_lt_changConst

namespace Mathlib.Meta.Positivity
open Lean.Meta Qq

/-- Extension for the `positivity` tactic: `changConst` is positive. -/
@[positivity changConst] meta def evalChangConst : PositivityExt where eval _ pα? _ :=
  match pα? with
  | none => pure .none
  | some _ => pure (.positive (q(changConst_pos) : Lean.Expr))

example : 0 < changConst := by positivity

end Mathlib.Meta.Positivity

lemma AddDissociated.boringEnergy_le [MeasurableSpace G] [DiscreteMeasurableSpace G] [DecidableEq G]
    [Finite G] {s : Finset G} (hs : AddDissociated (s : Set G)) (n : ℕ) :
    boringEnergy n s ≤ changConst ^ n * n ^ n * #s ^ n := by
  cases nonempty_fintype G
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    _ = (‖dft 𝟭_[(s : Set G)]‖ₙ_[↑(2 * n)] ^ (2 * n) : ℝ) := by rw [cLpNorm_dft_indicator_one_pow]
    _ ≤ (4 * rexp 2⁻¹ * Real.sqrt ↑(2 * n) * ‖dft 𝟭_[(s : Set G)]‖ₙ_[2]) ^ (2 * n) := by
        gcongr
        refine rudin_ineq (le_mul_of_one_le_right zero_le_two <| Nat.one_le_iff_ne_zero.2 hn)
          (dft 𝟭_[(s : Set G), ℂ]) ?_
        rwa [cft_dft, support_comp_eq_preimage, Set.support_indicator_one, Set.preimage_comp,
          Set.neg_preimage, addDissociated_neg, AddEquiv.addDissociated_preimage]
    _ = _ := by
        simp_rw [mul_pow, pow_mul, cL2Norm_dft_indicator_one]
        rw [← exp_nsmul, sq_sqrt (by positivity), sq_sqrt (by positivity)]
        simp_rw [← mul_pow]
        simp [changConst]
        ring_nf

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

variable [Fintype G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

private lemma α_le_one (f : G → ℂ) : ‖f‖_[1] ^ 2 / ‖f‖_[2] ^ 2 / card G ≤ 1 := by
  refine div_le_one_of_le₀ (div_le_of_le_mul₀ ?_ ?_ ?_) ?_
  any_goals positivity
  rw [dL1Norm_eq_sum_norm, dL2Norm_sq_eq_sum_norm]
  exact sq_sum_le_card_mul_sum_sq

lemma general_hoelder (hη : 0 ≤ η) (ν : G → ℝ≥0) (hfν : ∀ x, f x ≠ 0 → 1 ≤ ν x)
    (hΔ : Δ ⊆ largeSpec f η) (hm : m ≠ 0) :
    #Δ ^ (2 * m) * (η ^ (2 * m) * (‖f‖_[1] ^ 2 / ‖f‖_[2] ^ 2)) ≤
      energy m Δ (dft fun a ↦ ν a) := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  choose c norm_c hc using fun γ ↦ RCLike.exists_norm_eq_mul_self (dft f γ)
  have :=
    calc
      η * ‖f‖_[1] * #Δ ≤ ∑ γ ∈ Δ, ‖dft f γ‖ := ?_
      _ ≤ ‖∑ x, f x * ∑ γ ∈ Δ, c γ * conj (γ x)‖ := ?_
      _ ≤ ∑ x, ‖f x * ∑ γ ∈ Δ, c γ * conj (γ x)‖ := (norm_sum_le _ _)
      _ = ∑ x, ‖f x‖ * ‖∑ γ ∈ Δ, c γ * conj (γ x)‖ := by simp_rw [norm_mul]
      _ ≤ _ := inner_le_weight_mul_Lp_of_nonneg _ (p := m) ?_ _ _ (fun _ ↦ norm_nonneg _)
            fun _ ↦ norm_nonneg _
      _ = ‖f‖_[1] ^ (1 - (m : ℝ)⁻¹) * (∑ x, ‖f x‖ * ‖∑ γ ∈ Δ, c γ * conj (γ x)‖ ^ m) ^ (m⁻¹ : ℝ) :=
        by simp_rw [dL1Norm_eq_sum_norm, rpow_natCast]
  rotate_left
  · rw [← nsmul_eq_mul']
    exact card_nsmul_le_sum _ _ _ fun x hx ↦ mem_largeSpec.1 <| hΔ hx
  · simp_rw [mul_sum, mul_comm (f _), mul_assoc (c _), @sum_comm _ _ G, ← mul_sum, ← inner_apply',
      ← wInner_one_eq_sum, ← dft_apply, ← hc, ← RCLike.ofReal_sum, RCLike.norm_ofReal]
    exact le_abs_self _
  · norm_cast
    exact hm.bot_lt
  replace this := pow_le_pow_left₀ (by positivity) this m
  simp_rw [mul_pow] at this
  rw [rpow_inv_natCast_pow _ hm, ← rpow_mul_natCast, one_sub_mul,
    inv_mul_cancel₀, ← Nat.cast_pred, rpow_natCast, mul_assoc, mul_left_comm, ← pow_sub_one_mul,
    mul_assoc, mul_le_mul_iff_right₀] at this
  any_goals positivity
  replace hfν : ∀ x, ‖f x‖ ≤ ‖f x‖ * sqrt (ν x) := by
    rintro x
    obtain hfx | hfx := eq_or_ne (f x) 0
    · simp [hfx]
    · exact le_mul_of_one_le_right (norm_nonneg _) <| one_le_sqrt.2 <| NNReal.one_le_coe.2 <|
        hfν _ hfx
  replace this :=
    calc
      (‖f‖_[1] * (η ^ m * #Δ ^ m)) ^ 2
        ≤ (∑ x, ‖f x‖ * ‖∑ γ ∈ Δ, c γ * conj (γ x)‖ ^ m) ^ 2 := by gcongr
      _ ≤ (∑ x, ‖f x‖ * sqrt (ν x) * ‖∑ γ ∈ Δ, c γ * conj (γ x)‖ ^ m) ^ 2 := by
        gcongr with x; exact hfν _
      _ = (∑ x, ‖f x‖ * (sqrt (ν x) * ‖∑ γ ∈ Δ, c γ * conj (γ x)‖ ^ m)) ^ 2 := by
        simp_rw [mul_assoc]
      _ ≤ (∑ x, ‖f x‖ ^ 2) * ∑ x, (sqrt (ν x) * ‖∑ γ ∈ Δ, c γ * conj (γ x)‖ ^ m) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ‖f‖_[2] ^ 2 * ∑ x, ν x * (‖∑ γ ∈ Δ, c γ * conj (γ x)‖ ^ 2) ^ m := by
        simp_rw [dL2Norm_sq_eq_sum_norm, mul_pow, sq_sqrt (NNReal.coe_nonneg _), pow_right_comm]
        rfl
  rw [mul_rotate', mul_left_comm, mul_pow, mul_pow, ← pow_mul', ← pow_mul',
    ← div_le_iff₀' (by positivity), mul_div_assoc, mul_div_assoc] at this
  calc
    _ ≤ _ := this
    _ = ‖(_ : ℂ)‖ := Eq.symm <| RCLike.norm_of_nonneg <| sum_nonneg fun _ _ ↦ by positivity
    _ = ‖∑ γ ∈ Δ ^^ m, ∑ δ ∈ Δ ^^ m,
          (∏ i, conj (c (γ i)) * c (δ i)) * conj (dft (fun a ↦ ν a) (∑ i, γ i - ∑ i, δ i))‖ := ?_
    _ ≤ ∑ γ ∈ Δ ^^ m, ∑ δ ∈ Δ ^^ m,
          ‖(∏ i, conj (c (γ i)) * c (δ i)) * conj (dft (fun a ↦ ν a) (∑ i, γ i - ∑ i, δ i))‖ :=
      (norm_sum_le _ _).trans <| sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ = _ := by simp [energy, norm_c, norm_prod]
  · push_cast
    simp_rw [← RCLike.conj_mul, dft_apply, wInner_one_eq_sum, inner_apply', map_sum, map_mul,
      RCLike.conj_conj, mul_pow, sum_pow', sum_mul, mul_sum, @sum_comm _ _ G,
      ← AddChar.inv_apply_eq_conj, ← AddChar.neg_apply', prod_mul_prod_comm, ← AddChar.add_apply,
      ← AddChar.sum_apply, mul_left_comm (Algebra.cast (ν _ : ℝ) : ℂ), ← mul_sum, ← sub_eq_add_neg,
      sum_sub_distrib, Complex.conj_ofReal, mul_comm (Algebra.cast (ν _ : ℝ) : ℂ)]
    rfl

open scoped ComplexOrder

lemma spec_hoelder (hη : 0 ≤ η) (hΔ : Δ ⊆ largeSpec f η) (hm : m ≠ 0) :
    #Δ ^ (2 * m) * (η ^ (2 * m) * (‖f‖_[1] ^ 2 / ‖f‖_[2] ^ 2 / card G)) ≤ boringEnergy m Δ := by
  have hG : (0 : ℝ) < card G := by positivity
  simpa [boringEnergy, mul_assoc, ← Pi.one_def, ← mul_div_right_comm, ← mul_div_assoc,
    div_le_iff₀ hG, energy_nsmul, -nsmul_eq_mul, ← nsmul_eq_mul'] using
    general_hoelder hη 1 (fun (_ : G) _ ↦ le_rfl) hΔ hm

/-- **Chang's lemma**. -/
lemma chang (hf : f ≠ 0) (hη : 0 < η) :
    ∃ Δ, Δ ⊆ largeSpec f η ∧
      #Δ ≤ ⌈changConst * exp 1 * ⌈𝓛 ↑(‖f‖_[1] ^ 2 / ‖f‖_[2] ^ 2 / card G)⌉₊ / η ^ 2⌉₊ ∧
      largeSpec f η ⊆ Δ.addSpan := by
  refine exists_subset_addSpan_card_le_of_forall_addDissociated fun Δ hΔη hΔ ↦ ?_
  obtain hΔ' | hΔ' := eq_zero_or_pos #Δ
  · simp [hΔ']
  let α := ‖f‖_[1] ^ 2 / ‖f‖_[2] ^ 2 / card G
  have : 0 < α := by positivity
  set β := ⌈𝓛 α⌉₊
  have hβ : 0 < β := Nat.ceil_pos.2 (curlog_pos (by positivity) <| α_le_one _)
  have : 0 < ‖f‖_[1] := by positivity
  refine le_of_pow_le_pow_left₀ hβ.ne' zero_le <| Nat.cast_le.1 <| le_of_mul_le_mul_right ?_
    (by positivity : 0 < #Δ ^ β * (η ^ (2 * β) * α))
  push_cast
  rw [← mul_assoc, ← pow_add, ← two_mul]
  refine ((spec_hoelder hη.le hΔη hβ.ne').trans <| hΔ.boringEnergy_le _).trans ?_
  refine le_trans ?_ <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ (Nat.le_ceil _) _) ?_
  any_goals positivity
  rw [mul_right_comm, div_pow, mul_pow, mul_pow, exp_one_pow, ← pow_mul, mul_div_assoc]
  calc
    _ = (changConst * #Δ * β) ^ β := by ring
    _ ≤ (changConst * #Δ * β) ^ β * (α * exp β) := ?_
    _ ≤ (changConst * #Δ * β) ^ β * ((η / η) ^ (2 * β) * α * exp β) := by
      rw [div_self hη.ne', one_pow, one_mul]
    _ = _ := by ring
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [← inv_le_iff_one_le_mul₀' (by positivity)]
  calc
    α⁻¹ = exp (0 + log α⁻¹) := by rw [zero_add, exp_log]; positivity
    _ ≤ exp ⌈0 + log α⁻¹⌉₊ := by gcongr; exact Nat.le_ceil _
    _ ≤ exp β := by unfold β; gcongr; exact zero_le_one
end

/- Source module: ChangFreimanRuzsa.GAP.Symmetric -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/







/-!
# Symmetric progressions

Let `x : Fin d → G` be steps in an abelian group and let `L : Fin d → ℕ`. The symmetric
progression `symmetricGAP x L` consists of the combinations `∑ i, n i • x i` with `|n i| ≤ L i`.
It has at most `∏ i, (2 * L i + 1)` elements, with equality when it is proper, and it is proper as
soon as the steps admit no nonzero relation with `|n i| ≤ 2 * L i`.

## Main definitions

* `symmetricGAP x L`: the symmetric progression with steps `x` and half-widths `L`.

## Main statements

* `exists_coeff_of_mem_symmetricGAP` and `stepsHom_mem_symmetricGAP`: the elements of the
  progression are the combinations of its steps with coefficients `|n i| ≤ L i`.
* `proper_symmetricGAP` and `proper_symmetricGAP_of_injective`: conditions for properness.
* `card_symmetricGAP` and `card_symmetricGAP_le`: the number of elements.
-/



namespace ChangFreimanRuzsa

noncomputable section

/-- The progression with steps `x` whose `i`-th coefficient `n i` ranges over `|n i| ≤ L i`. -/
def symmetricGAP {G : Type*} [AddCommGroup G] {d : ℕ} (x : Fin d → G)
    (L : Fin d → ℕ) : GAP G :=
  GAP.ofSteps (stepsHom x fun i ↦ -(L i : ℤ)) x fun i ↦ 2 * L i + 1

variable {G : Type*} [AddCommGroup G] {d : ℕ} {x : Fin d → G} {L : Fin d → ℕ}

lemma toFinset_symmetricGAP [DecidableEq G] :
    (symmetricGAP x L).toFinset =
      Finset.univ.image (gapMap (stepsHom x fun i ↦ -(L i : ℤ)) x fun i ↦ 2 * L i + 1) :=
  GAP.toFinset_ofSteps fun _ ↦ Nat.succ_pos _

lemma dim_symmetricGAP_le : (symmetricGAP x L).dim ≤ d :=
  GAP.dim_ofSteps_le

/-- The point of the symmetric progression with coordinates `w` is the combination of its steps
with coefficients `w i - L i`. -/
lemma gapMap_symmetricGAP (w : (i : Fin d) → Fin (2 * L i + 1)) :
    gapMap (stepsHom x fun i ↦ -(L i : ℤ)) x (fun i ↦ 2 * L i + 1) w =
      stepsHom x fun i ↦ (w i : ℤ) - L i := by
  rw [gapMap, stepsHom_apply, stepsHom_apply, ← Finset.sum_add_distrib]
  congr with i
  rw [sub_zsmul, natCast_zsmul, neg_zsmul]
  abel

/-- Every element of the symmetric progression is a combination of its steps with coefficients
`n i` satisfying `|n i| ≤ L i`. -/
lemma exists_coeff_of_mem_symmetricGAP [DecidableEq G] {y : G}
    (hy : y ∈ (symmetricGAP x L).toFinset) :
    ∃ n : Fin d → ℤ, (∀ i, |n i| ≤ L i) ∧ y = stepsHom x n := by
  rw [toFinset_symmetricGAP] at hy
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hy
  refine ⟨fun i ↦ (w i : ℤ) - L i, ?_, gapMap_symmetricGAP w⟩
  intro i
  rw [abs_le]
  have hw := (w i).isLt
  change -(L i : ℤ) ≤ (w i : ℤ) - L i ∧ (w i : ℤ) - L i ≤ L i
  omega

/-- The points of the symmetric progression with distinct coordinates are distinct as soon as its
steps admit no nonzero relation with coefficients in the doubled range. -/
lemma injective_gapMap_symmetricGAP
    (h : ∀ n : Fin d → ℤ, (∀ i, |n i| ≤ 2 * L i) → stepsHom x n = 0 → ∀ i, n i = 0) :
    Function.Injective (gapMap (stepsHom x fun i ↦ -(L i : ℤ)) x fun i ↦ 2 * L i + 1) := by
  intro w w' hww'
  have hrel : stepsHom x
      ((fun i : Fin d ↦ (w i : ℤ) - L i) - fun i : Fin d ↦ (w' i : ℤ) - L i) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (gapMap_symmetricGAP w).symm.trans (hww'.trans (gapMap_symmetricGAP w'))
  have hbound (i : Fin d) :
      |((fun i : Fin d ↦ (w i : ℤ) - L i) - fun i : Fin d ↦ (w' i : ℤ) - L i) i| ≤ 2 * L i := by
    rw [Pi.sub_apply, abs_le]
    have hw := (w i).isLt
    have hw' := (w' i).isLt
    omega
  funext i
  exact Fin.ext (by grind [h _ hbound hrel i, Pi.sub_apply])

/-- The symmetric progression is proper as soon as its steps admit no nonzero relation with
coefficients in the doubled range. -/
lemma proper_symmetricGAP
    (h : ∀ n : Fin d → ℤ, (∀ i, |n i| ≤ 2 * L i) → stepsHom x n = 0 → ∀ i, n i = 0) :
    (symmetricGAP x L).Proper :=
  GAP.proper_ofSteps (fun _ ↦ Nat.succ_pos _) (injective_gapMap_symmetricGAP h)

lemma card_symmetricGAP [DecidableEq G]
    (h : ∀ n : Fin d → ℤ, (∀ i, |n i| ≤ 2 * L i) → stepsHom x n = 0 → ∀ i, n i = 0) :
    (symmetricGAP x L).toFinset.card = ∏ i, (2 * L i + 1) := by
  rw [toFinset_symmetricGAP, Finset.card_image_of_injective _ (injective_gapMap_symmetricGAP h)]
  simp


/-- The symmetric progression is proper when its step homomorphism is injective. -/
lemma proper_symmetricGAP_of_injective (hx : Function.Injective (stepsHom x)) :
    (symmetricGAP x L).Proper :=
  proper_symmetricGAP fun n _ hn i ↦ by simp [hx (hn.trans (map_zero _).symm)]

/-- The symmetric progression contains every combination of its steps with coefficients `n i`
satisfying `|n i| ≤ L i`. -/
lemma stepsHom_mem_symmetricGAP [DecidableEq G] {n : Fin d → ℤ} (hn : ∀ i, |n i| ≤ L i) :
    stepsHom x n ∈ (symmetricGAP x L).toFinset := by
  rw [toFinset_symmetricGAP, Finset.mem_image]
  refine ⟨fun i ↦ ⟨(n i + L i).toNat, by grind [abs_le, hn i]⟩, Finset.mem_univ _, ?_⟩
  rw [gapMap_symmetricGAP]
  congr with i
  grind [abs_le, hn i]

lemma card_symmetricGAP_le [DecidableEq G] :
    (symmetricGAP x L).toFinset.card ≤ ∏ i, (2 * L i + 1) :=
  GAP.card_toFinset_ofSteps_le fun _ ↦ Nat.succ_pos _

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.Box -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/








/-!
# Geometry of numbers for the relation lattice of a progression

This file contains the geometry of numbers used to make generalized arithmetic progressions proper.
The ambient lattice is `ℤ ^ d`, the convex body is a box, and the sublattice is the lattice of
relations among the steps of a progression.

## Main definitions and statements

- `intBox` and `natBox`: the symmetric and the nonnegative integer boxes, as intervals of `ℤ ^ d`
  for the pointwise order, with their cardinalities.
- `card_mul_prod_le_of_separated`: the packing bound. A set of points of a box that are pairwise
  far apart is small.
- `IsShort` and `HasIndependentShort`: a dilate of a box contains a vector, or a given number of
  linearly independent vectors, of a subgroup.

`ChangFreimanRuzsa.Properization.ShortRelations` applies these to the coefficient box of a
progression. `ChangFreimanRuzsa.BogolyubovRuzsa.BohrSet` uses only `IsShort`, and takes its short
lattice vectors from Minkowski's second theorem in
`ChangFreimanRuzsa.GeometryOfNumbers.MinkowskiSecond`.
-/



namespace ChangFreimanRuzsa

noncomputable section

/-! ## Integer boxes -/

section Box

variable {d : ℕ}

/-- The symmetric box of the integer vectors `v` with `|v i| ≤ m i` for every `i`. -/
def intBox (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i ↦ -(m i : ℤ)) fun i ↦ (m i : ℤ)

/-- The nonnegative box of the integer vectors `v` with `0 ≤ v i ≤ m i` for every `i`. -/
def natBox (m : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc 0 fun i ↦ (m i : ℤ)

lemma mem_intBox {m : Fin d → ℕ} {v : Fin d → ℤ} : v ∈ intBox m ↔ ∀ i, |v i| ≤ m i := by
  simp [intBox, Pi.le_def, abs_le, ← forall_and]

lemma mem_natBox {m : Fin d → ℕ} {v : Fin d → ℤ} : v ∈ natBox m ↔ ∀ i, 0 ≤ v i ∧ v i ≤ m i := by
  simp [natBox, Pi.le_def, ← forall_and]

@[simp] lemma zero_mem_intBox (m : Fin d → ℕ) : (0 : Fin d → ℤ) ∈ intBox m :=
  mem_intBox.mpr fun i ↦ by simp

lemma card_intBox (m : Fin d → ℕ) : (intBox m).card = ∏ i, (2 * m i + 1) := by
  rw [intBox, Pi.card_Icc]
  congr with i
  rw [Int.card_Icc]
  grind

lemma card_natBox (m : Fin d → ℕ) : (natBox m).card = ∏ i, (m i + 1) := by
  rw [natBox, Pi.card_Icc]
  congr with i
  simp

/-- The difference of two points of the nonnegative box of half-widths `m` lies in the symmetric
box of half-widths `m`. -/
lemma sub_mem_intBox {m : Fin d → ℕ} {v w : Fin d → ℤ} (hv : v ∈ natBox m) (hw : w ∈ natBox m) :
    v - w ∈ intBox m := by
  rw [mem_natBox] at hv hw
  rw [mem_intBox]
  intro i
  simp only [Pi.sub_apply, abs_le]
  grind [hv i, hw i]

/-- The sum of a point of the symmetric box of half-widths `m` and a point of the nonnegative box of
half-widths `m'` lies in the symmetric box of half-widths `m + m'`. -/
lemma add_mem_intBox {m m' : Fin d → ℕ} {v w : Fin d → ℤ} (hv : v ∈ intBox m)
    (hw : w ∈ natBox m') : v + w ∈ intBox fun i ↦ m i + m' i := by
  rw [mem_intBox] at hv ⊢
  rw [mem_natBox] at hw
  intro i
  simp only [Pi.add_apply, abs_le, Nat.cast_add]
  grind [abs_le.mp (hv i), hw i]

end Box

/-! ## The packing bound

A set `s` of integer points that are pairwise far apart in the box metric is sparse: the
translates of the nonnegative box of half-widths `m` by the points of `s` are disjoint, hence fit
in an enlarged box. This is the counting form of the volume packing argument. -/

section Packing

variable {d : ℕ}

/-- If any two distinct points of `s` differ by more than `m i` in some coordinate `i`, then the
translates of the nonnegative box of half-widths `m` by the points of `s` are disjoint. -/
lemma injOn_add_of_separated {s : Finset (Fin d → ℤ)} {m : Fin d → ℕ}
    (hsep : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → ∃ i, m i < |u i - w i|) :
    Set.InjOn (fun ((u, a) : (Fin d → ℤ) × (Fin d → ℤ)) ↦ u + a) ↑(s ×ˢ natBox m) := by
  rintro ⟨u, a⟩ hp ⟨u', a'⟩ hp' hsum
  obtain ⟨hu, ha⟩ := Finset.mem_product.mp hp
  obtain ⟨hu', ha'⟩ := Finset.mem_product.mp hp'
  obtain rfl : u = u' := by
    by_contra hne
    obtain ⟨i, hi⟩ := hsep u hu u' hu' hne
    grind [lt_abs, abs_le, mem_intBox.mp (sub_mem_intBox ha ha') i, congr_fun hsum i,
      Pi.add_apply, Pi.sub_apply]
  simpa using hsum

/-- The packing bound: if `s` lies in the symmetric box of half-widths `M` and any two distinct
points of `s` differ by more than `m i` in some coordinate `i`, then
`#s * ∏ i, (m i + 1) ≤ ∏ i, (2 * (M i + m i) + 1)`. -/
lemma card_mul_prod_le_of_separated {s : Finset (Fin d → ℤ)} {m M : Fin d → ℕ}
    (hbox : s ⊆ intBox M) (hsep : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → ∃ i, m i < |u i - w i|) :
    s.card * ∏ i, (m i + 1) ≤ ∏ i, (2 * (M i + m i) + 1) := by
  rw [← card_natBox, ← Finset.card_product, ← card_intBox]
  refine Finset.card_le_card_of_injOn _ ?_ (injOn_add_of_separated hsep)
  rintro ⟨u, a⟩ hp
  obtain ⟨hu, ha⟩ := Finset.mem_product.mp hp
  exact add_mem_intBox (hbox hu) ha

end Packing

/-! ## Short independent vectors

`HasIndependentShort Λ L k t` says that the `t`-dilate of the box of half-widths `L` contains `k`
linearly independent vectors of a subgroup `Λ` of `ℤ ^ d`. Linear independence is taken over `ℤ`,
which for integer vectors is the same as linear independence over `ℝ`.

The properization does not use the successive minima of `Λ`. The relation lattice of a
progression in `ℤ` does not have full rank, so only the first few minima would be defined. The
largest `k` with `HasIndependentShort Λ L k t` for a fixed `t` is defined for every `Λ`, and it is
what `GAP.shortRelationRank` uses. -/

section ShortVectors

variable {d : ℕ}

/-- `IsShort L t v` says that `|v i| ≤ t * L i` for every `i`, that is, `v` lies in the `t`-dilate
of the box of half-widths `L`. -/
def IsShort (L : Fin d → ℕ) (t : ℝ) (v : Fin d → ℤ) : Prop := ∀ i, |(v i : ℝ)| ≤ t * L i

/-- `HasIndependentShort Λ L k t` says that the `t`-dilate of the box of half-widths `L` contains
`k` linearly independent vectors of `Λ`. -/
def HasIndependentShort (Λ : AddSubgroup (Fin d → ℤ)) (L : Fin d → ℕ) (k : ℕ) (t : ℝ) : Prop :=
  ∃ v : Fin k → (Fin d → ℤ), LinearIndependent ℤ v ∧ ∀ j, v j ∈ Λ ∧ IsShort L t (v j)

end ShortVectors

end

end ChangFreimanRuzsa
end

/- Source module: APAP.Mathlib.Analysis.Normed.Ring.Basic -/
section
variable {R : Type*} [SeminormedRing R] {a b c : R}

lemma norm_one_sub_mul (ha : ‖a‖ ≤ 1) : ‖c - a * b‖ ≤ ‖c - a‖ + ‖1 - b‖ := by
  calc ‖c - a * b‖ = ‖(c - a) + a * (1 - b)‖ := by noncomm_ring
    _ ≤ ‖c - a‖ + ‖1 - b‖ := by grw [norm_add_le, norm_mul_le, ha, one_mul]

lemma norm_one_sub_mul' (hb : ‖b‖ ≤ 1) : ‖c - a * b‖ ≤ ‖1 - a‖ + ‖c - b‖ :=
  (norm_one_sub_mul (R := Rᵐᵒᵖ) hb).trans_eq (add_comm _ _)

lemma nnnorm_one_sub_mul (ha : ‖a‖₊ ≤ 1) : ‖c - a * b‖₊ ≤ ‖c - a‖₊ + ‖1 - b‖₊ :=
  norm_one_sub_mul ha

lemma nnnorm_one_sub_mul' (hb : ‖b‖₊ ≤ 1) : ‖c - a * b‖₊ ≤ ‖1 - a‖₊ + ‖c - b‖₊ :=
  norm_one_sub_mul' hb
end

/- Source module: APAP.Prereqs.LpNorm.Discrete.Basic -/
section
/-!
# Lp norms
-/



open Finset Function Real
open scoped BigOperators ComplexConjugate ENNReal NNReal Indicator translate mu

namespace MeasureTheory
variable {ι G 𝕜 E R : Type*} [Finite ι] {mι : MeasurableSpace ι} [DiscreteMeasurableSpace ι]

omit [Finite ι] in
lemma cLpNorm_pow_eq_card_inv_mul_dLpNorm_pow [Fintype ι] {n : ℕ} (hn₀ : n ≠ 0) (f : ι → ℂ) :
    ‖f‖ₙ_[n] ^ n = (Fintype.card ι : ℝ)⁻¹ * ‖f‖_[n] ^ n := by
  rw [cLpNorm_pow_eq_expect_norm hn₀, dLpNorm_pow_eq_sum_norm hn₀]
  simp [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]

/-! ### Indicator -/

section Indicator
variable [RCLike R] {s : Finset ι} {p : ℝ≥0}

lemma dLpNorm_rpow_indicator_one (hp : p ≠ 0) (s : Finset ι) :
    ‖𝟭_[(s : Set ι), R]‖_[p] ^ (p : ℝ) = #s := by
  classical
  cases nonempty_fintype ι
  have : ∀ x, (ite (x ∈ s) 1 0 : ℝ) ^ (p : ℝ) =
    ite (x ∈ s) (1 ^ (p : ℝ)) (0 ^ (p : ℝ)) := fun x ↦ by split_ifs <;> simp
  simp [dLpNorm_rpow_eq_sum_norm, hp, Set.indicator_apply, apply_ite norm, -sum_const,
    card_eq_sum_ones]

lemma dLpNorm_indicator_one (hp : p ≠ 0) (s : Finset ι) :
    ‖𝟭_[(s : Set ι), R]‖_[p] = #s ^ (p⁻¹ : ℝ) := by
  refine (eq_rpow_inv ?_ ?_ ?_).2 (dLpNorm_rpow_indicator_one ?_ _) <;> positivity

lemma dLpNorm_pow_indicator_one {p : ℕ} (hp : p ≠ 0) (s : Finset ι) :
    ‖𝟭_[(s : Set ι), R]‖_[p] ^ (p : ℝ) = #s := by
  simpa using dLpNorm_rpow_indicator_one (Nat.cast_ne_zero.2 hp) s

lemma dL2Norm_sq_indicator_one (s : Finset ι) : ‖𝟭_[(s : Set ι), R]‖_[2] ^ 2 = #s := by
  simpa using dLpNorm_pow_indicator_one two_ne_zero s

@[simp] lemma dL2Norm_indicator_one (s : Finset ι) : ‖𝟭_[(s : Set ι), R]‖_[2] = Real.sqrt #s := by
  rw [eq_comm, sqrt_eq_iff_eq_sq, dL2Norm_sq_indicator_one] <;> positivity

@[simp] lemma dL1Norm_indicator_one (s : Finset ι) : ‖𝟭_[(s : Set ι), R]‖_[1] = #s := by
  simpa using dLpNorm_pow_indicator_one one_ne_zero s

lemma dLpNorm_mu (hp : 1 ≤ p) (hs : s.Nonempty) : ‖μ_[R] s‖_[p] = #s ^ ((p : ℝ)⁻¹ - 1) := by
  rw [mu, dLpNorm_const_smul ((#s)⁻¹ : R) (𝟭_[(s : Set ι), R]), dLpNorm_indicator_one, norm_inv,
    RCLike.norm_natCast, inv_mul_eq_div, ← Real.rpow_sub_one] <;> positivity

lemma dLpNorm_mu_le (hp : 1 ≤ p) : ‖μ_[R] s‖_[p] ≤ #s ^ (p⁻¹ - 1 : ℝ) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp only [mu_empty, dLpNorm_zero, card_empty, CharP.cast_eq_zero, NNReal.coe_inv]
    positivity
  · exact (dLpNorm_mu hp hs).le

@[simp] lemma dL1Norm_mu (hs : s.Nonempty) : ‖μ_[R] s‖_[1] = 1 := by
  simpa using dLpNorm_mu le_rfl hs

lemma dL1Norm_mu_le_one : ‖μ_[R] s‖_[1] ≤ 1 := by simpa using dLpNorm_mu_le le_rfl

@[simp] lemma dL2Norm_mu (hs : s.Nonempty) : ‖μ_[R] s‖_[2] = #s ^ (-2⁻¹ : ℝ) := by
  have : (2⁻¹ - 1 : ℝ) = -2⁻¹ := by norm_num
  simpa [sqrt_eq_rpow, this] using dLpNorm_mu one_le_two (R := R) hs

end Indicator

/-! ### Translation -/

section dLpNorm
variable {mG : MeasurableSpace G} [DiscreteMeasurableSpace G] [AddCommGroup G] [Finite G]
  {p : ℝ≥0∞}

@[simp]
lemma dLpNorm_translate [NormedAddCommGroup E] (a : G) (f : G → E) : ‖τ a f‖_[p] = ‖f‖_[p] := by
  cases nonempty_fintype G
  obtain p | p := p
  · simp only [dLinftyNorm_eq_iSup_norm, ENNReal.none_eq_top, translate_apply]
    exact (Equiv.subRight _).iSup_congr fun _ ↦ rfl
  obtain rfl | hp := eq_or_ne p 0
  · simp only [dLpNorm_exponent_zero, ENNReal.some_eq_coe, ENNReal.coe_zero]
  · simp only [dLpNorm_eq_sum_norm hp, ENNReal.some_eq_coe, translate_apply]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight _) _ _ fun _ ↦ rfl

@[simp] lemma dLpNorm_conjneg [RCLike E] (f : G → E) : ‖conjneg f‖_[p] = ‖f‖_[p] := by
  cases nonempty_fintype G
  simp only [conjneg, dLpNorm_conj]
  obtain p | p := p
  · simp only [dLinftyNorm_eq_iSup_norm, ENNReal.none_eq_top]
    exact (Equiv.neg _).iSup_congr fun _ ↦ rfl
  obtain rfl | hp := eq_or_ne p 0
  · simp only [dLpNorm_exponent_zero, ENNReal.some_eq_coe, ENNReal.coe_zero]
  · simp only [dLpNorm_eq_sum_norm hp, ENNReal.some_eq_coe]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun _ ↦ rfl

lemma dLpNorm_translate_sum_sub_le [NormedAddCommGroup E] (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (a : ι → G) (f : G → E) : ‖τ (∑ i ∈ s, a i) f - f‖_[p] ≤ ∑ i ∈ s, ‖τ (a i) f - f‖_[p] := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s ih hs =>
  calc
    _ = ‖τ (∑ j ∈ s, a j) (τ (a i) f - f) + (τ (∑ j ∈ s, a j) f - f)‖_[p] := by
      rw [sum_cons, translate_add', translate_sub_right, sub_add_sub_cancel]
    _ ≤ ‖τ (∑ j ∈ s, a j) (τ (a i) f - f)‖_[p] + ∑ j ∈ s, ‖(τ (a j) f - f)‖_[p] := by
      grw [dLpNorm_add_le hp, hs]
    _ = _ := by rw [dLpNorm_translate, sum_cons]

end dLpNorm
end MeasureTheory
end

/- Source module: ChangFreimanRuzsa.BogolyubovRuzsa.Fourier -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/










/-!
# Fourier analysis for Chang's theorem

Let `X` be a finite subset of a finite abelian group with `#(X + X) ≤ κ * #X` and `2 ≤ κ`.

## Main statements

* `card_pow_three_le_mul_addEnergy`: `#X ^ 3 ≤ κ * E[X]`, where `E[X]` is the additive energy.
* `mem_add_sub_add_of_card_add_le_of_forall_largeSpec`: every `x` with `‖1 - ψ x‖ ≤ 4⁻¹` for
  every `ψ` in the large spectrum of `𝟭_[X]` at threshold `η = √(8 * κ)⁻¹` lies in
  `X + X - (X + X)`.
* `exists_card_le_largeSpec_subset_addSpan`: Chang's lemma in `ZMod q`, which puts the large
  spectrum in the span of a small set `Δ` of characters.
* `mem_add_sub_add_of_largeSpec_subset_addSpan`: the same inclusion with the large spectrum replaced
  by `Δ` and the width `4⁻¹` by `(4 * (#Δ + 1))⁻¹`.
* `exists_frequency_chord_le`: every character `ψ` of `ZMod q` has a frequency `r` such that
  `‖1 - ψ x‖ ≤ 2 * π * |a| / q` for every integer `a` with `(a : ZMod q) = r * x`.

The discrete Fourier transform, large spectra and Chang's lemma come from the APAP library, and the
additive energy from Mathlib.
-/



namespace ChangFreimanRuzsa

open Finset Fintype MeasureTheory RCLike
open scoped BigOperators Combinatorics.Additive ComplexConjugate NNReal Pointwise

/-- The indicator function `𝟭_[s, R]` of a set `s`, with values `0` and `1` in `R`. -/
local notation3 "𝟭_[" s ", " R "]" => Set.indicator s fun _ ↦ (1 : R)

/-- The indicator function `𝟭_[s]` of a set `s`, with values in a type given by the context. -/
local notation3 "𝟭_[" s "]" => 𝟭_[s, _]

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-! ## Additive energy -/

section Energy

variable [DecidableEq G]

/-- The fourth moment `boringEnergy 2 s` of APAP is the additive energy `E[s]`. -/
lemma boringEnergy_two_eq_addEnergy [Finite G] (s : Finset G) : boringEnergy 2 s = E[s] := by
  cases nonempty_fintype G
  rw [boringEnergy_eq, addEnergy_eq_sum_sq]
  push_cast
  congr with x
  rw [iterConv_succ, iterConv_one, indicator_one_ddconv_indicator_one_eq_sum]

/-- If `X` is nonempty and `#(X + X) ≤ κ * #X`, then `#X ^ 3 ≤ κ * E[X]`. -/
lemma card_pow_three_le_mul_addEnergy {X : Finset G} {κ : ℝ} (hX : X.Nonempty)
    (hXX : #(X + X) ≤ κ * #X) : #X ^ 3 ≤ κ * E[X] := by
  have hX₀ : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  nlinarith [(by exact_mod_cast le_card_add_mul_addEnergy X X :
      (#X : ℝ) ^ 2 * #X ^ 2 ≤ #(X + X) * E[X]),
    mul_le_mul_of_nonneg_right hXX (Nat.cast_nonneg (α := ℝ) E[X])]

end Energy

/-! ## Characters in a span -/

section Span

private lemma norm_one_sub_zpow_le {z : ℂ} (hz : ‖z‖ = 1) {e : ℤ}
    (he : e = -1 ∨ e = 0 ∨ e = 1) : ‖1 - z ^ e‖ ≤ ‖1 - z‖ := by
  rcases he with rfl | rfl | rfl
  · rw [zpow_neg_one, Complex.inv_eq_conj hz]
    simpa using (RCLike.norm_conj (1 - z)).le
  · simp
  · rw [zpow_one]

private lemma norm_one_sub_prod_le_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (hf : ∀ i ∈ s, ‖f i‖ = 1) : ‖1 - ∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖1 - f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    apply (norm_one_sub_mul (c := 1) (hf a (mem_insert_self a s)).le).trans
    gcongr
    apply ih
    intro i hi
    exact hf i (mem_insert_of_mem hi)

variable [Finite G]

/-- If `ψ` lies in the span of `Δ`, then `‖1 - ψ x‖ ≤ ∑ γ ∈ Δ, ‖1 - γ x‖`. -/
lemma norm_one_sub_apply_le_sum_of_mem_addSpan {Δ : Finset (AddChar G ℂ)} {ψ : AddChar G ℂ}
    (hψ : ψ ∈ Δ.addSpan) (x : G) : ‖1 - ψ x‖ ≤ ∑ γ ∈ Δ, ‖1 - γ x‖ := by
  obtain ⟨e, he, rfl⟩ := mem_addSpan.1 hψ
  rw [AddChar.sum_apply]
  simp_rw [AddChar.zsmul_apply]
  refine (norm_one_sub_prod_le_sum ?_).trans ?_
  · intro γ _
    rw [norm_zpow, AddChar.norm_apply, one_zpow]
  · apply sum_le_sum
    intro γ _
    exact norm_one_sub_zpow_le (AddChar.norm_apply γ x) (he γ)

end Span

/-! ## Large spectrum -/

section LargeSpec

variable [DecidableEq G] [Fintype G]

/-- Fourier inversion for the function `(𝟭_[X] ∗ᵈ^ 2) ○ᵈ (𝟭_[X] ∗ᵈ^ 2)`, whose Fourier transform
is `‖dft 𝟭_[X] ψ‖ ^ 4`. -/
private lemma expect_norm_dft_pow_four_mul_apply (X : Finset G) (x : G) :
    𝔼 ψ, (‖dft 𝟭_[(X : Set G), ℂ] ψ‖ : ℂ) ^ 4 * ψ x =
      ((𝟭_[(X : Set G), ℂ] ∗ᵈ^ 2) ○ᵈ (𝟭_[(X : Set G)] ∗ᵈ^ 2)) x := by
  rw [← dft_inversion ((𝟭_[(X : Set G), ℂ] ∗ᵈ^ 2) ○ᵈ (𝟭_[(X : Set G)] ∗ᵈ^ 2)) x]
  congr with ψ
  rw [dft_dddconv_apply, dft_iterConv, Pi.pow_apply, map_pow, ← mul_pow, Complex.mul_conj']
  ring

/-- The function `(𝟭_[X] ∗ᵈ^ 2) ○ᵈ (𝟭_[X] ∗ᵈ^ 2)` vanishes outside `X + X - (X + X)`. -/
private lemma iterConv_two_dddconv_apply_eq_zero {X : Finset G} {x : G}
    (hx : x ∉ (X + X) - (X + X)) :
    ((𝟭_[(X : Set G), ℂ] ∗ᵈ^ 2) ○ᵈ (𝟭_[(X : Set G)] ∗ᵈ^ 2)) x = 0 := by
  have h := support_iterConv_subset 𝟭_[(X : Set G), ℂ] 2
  rw [Set.support_indicator, Function.support_const one_ne_zero, Set.inter_univ, two_nsmul] at h
  apply Function.notMem_support.1
  intro hmem
  apply hx
  rw [← mem_coe, coe_sub, coe_add]
  exact Set.sub_subset_sub h h (support_dddconv_subset _ _ hmem)

variable [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The fourth moment of `dft 𝟭_[X]` is the additive energy of `X`. -/
lemma expect_norm_dft_indicator_pow_four (X : Finset G) :
    𝔼 ψ, ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4 = E[X] := by
  rw [← boringEnergy_two_eq_addEnergy, ← cLpNorm_pow_eq_expect_norm (by norm_num)]
  simpa using cLpNorm_dft_indicator_one_pow 2 X

omit [DecidableEq G] in
/-- The second moment of `dft 𝟭_[X]` is `#X`. -/
lemma expect_norm_dft_indicator_sq (X : Finset G) :
    𝔼 ψ, ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 2 = #X := by
  rw [← cLpNorm_pow_eq_expect_norm (by norm_num)]
  simp

/-- If `x ∉ X + X - (X + X)`, then `E[X] ≤ 𝔼 ψ, ‖dft 𝟭_[X] ψ‖ ^ 4 * ‖1 - ψ x‖`. -/
private lemma addEnergy_le_expect_norm_dft_pow_four_mul {X : Finset G} {x : G}
    (hx : x ∉ (X + X) - (X + X)) :
    (E[X] : ℝ) ≤ 𝔼 ψ, ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4 * ‖1 - ψ x‖ := by
  have h : (E[X] : ℂ) = 𝔼 ψ, (‖dft 𝟭_[(X : Set G), ℂ] ψ‖ : ℂ) ^ 4 * (1 - ψ x) := by
    simp_rw [mul_sub, mul_one]
    rw [expect_sub_distrib, expect_norm_dft_pow_four_mul_apply,
      iterConv_two_dddconv_apply_eq_zero hx, sub_zero]
    exact_mod_cast (expect_norm_dft_indicator_pow_four X).symm
  rw [← Complex.norm_natCast E[X], h]
  refine (norm_expect_le (K := ℝ)).trans_eq ?_
  simp

/-- If `‖1 - ψ x‖ ≤ ε` on the large spectrum at threshold `η`, then
`𝔼 ψ, ‖dft 𝟭_[X] ψ‖ ^ 4 * ‖1 - ψ x‖ ≤ ε * E[X] + 2 * η ^ 2 * #X ^ 3`. -/
private lemma expect_norm_dft_pow_four_mul_le {X : Finset G} {η ε : ℝ} (hε : 0 ≤ ε) {x : G}
    (hx : ∀ ψ ∈ largeSpec 𝟭_[(X : Set G)] η, ‖1 - ψ x‖ ≤ ε) :
    𝔼 ψ, ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4 * ‖1 - ψ x‖ ≤ ε * E[X] + 2 * (η * #X) ^ 2 * #X := by
  trans 𝔼 ψ, (ε * ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4 +
    2 * (η * #X) ^ 2 * ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 2)
  · apply expect_le_expect
    intro ψ _
    by_cases hψ : ψ ∈ largeSpec 𝟭_[(X : Set G)] η
    · nlinarith [mul_le_mul_of_nonneg_left (hx ψ hψ)
          (by positivity : 0 ≤ ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4),
        (by positivity : 0 ≤ 2 * (η * #X) ^ 2 * ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 2)]
    · nlinarith [mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans_eq (by norm_num [AddChar.norm_apply]) : ‖1 - ψ x‖ ≤ 2)
          (by positivity : 0 ≤ ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4),
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (by simpa using hψ : ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ < η * #X).le 2)
          (by positivity : 0 ≤ 2 * ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 2),
        mul_nonneg hε (by positivity : 0 ≤ ‖dft 𝟭_[(X : Set G), ℂ] ψ‖ ^ 4)]
  · rw [expect_add_distrib, ← mul_expect, ← mul_expect, expect_norm_dft_indicator_pow_four,
      expect_norm_dft_indicator_sq]

/-- Let `‖1 - ψ x‖ ≤ ε` for every `ψ` in the large spectrum of `𝟭_[X]` at threshold `η`. If
`ε * E[X] + 2 * η ^ 2 * #X ^ 3 < E[X]`, then `x ∈ X + X - (X + X)`. -/
lemma mem_add_sub_add_of_forall_largeSpec_norm_one_sub_le {X : Finset G} {η ε : ℝ} (hε : 0 ≤ ε)
    (hεη : ε * E[X] + 2 * (η * #X) ^ 2 * #X < E[X]) {x : G}
    (hx : ∀ ψ ∈ largeSpec 𝟭_[(X : Set G)] η, ‖1 - ψ x‖ ≤ ε) : x ∈ (X + X) - (X + X) := by
  by_contra hmem
  exact ((expect_norm_dft_pow_four_mul_le hε hx).trans_lt hεη).not_ge
    (addEnergy_le_expect_norm_dft_pow_four_mul hmem)

/-- If `#(X + X) ≤ κ * #X` with `2 ≤ κ`, every `x` with `‖1 - ψ x‖ ≤ 4⁻¹` for every `ψ` in the
large spectrum of `𝟭_[X]` at threshold `√(8 * κ)⁻¹` lies in `X + X - (X + X)`. -/
lemma mem_add_sub_add_of_card_add_le_of_forall_largeSpec {X : Finset G} {κ : ℝ} (hκ : 2 ≤ κ)
    (hX : X.Nonempty) (hXX : #(X + X) ≤ κ * #X) {x : G}
    (hx : ∀ ψ ∈ largeSpec 𝟭_[(X : Set G)] (Real.sqrt (8 * κ)⁻¹), ‖1 - ψ x‖ ≤ 4⁻¹) :
    x ∈ (X + X) - (X + X) := by
  refine mem_add_sub_add_of_forall_largeSpec_norm_one_sub_le (by norm_num) ?_ hx
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (card_pow_three_le_mul_addEnergy hX hXX)
      (by positivity : (0 : ℝ) ≤ (8 * κ)⁻¹),
    mul_inv_cancel₀ (by positivity : 8 * κ ≠ 0),
    (by exact_mod_cast addEnergy_self_pos hX : (0 : ℝ) < E[X])]

/-- If `#(X + X) ≤ κ * #X` with `2 ≤ κ` and the large spectrum of `𝟭_[X]` at threshold
`√(8 * κ)⁻¹` lies in the span of `Δ`, then every `x` with `‖1 - ψ x‖ ≤ (4 * (#Δ + 1))⁻¹` for
every `ψ ∈ Δ` lies in `X + X - (X + X)`. -/
lemma mem_add_sub_add_of_largeSpec_subset_addSpan {X : Finset G} {κ : ℝ} (hκ : 2 ≤ κ)
    (hX : X.Nonempty) (hXX : #(X + X) ≤ κ * #X) {Δ : Finset (AddChar G ℂ)}
    (hΔ : largeSpec 𝟭_[(X : Set G)] (Real.sqrt (8 * κ)⁻¹) ⊆ Δ.addSpan) {x : G}
    (hx : ∀ ψ ∈ Δ, ‖1 - ψ x‖ ≤ (4 * (#Δ + 1) : ℝ)⁻¹) : x ∈ (X + X) - (X + X) := by
  apply mem_add_sub_add_of_card_add_le_of_forall_largeSpec hκ hX hXX
  intro ψ hψ
  refine ((norm_one_sub_apply_le_sum_of_mem_addSpan (hΔ hψ) x).trans (sum_le_sum hx)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_inv_le_iff₀ (by positivity)]
  linarith

end LargeSpec

/-- **Chang's lemma** in `ZMod q`. The large spectrum of `𝟭_[X]` at threshold `η` lies in the span
of a subset `Δ` of itself with `#Δ ≤ ⌈changConst * exp 1 * ⌈1 + log (q / #X)⌉₊ / η ^ 2⌉₊`. -/
lemma exists_card_le_largeSpec_subset_addSpan {q : ℕ} [NeZero q] {X : Finset (ZMod q)}
    (hX : X.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ Δ ⊆ largeSpec 𝟭_[(X : Set (ZMod q))] η,
      #Δ ≤ ⌈changConst * Real.exp 1 * ⌈1 + Real.log (#X / q : ℝ)⁻¹⌉₊ / η ^ 2⌉₊ ∧
      largeSpec 𝟭_[(X : Set (ZMod q))] η ⊆ Δ.addSpan := by
  simpa [sq, hX.ne_empty] using chang (f := 𝟭_[(X : Set (ZMod q)), ℂ])
    (Function.ne_iff.2 ⟨hX.choose, by simp [hX.choose_spec]⟩) hη

/-! ## Frequencies

Chord widths `‖1 - ψ x‖` are the analytic form of the Bohr condition. The construction of a
progression inside a Bohr set works instead with integer representatives `a` of the products
`r * x` of frequencies with group elements, together with bounds on `|a|`. -/

/-- Every character `ψ` of `ZMod q` is given by a frequency `r`, and
`‖1 - ψ x‖ ≤ 2 * π * |a| / q` for every integer `a` with `(a : ZMod q) = r * x`. -/
lemma exists_frequency_chord_le {q : ℕ} [NeZero q] (ψ : AddChar (ZMod q) ℂ) :
    ∃ r : ZMod q, ∀ (x : ZMod q) (a : ℤ), (a : ZMod q) = r * x →
      ‖1 - ψ x‖ ≤ 2 * Real.pi * |(a : ℝ)| / q := by
  obtain ⟨r, rfl⟩ := AddChar.zmodAddEquiv.surjective ψ
  use r
  intro x a ha
  have hψ : AddChar.zmodAddEquiv r x = ZMod.stdAddChar (a : ZMod q) := by
    rw [ha]
    rfl
  rw [hψ, ZMod.stdAddChar_coe, norm_sub_rev]
  convert Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * a / q) using 1
  · congr 3
    push_cast
    ring
  · simp [abs_of_nonneg Real.pi_pos.le]

end

end ChangFreimanRuzsa
end

/- Source module: TauCeti.Algebra.Module.ZLattice.Covolume -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# The covolume of a lattice in an inner product space

In a finite-dimensional real inner product space, equipped with the volume measure of its inner
product, the square of the covolume of a `ℤ`-lattice is the determinant of the Gram matrix of any
of its `ℤ`-bases. This is the metric form of `ZLattice.covolume_eq_det`, which computes the
covolume in the coordinate space `ι → ℝ` as the absolute determinant of a basis.

The Gram determinant is computed from inner products alone, so this identity expresses the
covolume, a measure-theoretic invariant of the lattice, through the metric data of any of its
bases. In particular the covolume does not depend on a choice of coordinates, and two lattices
with the same Gram matrix in some bases have the same covolume.

## Main results

* `ZLattice.covolume_sq_eq_det_gram`: `covolume L ^ 2` is the determinant of the Gram matrix of
  any `ℤ`-basis of `L`.
-/



open Module MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The square of the covolume of a lattice in a finite-dimensional real inner product space is
the determinant of the Gram matrix of any `ℤ`-basis of the lattice. -/
theorem _root_.ZLattice.covolume_sq_eq_det_gram (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    ZLattice.covolume L ^ 2 = (Matrix.gram ℝ fun i ↦ (b i : E)).det := by
  have hcard : finrank ℝ E = Fintype.card ι := by
    rw [← ZLattice.rank ℝ L, finrank_eq_card_basis b]
  let o : OrthonormalBasis ι ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard.symm).symm
  -- The fundamental parallelepiped of an orthonormal basis has volume `1`.
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, measureReal_def, o.volume_parallelepiped, ENNReal.toReal_one]
  -- The Gram matrix is `Mᵀ M`, where `M` is the matrix of the lattice basis in orthonormal
  -- coordinates.
  have hM : o.toBasis.toMatrix ((↑) ∘ b) = Matrix.of fun i j ↦ o.repr (b j : E) i := by
    ext i j
    simp [Basis.toMatrix_apply]
  have hgram : (Matrix.gram ℝ fun i ↦ (b i : E)).det = o.toBasis.det ((↑) ∘ b) ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul, Matrix.det_conjTranspose,
      star_trivial, Basis.det_apply, hM, sq]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis, hvol, hgram, mul_one, sq_abs]

end TauCeti
end

/- Source module: TauCeti.Algebra.Module.Lattice -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/








/-!
# Full submodule lattices

This file provides generic results about full submodules over fraction fields. It relates bases and
ranks of full submodules to their ambient spaces. It also extends integral linear equivalences
between full submodules to rational linear equivalences of their ambient spaces, and proves that
rational linear equivalences preserve fullness. Finally, a free full lattice over an integral
domain rationalizes to its ambient vector space over the fraction field.

## Main declarations

* `Module.Basis.span_range_extendOfIsLattice`: the span of an extended lattice basis is the
  lattice.
* `TauCeti.Submodule.IsLattice.toAddSubgroup_eq_closure_range_extendOfIsLattice`: the additive
  closure of an extended lattice basis is the lattice's underlying additive subgroup.
* `Submodule.toAddSubgroup_submoduleOf`: taking the underlying additive subgroup commutes
  with restricting a submodule to another submodule.
* `TauCeti.Submodule.IsLattice.finrank_eq_finrank`: a full lattice and its ambient space have the
  same finrank.
* `LinearEquiv.extendOfIsLattice`: extension of an `R`-linear equivalence between
  full submodules to their ambient `K`-vector spaces.
* `TauCeti.Submodule.IsLattice.isBaseChange_subtype`: the inclusion of a free full lattice
  submodule into its ambient vector space over the fraction field is a base change.
* `TauCeti.Submodule.rationalizationEquiv`: the canonical equivalence from the scalar extension
  of a free full lattice submodule to its ambient vector space.
* `TauCeti.TensorProduct.unitTmulEquiv`: a finite free module is the full lattice of unit pure
  tensors in its scalar extension.
* `TauCeti.TensorProduct.rationalizationEquiv_baseChange_unitTmulEquiv`: rationalizing that
  unit-tensor lattice returns the scalar extension one started from.

## References

* See N. Bourbaki, *Commutative Algebra*, Chapter VII, §4 for lattice theory over Dedekind domains.
-/



open Module TensorProduct

namespace TauCeti

universe u v w

section

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The `R`-span of the ambient `K`-basis obtained from an `R`-basis of a lattice is the lattice
itself. -/
theorem _root_.Module.Basis.span_range_extendOfIsLattice {κ : Type*} {N : Submodule R V}
    [N.IsLattice K] (b : Basis κ R N) :
    Submodule.span R (Set.range (b.extendOfIsLattice K)) = N := by
  have hrange : Set.range (b.extendOfIsLattice K) = Set.range (N.subtype ∘ b) :=
    congrArg Set.range (funext fun i ↦ Basis.extendOfIsLattice_apply K b i)
  rw [hrange, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- The `R`-finrank of a free full lattice in `V` equals the `K`-finrank of the ambient space. -/
theorem Submodule.IsLattice.finrank_eq_finrank
    (N : Submodule R V) [N.IsLattice K] [Module.Free R N] :
    Module.finrank R N = Module.finrank K V := by
  -- `R` embeds in the field `K`, so it is nontrivial, and a nontrivial commutative ring satisfies
  -- the strong rank condition that comparing the two bases needs.
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  let b := Module.Free.chooseBasis R N
  exact congr_arg Cardinal.toNat
    (b.mk_eq_rank''.symm.trans (b.extendOfIsLattice K).mk_eq_rank'')

end

section

/-- Taking the underlying additive subgroup commutes with restricting a submodule to another
submodule. -/
theorem _root_.Submodule.toAddSubgroup_submoduleOf {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] (p q : Submodule R V) :
    (p.submoduleOf q).toAddSubgroup = p.toAddSubgroup.addSubgroupOf q.toAddSubgroup := rfl

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The additive subgroup generated by an extended basis of a full `ℤ`-submodule is the submodule's
underlying additive subgroup. -/
theorem Submodule.IsLattice.toAddSubgroup_eq_closure_range_extendOfIsLattice
    {N : Submodule ℤ V} [N.IsLattice ℚ] {κ : Type*} (b : Basis κ ℤ N) :
    N.toAddSubgroup = AddSubgroup.closure (Set.range (b.extendOfIsLattice ℚ)) := by
  apply AddSubgroup.toIntSubmodule.injective
  rw [AddSubgroup.toIntSubmodule_closure, Module.Basis.span_range_extendOfIsLattice,
    Submodule.toIntSubmodule_toAddSubgroup, Submodule.restrictScalars_self]

end

section

variable {R : Type*} {K : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
variable [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- Extend an `R`-linear equivalence between full submodules uniquely to their ambient
`K`-vector spaces. -/
noncomputable def _root_.LinearEquiv.extendOfIsLattice {S : Submodule R V} {T : Submodule R W}
    [S.IsLattice K] [T.IsLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) : V ≃ₗ[K] W :=
  let b := Module.Free.chooseBasis R S
  (b.extendOfIsLattice K).equiv ((b.map e).extendOfIsLattice K) (Equiv.refl _)

/-- The ambient extension of a full-submodule equivalence agrees with it on the submodule. -/
@[simp]
theorem _root_.LinearEquiv.extendOfIsLattice_apply {S : Submodule R V} {T : Submodule R W}
    [S.IsLattice K] [T.IsLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) (x : S) :
    LinearEquiv.extendOfIsLattice e (x : V) = (e x : W) := by
  let b := Module.Free.chooseBasis R S
  have h : (LinearEquiv.extendOfIsLattice e).toLinearMap.restrictScalars R ∘ₗ S.subtype =
      T.subtype ∘ₗ e.toLinearMap := by
    apply b.ext
    intro i
    dsimp only [b]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap]
    rw [← Basis.extendOfIsLattice_apply K (Module.Free.chooseBasis R S) i]
    -- Expose the constructed basis equivalence so `Basis.equiv_apply` can identify its values.
    unfold LinearEquiv.extendOfIsLattice
    rw [Basis.equiv_apply, Basis.extendOfIsLattice_apply, Basis.map_apply, Equiv.refl_apply]
  exact LinearMap.congr_fun h x

/-- A `K`-linear equivalence extending a given equivalence of full submodules is the
canonical extension. -/
theorem _root_.LinearEquiv.eq_extendOfIsLattice {S : Submodule R V} {T : Submodule R W}
    [S.IsLattice K] [T.IsLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) (f : V ≃ₗ[K] W)
    (h : ∀ x : S, f (x : V) = (e x : W)) : f = LinearEquiv.extendOfIsLattice e := by
  apply LinearEquiv.toLinearMap_injective
  apply (Module.Free.chooseBasis R S).extendOfIsLattice K |>.ext
  intro i
  rw [Basis.extendOfIsLattice_apply]
  exact (h (Module.Free.chooseBasis R S i)).trans
    (LinearEquiv.extendOfIsLattice_apply e (Module.Free.chooseBasis R S i)).symm

/-- The ambient extension maps the source full submodule onto the target full submodule. -/
theorem _root_.LinearEquiv.extendOfIsLattice_map {S : Submodule R V} {T : Submodule R W}
    [S.IsLattice K] [T.IsLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) :
    S.map ((LinearEquiv.extendOfIsLattice e).restrictScalars R).toLinearMap = T := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : (e (⟨x, hx⟩ : S) : W) ∈ T := (e ⟨x, hx⟩).2
    rw [← LinearEquiv.extendOfIsLattice_apply] at hmem
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toLinearMap] using hmem
  · intro y hy
    let yT : T := ⟨y, hy⟩
    let xS : S := e.symm yT
    refine ⟨(xS : V), xS.2, ?_⟩
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.extendOfIsLattice_apply] using congr_arg Subtype.val (e.apply_symm_apply yT)

end

namespace Submodule

namespace IsLattice

variable {R : Type u} {K : Type v} {V' : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']

/-- The inclusion of a free full lattice submodule over an integral domain into its ambient vector
space over the fraction field exhibits that space as base change from `R` to `K`. -/
theorem isBaseChange_subtype (S : Submodule R V') [Module.Free R S] [S.IsLattice K] :
    IsBaseChange K S.subtype := by
  have : Module.IsTorsionFree R K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (IsFractionRing.injective R K)
  let b := Module.Free.chooseBasis R S
  let e : K ⊗[R] S ≃ₗ[K] V' :=
    (b.baseChange K).equiv (b.extendOfIsLattice K) (Equiv.refl _)
  have hmap : (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R K S 1) =
      S.subtype := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
      LinearEquiv.coe_coe, Submodule.subtype_apply]
    rw [← Module.Basis.baseChange_apply K b i, Basis.equiv_apply,
      Basis.extendOfIsLattice_apply, Equiv.refl_apply]
  exact IsBaseChange.of_equiv e fun x ↦ DFunLike.congr_fun hmap x

end IsLattice

variable {R : Type u} {K : Type v} {V' : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']

/-- The canonical equivalence from the scalar extension of a free full lattice submodule to its
ambient vector space. -/
noncomputable def rationalizationEquiv (S : Submodule R V') [Module.Free R S] [S.IsLattice K] :
    K ⊗[R] S ≃ₗ[K] V' :=
  (IsLattice.isBaseChange_subtype S).equiv

/-- The rationalization equivalence sends a pure tensor to scalar multiplication of the embedded
lattice vector. This equation characterizes the equivalence. -/
@[simp]
theorem rationalizationEquiv_tmul (S : Submodule R V') [Module.Free R S] [S.IsLattice K]
    (k : K) (x : S) : rationalizationEquiv S (k ⊗ₜ[R] x) = k • (x : V') :=
  (IsLattice.isBaseChange_subtype S).equiv_tmul k x

/-- The inverse rationalization equivalence sends an embedded lattice vector to the corresponding
unit pure tensor. -/
@[simp]
theorem rationalizationEquiv_symm_coe (S : Submodule R V') [Module.Free R S] [S.IsLattice K]
    (x : S) : (rationalizationEquiv S).symm (x : V') = 1 ⊗ₜ[R] x :=
  (IsLattice.isBaseChange_subtype S).equiv_symm_apply x

variable {V : Type u} {W : Type v}
variable [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup W] [Module ℚ W]

/-- A rational linear equivalence maps a full integral submodule to a full integral submodule. -/
theorem IsLattice.map (S : Submodule ℤ V) [S.IsLattice ℚ] (e : V ≃ₗ[ℚ] W) :
    (S.map (e.restrictScalars ℤ).toLinearMap).IsLattice ℚ where
  fg := Submodule.FG.map (e.restrictScalars ℤ).toLinearMap
    _root_.Submodule.IsLattice.fg
  span_eq_top := by
    simp [Submodule.map_coe, Submodule.span_image_linearEquiv,
      _root_.Submodule.IsLattice.span_eq_top]

end Submodule

namespace TensorProduct

variable {R : Type u} {K : Type v} {M : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

omit [IsDomain R] [IsFractionRing R K] [Module.Free R M] [Module.Finite R M] in
/-- The unit pure tensors are the `R`-span of the base change of any basis. -/
theorem range_mk_one_eq_span {ι : Type*} (b : Basis ι R M) :
    LinearMap.range (TensorProduct.mk R K M 1) =
      Submodule.span R (Set.range (b.baseChange K)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span R)
    (congrArg Set.range (funext fun i ↦ (Basis.baseChange_apply K b i).symm))

section UnitTensorLattice

variable {R : Type u} {K : Type v} {M : Type w}
variable [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommMonoid M] [Module R M] [Module.Finite R M]

/-- The unit pure tensors form a full lattice in the scalar extension of a finite module. -/
instance isLattice_range_mk_one :
    (LinearMap.range (TensorProduct.mk R K M 1)).IsLattice K where
  fg := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  span_eq_top := by
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul k m =>
      rw [tmul_eq_smul_one_tmul]
      exact Submodule.smul_mem _ k (Submodule.subset_span ⟨m, rfl⟩)

end UnitTensorLattice

variable (R K M) in
/-- A finite free module is canonically isomorphic to the lattice of unit pure tensors in its
scalar extension. -/
noncomputable def unitTmulEquiv : M ≃ₗ[R] LinearMap.range (TensorProduct.mk R K M 1) :=
  LinearEquiv.ofInjective _ (Module.Flat.tensorProduct_mk_injective R M K)

/-- The lattice of unit pure tensors is free, being a copy of the module it comes from. -/
instance free_range_mk_one :
    Module.Free R (LinearMap.range (TensorProduct.mk R K M 1)) :=
  Module.Free.of_equiv (unitTmulEquiv R K M)

omit [IsDomain R] [Module.Finite R M] in
/-- The unit-tensor equivalence sends a vector to its unit pure tensor. This equation
characterizes the equivalence. -/
@[simp]
theorem coe_unitTmulEquiv_apply (m : M) :
    (unitTmulEquiv R K M m : K ⊗[R] M) = 1 ⊗ₜ[R] m := by
  rw [unitTmulEquiv, LinearEquiv.ofInjective_apply, TensorProduct.mk_apply]

omit [IsDomain R] [Module.Finite R M] in
/-- The inverse unit-tensor equivalence recovers a vector from its unit pure tensor. -/
@[simp]
theorem unitTmulEquiv_symm_tmul (m : M)
    (h : (1 : K) ⊗ₜ[R] m ∈ LinearMap.range (TensorProduct.mk R K M 1)) :
    (unitTmulEquiv R K M).symm ⟨1 ⊗ₜ[R] m, h⟩ = m := by
  apply (unitTmulEquiv R K M).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (coe_unitTmulEquiv_apply m).symm

/-- Rationalizing the unit-tensor lattice recovers the scalar extension it sits in: base-changing
the unit-tensor equivalence and then rationalizing is the identity. -/
@[simp]
theorem rationalizationEquiv_baseChange_unitTmulEquiv (x : K ⊗[R] M) :
    Submodule.rationalizationEquiv (LinearMap.range (TensorProduct.mk R K M 1))
        (LinearEquiv.baseChange R K M _ (unitTmulEquiv R K M) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k m =>
    rw [LinearEquiv.baseChange_tmul, Submodule.rationalizationEquiv_tmul,
      coe_unitTmulEquiv_apply]
    exact (tmul_eq_smul_one_tmul k m).symm

/-- The bundled form of `rationalizationEquiv_baseChange_unitTmulEquiv`. -/
theorem unitTmulEquiv_baseChange_trans_rationalizationEquiv :
    (LinearEquiv.baseChange R K M _ (unitTmulEquiv R K M)).trans
        (Submodule.rationalizationEquiv (LinearMap.range (TensorProduct.mk R K M 1))) =
      LinearEquiv.refl K (K ⊗[R] M) :=
  LinearEquiv.ext rationalizationEquiv_baseChange_unitTmulEquiv

end TensorProduct

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.Basic -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/






/-!
# Integral symmetric lattices

An integral symmetric lattice in a rational vector space consists of a full finitely generated
`ℤ`-submodule together with a symmetric `ℚ`-bilinear form whose values on the lattice are
integers.  The integrality condition is expressed using Mathlib's
`LinearMap.BilinForm.dualSubmodule`: the carrier is contained in its dual submodule.

The form restricts to a canonical `ℤ`-bilinear form on the carrier.  Conversely, a finite
`ℚ`-basis and an integral symmetric Gram matrix construct an integral lattice.

## References

* `TauCetiRoadmap/IntegralLattices/README.md`
* `TauCetiRoadmap/IntegralLattices/Suggested.lean`

## Main definitions

* `TauCeti.IntegralLattice`: an integral symmetric lattice in a rational vector space.
* `TauCeti.IntegralLattice.IsNondegenerate`: the nondegeneracy mixin for an integral lattice.
* `TauCeti.IntegralLattice.form_mem_one`: the rational form takes integer values on lattice vectors.
* `TauCeti.IntegralLattice.le_dualSubmodule_of_le_carrier`: every submodule of the carrier is
  integral for the lattice form.
* `TauCeti.IntegralLattice.rationalBasis`: the ambient `ℚ`-basis extending a chosen `ℤ`-basis of
  the carrier.
* `TauCeti.IntegralLattice.integralForm`: the induced `ℤ`-bilinear form on the carrier.
* `TauCeti.IntegralLattice.ofSubmodule`: constructor from a full submodule, symmetric form, and
  integrality proof.
* `TauCeti.IntegralLattice.ofBasis`: the lattice spanned by a basis on which a given form is
  integral.
* `TauCeti.IntegralLattice.ofBasis.basis`: the canonical carrier basis induced by a rational basis.
* `TauCeti.IntegralLattice.ofGramMatrix`: the lattice and form determined by an integral
  symmetric Gram matrix.
* `TauCeti.IntegralLattice.ofGramMatrix.basis`: the canonical carrier basis induced by a rational
  basis.
-/



open Module

namespace TauCeti

universe u

variable (V : Type u) [AddCommGroup V] [Module ℚ V]

/-- An integral symmetric lattice in a rational vector space.

The field `le_dual` says exactly that the form takes integer values on pairs of vectors in
`carrier`. -/
structure IntegralLattice where
  /-- The full `ℤ`-submodule underlying the lattice. -/
  carrier : Submodule ℤ V
  /-- The rational symmetric bilinear form on the ambient vector space. -/
  form : LinearMap.BilinForm ℚ V
  /-- The carrier is finitely generated and spans the ambient rational vector space. -/
  isLattice : carrier.IsLattice ℚ
  /-- The rational bilinear form is symmetric. -/
  isSymm : form.IsSymm
  /-- Every vector of the carrier lies in its dual submodule. -/
  le_dual : carrier ≤ form.dualSubmodule carrier

namespace IntegralLattice

variable {V}

/-- The carrier of an integral lattice is a Mathlib lattice. -/
instance (L : IntegralLattice V) : L.carrier.IsLattice ℚ := L.isLattice

/-- An integral lattice coerces to the type of its vectors. -/
instance : CoeSort (IntegralLattice V) (Type u) := ⟨fun L ↦ L.carrier⟩

/-- An integral lattice coerces to its rational bilinear form. -/
instance : CoeFun (IntegralLattice V) fun _ ↦ V → V → ℚ :=
  ⟨fun L x y ↦ L.form x y⟩

@[simp]
theorem coe_form_apply (L : IntegralLattice V) (x y : V) : L x y = L.form x y := rfl

/-- The flipped rational bilinear form of an integral lattice equals the form itself. -/
@[simp]
theorem form_flip (L : IntegralLattice V) : L.form.flip = L.form :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ L.isSymm.eq y x

/-- The value of the rational form on lattice vectors is integral. -/
theorem form_mem_one (L : IntegralLattice V) (x y : L) :
    L.form x y ∈ (1 : Submodule ℤ ℚ) :=
  L.le_dual x.2 (y : V) y.2

/-- Every ambient submodule contained in the carrier is integral for the lattice form. -/
theorem le_dualSubmodule_of_le_carrier (L : IntegralLattice V) {N : Submodule ℤ V}
    (hN : N ≤ L.carrier) : N ≤ L.form.dualSubmodule N := by
  intro x hx
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro y hy
  exact L.le_dual (hN hx) y (hN hy)

/-- The chosen `ℤ`-basis of an integral lattice extends to a `ℚ`-basis of the ambient space. -/
noncomputable def rationalBasis (L : IntegralLattice V) :
    Basis (Module.Free.ChooseBasisIndex ℤ L) ℚ V :=
  (Module.Free.chooseBasis ℤ L).extendOfIsLattice ℚ

@[simp]
theorem rationalBasis_apply (L : IntegralLattice V) (i : Module.Free.ChooseBasisIndex ℤ L) :
    L.rationalBasis i = (Module.Free.chooseBasis ℤ L i : V) :=
  Basis.extendOfIsLattice_apply ℚ (Module.Free.chooseBasis ℤ L) i

/-- The ambient rational vector space of an integral lattice is finite-dimensional. -/
theorem finiteDimensional (L : IntegralLattice V) : FiniteDimensional ℚ V :=
  Module.Finite.of_basis L.rationalBasis

/-- The `ℤ`-finrank of the carrier of an integral lattice equals the `ℚ`-finrank of the ambient
space. -/
theorem finrank_carrier (L : IntegralLattice V) :
    Module.finrank ℤ L = Module.finrank ℚ V :=
  congr_arg Cardinal.toNat (Submodule.IsLattice.rank' ℚ L.carrier)

/-- Two integral lattices are equal if their carriers and rational forms are equal. -/
@[ext]
theorem ext {L M : IntegralLattice V} (hcarrier : L.carrier = M.carrier)
    (hform : L.form = M.form) : L = M := by
  cases L
  cases M
  cases hcarrier
  cases hform
  rfl

/-- An integral lattice is nondegenerate when its ambient rational bilinear form is
nondegenerate. This is a mixin rather than a field of `IntegralLattice`, so degenerate lattices
remain objects of the same type. -/
class IsNondegenerate (L : IntegralLattice V) : Prop where
  /-- The rational bilinear form has trivial kernel. -/
  nondegenerate : L.form.Nondegenerate

/-- The ambient form of a nondegenerate integral lattice is nondegenerate. -/
theorem form_nondegenerate (L : IntegralLattice V) [L.IsNondegenerate] :
    L.form.Nondegenerate :=
  IsNondegenerate.nondegenerate

/-- The integral bilinear form induced on the carrier.

This is the integral-valued restriction of `L.form`, obtained from Mathlib's canonical pairing
between a submodule and its dual submodule. -/
noncomputable def integralForm (L : IntegralLattice V) : LinearMap.BilinForm ℤ L :=
  (L.form.dualSubmoduleToDual L.carrier).comp (Submodule.inclusion L.le_dual)

/-- The integral form recovers the rational form after coercion to `ℚ`. -/
@[simp]
theorem integralForm_cast (L : IntegralLattice V) (x y : L) :
    (L.integralForm x y : ℚ) = L.form x y := by
  rw [integralForm, LinearMap.comp_apply, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply]
  exact L.form.dualSubmoduleParing_spec (Submodule.inclusion L.le_dual x) y

/-- An inclusion of carriers with the same ambient form preserves the integral form. -/
theorem integralForm_inclusion (L M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier) (x y : L) :
    M.integralForm (Submodule.inclusion hle x) (Submodule.inclusion hle y) =
      L.integralForm x y := by
  apply Int.cast_injective (α := ℚ)
  rw [M.integralForm_cast, L.integralForm_cast, hform]
  simp only [Submodule.coe_inclusion]

/-- The induced integral form is symmetric. -/
theorem isSymm_integralForm (L : IntegralLattice V) : L.integralForm.IsSymm := by
  constructor
  intro x y
  exact Int.cast_injective (by rw [L.integralForm_cast, L.integralForm_cast, L.isSymm.eq])

/-- Construct an integral lattice from a full submodule, a symmetric rational bilinear form, and
an integrality proof. -/
def ofSubmodule (S : Submodule ℤ V) [hS : S.IsLattice ℚ] (B : LinearMap.BilinForm ℚ V)
    (hB : B.IsSymm) (hle : S ≤ B.dualSubmodule S) : IntegralLattice V where
  carrier := S
  form := B
  isLattice := hS
  isSymm := hB
  le_dual := hle

@[simp]
theorem ofSubmodule_carrier (S : Submodule ℤ V) [S.IsLattice ℚ] (B : LinearMap.BilinForm ℚ V)
    (hB : B.IsSymm) (hle : S ≤ B.dualSubmodule S) :
    (ofSubmodule S B hB hle).carrier = S := (rfl)

@[simp]
theorem ofSubmodule_form (S : Submodule ℤ V) [S.IsLattice ℚ] (B : LinearMap.BilinForm ℚ V)
    (hB : B.IsSymm) (hle : S ≤ B.dualSubmodule S) :
    (ofSubmodule S B hB hle).form = B := (rfl)

section Basis

variable {ι : Type*} [Finite ι]

/-- The `ℤ`-span of a finite rational basis is a Mathlib lattice. -/
theorem isLattice_span_basis (b : Basis ι ℚ V) :
    (Submodule.span ℤ (Set.range b)).IsLattice ℚ := by
  constructor
  · exact Submodule.fg_span (Set.finite_range b)
  · simp [Submodule.span_span_of_tower]

/-- A symmetric rational form that is integral on basis vectors defines an integral lattice.

The carrier is the `ℤ`-span of the basis.  Bilinearity propagates the integral-value hypothesis
from basis vectors to their integral span. -/
noncomputable def ofBasis (b : Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm)
    (hint : ∀ i j, B (b i) (b j) ∈ (1 : Submodule ℤ ℚ)) : IntegralLattice V where
  carrier := Submodule.span ℤ (Set.range b)
  form := B
  isLattice := isLattice_span_basis b
  isSymm := hB
  le_dual := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hint i j
    | zero =>
      simp only [map_zero, Submodule.zero_mem]
    | add u v _ _ hu_mem hv_mem =>
      simp only [map_add, Submodule.add_mem _ hu_mem hv_mem]
    | smul c u _ hu_mem =>
      rw [map_zsmul]
      exact Submodule.smul_mem _ c hu_mem

@[simp]
theorem ofBasis_carrier (b : Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm)
    (hint : ∀ i j, B (b i) (b j) ∈ (1 : Submodule ℤ ℚ)) :
    (ofBasis b B hB hint).carrier = Submodule.span ℤ (Set.range b) := (rfl)

@[simp]
theorem ofBasis_form (b : Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm)
    (hint : ∀ i j, B (b i) (b j) ∈ (1 : Submodule ℤ ℚ)) :
    (ofBasis b B hB hint).form = B := (rfl)

/-- The canonical carrier basis of `ofBasis b B hB hint` induced by `b`. -/
noncomputable def ofBasis.basis (b : Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm)
    (hint : ∀ i j, B (b i) (b j) ∈ (1 : Submodule ℤ ℚ)) :
    Basis ι ℤ (ofBasis b B hB hint) :=
  b.restrictScalars ℤ

@[simp]
theorem ofBasis.coe_basis (b : Basis ι ℚ V) (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm)
    (hint : ∀ i j, B (b i) (b j) ∈ (1 : Submodule ℤ ℚ)) (i : ι) :
    (ofBasis.basis b B hB hint i : V) = b i :=
  b.restrictScalars_apply ℤ i

end Basis

section GramMatrix

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Construct an integral lattice from a finite rational basis and an integral symmetric Gram
matrix. -/
noncomputable def ofGramMatrix (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    IntegralLattice V :=
  ofBasis b (Matrix.toBilin b (G.map (algebraMap ℤ ℚ)))
    ((Matrix.isSymm_toBilin_iff_isSymm (b := b)).mpr (hG.map _)) fun i j ↦ by
      rw [← LinearMap.BilinForm.toMatrix_apply (b := b), LinearMap.BilinForm.toMatrix_toBilin,
        Matrix.map_apply]
      exact Submodule.mem_one.mpr ⟨G i j, rfl⟩

open Classical in
@[simp]
theorem ofGramMatrix_carrier (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).carrier = Submodule.span ℤ (Set.range b) := (rfl)

open Classical in
@[simp]
theorem ofGramMatrix_form (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).form = Matrix.toBilin b (G.map (algebraMap ℤ ℚ)) := (rfl)

open Classical in
/-- The canonical carrier basis of `ofGramMatrix b G hG` induced by `b`. -/
noncomputable def ofGramMatrix.basis (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    Basis ι ℤ (ofGramMatrix b G hG) :=
  b.restrictScalars ℤ

open Classical in
@[simp]
theorem ofGramMatrix.coe_basis (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) (i : ι) :
    (ofGramMatrix.basis b G hG i : V) = b i :=
  b.restrictScalars_apply ℤ i

open Classical in
/-- Evaluating the induced integral form of `ofGramMatrix` on embedded basis vectors recovers
the corresponding entry of the Gram matrix. -/
@[simp]
theorem integralForm_ofGramMatrix_apply (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm)
    (i j : ι) :
    (ofGramMatrix b G hG).integralForm (ofGramMatrix.basis b G hG i)
      (ofGramMatrix.basis b G hG j) = G i j := by
  apply Int.cast_injective (α := ℚ)
  rw [integralForm_cast, ofGramMatrix_form, ofGramMatrix.coe_basis,
    ofGramMatrix.coe_basis, ← LinearMap.BilinForm.toMatrix_apply (b := b),
    LinearMap.BilinForm.toMatrix_toBilin, Matrix.map_apply]
  rfl

end GramMatrix

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Isometries of integral lattices

An isometry of integral lattices is a rational linear isometry of their ambient bilinear spaces
which maps one integral carrier onto the other.  This is stronger than an additive or linear
equivalence of the carriers: the rational form-preservation equation is part of the data.

This file provides the identity, inverse, and composition isometries, restricts an isometry to an
integral linear equivalence of carriers, and extends every form-preserving carrier equivalence
uniquely to the rational ambient spaces.  It also transports an integral lattice along an ambient
linear equivalence and records the canonical isometry to the transported lattice.

The isometry API (coercions, `EquivLike`/`LinearEquivClass` instances, and identity, inverse, and
composition) follows Mathlib's `LinearMap.BilinForm.IsometryEquiv` API in
`Mathlib/LinearAlgebra/BilinearForm/IsometryEquiv.lean`.

## Main definitions

* `TauCeti.IntegralLattice.Isometry`: a form-preserving rational linear equivalence mapping one
  integral carrier onto another.
* `TauCeti.IntegralLattice.Isometry.ambientEquiv`: the ambient equivalence of an isometry, read
  over `ℤ`.
* `TauCeti.IntegralLattice.Isometry.carrierEquiv`: restriction of an isometry to the carriers.
* `TauCeti.IntegralLattice.Isometry.carrierBasisEquiv`: transport of carrier bases along an
  isometry.
* `TauCeti.IntegralLattice.Isometry.ofCarrierEquiv`: rational extension of a form-preserving
  integral linear equivalence of carriers.
* `TauCeti.IntegralLattice.transport`: transport of a lattice along a rational linear equivalence.
* `TauCeti.IntegralLattice.transportIsometry`: the canonical isometry to a transported lattice.

## Main results

* `TauCeti.IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv` and
  `TauCeti.IntegralLattice.Isometry.ofCarrierEquiv_carrierEquiv`: the two round trips between
  ambient isometries and form-preserving carrier equivalences.
* `TauCeti.IntegralLattice.Isometry.carrierEquiv_injective`: an isometry is determined by its
  restriction to the carriers.
* `TauCeti.IntegralLattice.Isometry.finrank_carrier_eq`: invariance of the carrier rank.
* `TauCeti.IntegralLattice.transport_refl`: transporting along the identity changes no lattice.

## References

* `TauCetiRoadmap/IntegralLattices/README.md`, Layer 1
* W. Ebeling, *Lattices and Codes*, Chapter 1
-/



open Module

namespace TauCeti

universe u v w

namespace IntegralLattice

variable {V : Type u} {W : Type v} {U : Type w}
variable [AddCommGroup V] [Module ℚ V]
variable [AddCommGroup W] [Module ℚ W]
variable [AddCommGroup U] [Module ℚ U]

/-- An isometry of integral lattices is an isometry of their ambient rational bilinear spaces
which maps the first carrier onto the second. -/
structure Isometry (L : IntegralLattice V) (M : IntegralLattice W)
    extends L.form.IsometryEquiv M.form where
  /-- The ambient equivalence maps the source lattice carrier onto the target carrier. -/
  map_carrier : L.carrier.map (toLinearEquiv.restrictScalars ℤ).toLinearMap = M.carrier

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W} {N : IntegralLattice U}

/-- An integral-lattice isometry coerces to its ambient rational linear equivalence. -/
instance : CoeOut (Isometry L M) (V ≃ₗ[ℚ] W) := ⟨fun e ↦ e.toIsometryEquiv.toLinearEquiv⟩

/-- An integral-lattice isometry acts on the ambient rational vector spaces. -/
instance : EquivLike (Isometry L M) V W where
  coe e := e.toIsometryEquiv
  inv e := e.toIsometryEquiv.symm
  left_inv e := e.toIsometryEquiv.toLinearEquiv.left_inv
  right_inv e := e.toIsometryEquiv.toLinearEquiv.right_inv
  coe_injective' e f h := by
    cases e
    cases f
    simp_all

/-- Integral-lattice isometries are rational linear equivalences. -/
instance : LinearEquivClass (Isometry L M) ℚ V W where
  map_add e := map_add e.toIsometryEquiv
  map_smulₛₗ e := map_smulₛₗ e.toIsometryEquiv

/-- Coercion of an isometry to a linear equivalence acts the same as the isometry. -/
@[simp]
theorem coe_toLinearEquiv (e : Isometry L M) : ⇑(e : V ≃ₗ[ℚ] W) = e := rfl

/-- Coercion of the underlying bilinear-form isometry acts the same as the lattice isometry. -/
@[simp]
theorem coe_toIsometryEquiv (e : Isometry L M) : ⇑e.toIsometryEquiv = ⇑e := rfl

/-- An integral-lattice isometry preserves the ambient bilinear forms. -/
@[simp]
theorem map_app (e : Isometry L M) (x y : V) : M.form (e x) (e y) = L.form x y :=
  e.toIsometryEquiv.map_app y x

/-- The ambient rational equivalence of an integral-lattice isometry, read as an equivalence of
the underlying `ℤ`-modules. Carriers, dual carriers, and every submodule between them are
transported along this equivalence. -/
def ambientEquiv (e : Isometry L M) : V ≃ₗ[ℤ] W :=
  (e : V ≃ₗ[ℚ] W).restrictScalars ℤ

@[simp]
theorem ambientEquiv_apply (e : Isometry L M) (x : V) : e.ambientEquiv x = e x := (rfl)

/-- An ambient vector's image belongs to the target carrier if and only if the vector belongs
to the source carrier. -/
@[simp]
theorem apply_mem_carrier_iff (e : Isometry L M) (x : V) :
    e x ∈ M.carrier ↔ x ∈ L.carrier := by
  -- `map_carrier` is stated using the restricted ambient linear equivalence, while this goal is
  -- displayed through the `Isometry` coercion. Expose that equivalence definitionally so the
  -- standard membership theorem for mapped submodules can rewrite the goal.
  change e.ambientEquiv x ∈ M.carrier ↔ x ∈ L.carrier
  rw [← e.map_carrier, Submodule.mem_map_equiv]
  change e.ambientEquiv.symm (e.ambientEquiv x) ∈ L.carrier ↔ x ∈ L.carrier
  rw [LinearEquiv.symm_apply_apply]

/-- Two lattice isometries agreeing on the ambient space are equal. -/
@[ext]
theorem ext {e f : Isometry L M} (h : ∀ x, e x = f x) : e = f :=
  DFunLike.coe_injective (funext h)

/-- The identity isometry of an integral lattice. -/
@[refl]
def refl (L : IntegralLattice V) : Isometry L L where
  toIsometryEquiv := .refl L.form
  map_carrier := by
    simpa only [LinearMap.BilinForm.IsometryEquiv.refl,
      LinearEquiv.restrictScalars_toLinearMap, LinearEquiv.refl_toLinearMap,
      LinearMap.restrictScalars_id] using (Submodule.map_id (p := L.carrier))

/-- Evaluation of the identity isometry on an ambient vector. -/
@[simp]
theorem refl_apply (L : IntegralLattice V) (x : V) : refl L x = x := (rfl)

/-- The identity isometry between two equal integral lattices in the same ambient space. -/
def ofEq {L M : IntegralLattice V} (h : L = M) : Isometry L M :=
  h ▸ refl L

/-- The identity isometry between equal lattices is the identity on the ambient space. -/
@[simp]
theorem ofEq_apply {L M : IntegralLattice V} (h : L = M) (x : V) : ofEq h x = x := by
  subst h
  rfl

/-- The inverse of an integral-lattice isometry. -/
@[symm]
def symm (e : Isometry L M) : Isometry M L where
  toIsometryEquiv := e.toIsometryEquiv.symm
  map_carrier := (Submodule.map_symm_eq_iff
    ((e : V ≃ₗ[ℚ] W).restrictScalars ℤ)).mpr e.map_carrier

@[simp]
theorem symm_apply_apply (e : Isometry L M) (x : V) : e.symm (e x) = x :=
  (e : V ≃ₗ[ℚ] W).symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : Isometry L M) (y : W) : e (e.symm y) = y :=
  (e : V ≃ₗ[ℚ] W).apply_symm_apply y

/-- Inverting an isometry twice yields the original isometry. -/
@[simp]
theorem symm_symm (e : Isometry L M) : e.symm.symm = e := by
  ext
  rfl

/-- Composition of integral-lattice isometries. -/
@[trans]
def trans (e : Isometry L M) (f : Isometry M N) : Isometry L N where
  toIsometryEquiv := e.toIsometryEquiv.trans f.toIsometryEquiv
  map_carrier := by
    rw [← f.map_carrier, ← e.map_carrier, ← Submodule.map_comp]
    -- The restricted linear map of a composite equivalence is definitionally the composite.
    rfl

@[simp]
theorem trans_apply (e : Isometry L M) (f : Isometry M N) (x : V) : e.trans f x = f (e x) :=
  (rfl)

/-- An isometry composed with its inverse is the identity. -/
@[simp]
theorem self_trans_symm (e : Isometry L M) : e.trans e.symm = refl L := by
  ext
  simp

/-- The inverse of an isometry composed with the isometry is the identity. -/
@[simp]
theorem symm_trans_self (e : Isometry L M) : e.symm.trans e = refl M := by
  ext
  simp

/-- The inverse of a composition is the reversed composition of the inverses. -/
@[simp]
theorem symm_trans (e : Isometry L M) (f : Isometry M N) :
    (e.trans f).symm = f.symm.trans e.symm := by
  ext
  rfl

@[simp]
theorem refl_trans (e : Isometry L M) : (refl L).trans e = e := by ext; rfl

@[simp]
theorem trans_refl (e : Isometry L M) : e.trans (refl M) = e := by ext; rfl

@[simp]
theorem trans_assoc (e : Isometry L M) (f : Isometry M N) {X : Type*}
    [AddCommGroup X] [Module ℚ X] {P : IntegralLattice X} (g : Isometry N P) :
    (e.trans f).trans g = e.trans (f.trans g) := by
  ext
  rfl

/-- The inverse lattice isometry acts as the inverse ambient linear equivalence. -/
theorem coe_symm (e : Isometry L M) : ⇑e.symm = ⇑(e : V ≃ₗ[ℚ] W).symm := by
  funext y
  simp only [symm]
  rfl

@[simp]
theorem ambientEquiv_symm_apply (e : Isometry L M) (y : W) : e.ambientEquiv.symm y = e.symm y := by
  rw [coe_symm]
  rfl

@[simp]
theorem ambientEquiv_refl (L : IntegralLattice V) :
    (refl L).ambientEquiv = LinearEquiv.refl ℤ V := by
  ext x
  rfl

@[simp]
theorem ambientEquiv_symm (e : Isometry L M) : e.symm.ambientEquiv = e.ambientEquiv.symm := by
  ext y
  rw [ambientEquiv_apply, ambientEquiv_symm_apply]

@[simp]
theorem ambientEquiv_trans (e : Isometry L M) (f : Isometry M N) :
    (e.trans f).ambientEquiv = e.ambientEquiv.trans f.ambientEquiv := by
  ext x
  rfl

/-- Restrict an integral-lattice isometry to an integral linear equivalence of its carriers. -/
def carrierEquiv (e : Isometry L M) : L ≃ₗ[ℤ] M :=
  e.ambientEquiv.ofSubmodules L.carrier M.carrier e.map_carrier

@[simp]
theorem coe_carrierEquiv_apply (e : Isometry L M) (x : L) :
    (e.carrierEquiv x : W) = e (x : V) := (rfl)

@[simp]
theorem coe_carrierEquiv_symm_apply (e : Isometry L M) (y : M) :
    (e.carrierEquiv.symm y : V) = e.symm (y : W) := (rfl)

/-- An isometry transports bases of its source carrier to bases of its target carrier. -/
noncomputable def carrierBasisEquiv (e : Isometry L M) (ι : Type*) :
    Basis ι ℤ L ≃ Basis ι ℤ M where
  toFun b := b.map e.carrierEquiv
  invFun b := b.map e.carrierEquiv.symm
  left_inv b := by ext i; simp
  right_inv b := by ext i; simp

@[simp]
theorem carrierBasisEquiv_apply (e : Isometry L M) (b : Basis ι ℤ L) :
    e.carrierBasisEquiv ι b = b.map e.carrierEquiv := (rfl)

@[simp]
theorem carrierBasisEquiv_symm_apply (e : Isometry L M) (b : Basis ι ℤ M) :
    (e.carrierBasisEquiv ι).symm b = b.map e.carrierEquiv.symm := (rfl)

/-- The carrier restriction of the identity isometry is the identity linear equivalence. -/
@[simp]
theorem carrierEquiv_refl (L : IntegralLattice V) :
    (refl L).carrierEquiv = LinearEquiv.refl ℤ L := by
  ext
  rfl

/-- The carrier restriction of an inverse isometry is the inverse of the carrier restriction. -/
@[simp]
theorem carrierEquiv_symm (e : Isometry L M) :
    e.symm.carrierEquiv = e.carrierEquiv.symm := by
  ext
  rfl

/-- The carrier restriction of a composed isometry is the composition of the carrier
restrictions. -/
@[simp]
theorem carrierEquiv_trans (e : Isometry L M) (f : Isometry M N) :
    (e.trans f).carrierEquiv = e.carrierEquiv.trans f.carrierEquiv := by
  ext
  rfl

/-- The carrier equivalence preserves the induced integral bilinear forms. -/
@[simp]
theorem carrierEquiv_map_integralForm (e : Isometry L M) (x y : L) :
    M.integralForm (e.carrierEquiv x) (e.carrierEquiv y) = L.integralForm x y := by
  apply Int.cast_injective (α := ℚ)
  simp

/-- Isometric integral lattices have carriers of the same rank. -/
theorem finrank_carrier_eq (e : Isometry L M) :
    Module.finrank ℤ L = Module.finrank ℤ M :=
  e.carrierEquiv.finrank_eq

/-- The ambient bilinear-form isometry obtained by extending a form-preserving carrier
equivalence. -/
private noncomputable def isometryEquivOfCarrierEquiv (e : L ≃ₗ[ℤ] M)
    (hform : ∀ x y, M.integralForm (e x) (e y) = L.integralForm x y) :
    L.form.IsometryEquiv M.form where
  toLinearEquiv := LinearEquiv.extendOfIsLattice e
  map_app' x y := by
    have hforms :
        M.form.comp (LinearEquiv.extendOfIsLattice e).toLinearMap
          (LinearEquiv.extendOfIsLattice e).toLinearMap = L.form := by
      apply LinearMap.BilinForm.ext_basis L.rationalBasis
      intro i j
      rw [LinearMap.BilinForm.comp_apply, L.rationalBasis_apply, L.rationalBasis_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.extendOfIsLattice_apply,
        LinearEquiv.extendOfIsLattice_apply,
        ← M.integralForm_cast, ← L.integralForm_cast]
      exact_mod_cast hform (Module.Free.chooseBasis ℤ L i) (Module.Free.chooseBasis ℤ L j)
    exact DFunLike.congr_fun (DFunLike.congr_fun hforms x) y

/-- A form-preserving integral linear equivalence of carriers determines an isometry of the
integral lattices. -/
noncomputable def ofCarrierEquiv (e : L ≃ₗ[ℤ] M)
    (hform : ∀ x y, M.integralForm (e x) (e y) = L.integralForm x y) : Isometry L M where
  toIsometryEquiv := isometryEquivOfCarrierEquiv e hform
  map_carrier := LinearEquiv.extendOfIsLattice_map e

@[simp]
theorem ofCarrierEquiv_apply (e : L ≃ₗ[ℤ] M)
    (hform : ∀ x y, M.integralForm (e x) (e y) = L.integralForm x y) (x : V) :
    ofCarrierEquiv e hform x = LinearEquiv.extendOfIsLattice e x := (rfl)

/-- Restricting the isometry constructed from a form-preserving carrier equivalence recovers the
original carrier equivalence. -/
@[simp]
theorem carrierEquiv_ofCarrierEquiv (e : L ≃ₗ[ℤ] M)
    (hform : ∀ x y, M.integralForm (e x) (e y) = L.integralForm x y) :
    (ofCarrierEquiv e hform).carrierEquiv = e := by
  ext x
  simpa only [coe_carrierEquiv_apply, ofCarrierEquiv_apply] using
    LinearEquiv.extendOfIsLattice_apply e x

/-- Extending the carrier restriction of an isometry recovers the original ambient isometry. -/
@[simp]
theorem ofCarrierEquiv_carrierEquiv (e : Isometry L M) :
    ofCarrierEquiv e.carrierEquiv e.carrierEquiv_map_integralForm = e := by
  have hlinear : (e : V ≃ₗ[ℚ] W) = LinearEquiv.extendOfIsLattice e.carrierEquiv :=
    LinearEquiv.eq_extendOfIsLattice e.carrierEquiv (e : V ≃ₗ[ℚ] W) e.coe_carrierEquiv_apply
  ext x
  simpa only [ofCarrierEquiv_apply, coe_toLinearEquiv] using (LinearEquiv.congr_fun hlinear x).symm

/-- An isometry is determined by its restriction to the carriers. -/
theorem carrierEquiv_injective : Function.Injective (carrierEquiv : Isometry L M → L ≃ₗ[ℤ] M) := by
  intro e f h
  rw [← ofCarrierEquiv_carrierEquiv e, ← ofCarrierEquiv_carrierEquiv f]
  ext x
  simp only [ofCarrierEquiv_apply, h]

end Isometry

/-- Transport an integral lattice along a rational linear equivalence.

The carrier is the image of the original carrier, and the form is pulled back along the inverse
equivalence. -/
noncomputable def transport (L : IntegralLattice V) (e : V ≃ₗ[ℚ] W) : IntegralLattice W where
  carrier := L.carrier.map (e.restrictScalars ℤ).toLinearMap
  form := L.form.comp e.symm.toLinearMap e.symm.toLinearMap
  isLattice := Submodule.IsLattice.map L.carrier e
  isSymm := ⟨fun x y ↦ L.isSymm.eq (e.symm x) (e.symm y)⟩
  le_dual := by
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    rintro _ ⟨y, hy, rfl⟩
    rw [LinearMap.BilinForm.comp_apply]
    have hex : e.symm (e.restrictScalars ℤ x) = x := e.symm_apply_apply x
    have hey : e.symm (e.restrictScalars ℤ y) = y := e.symm_apply_apply y
    simpa only [LinearEquiv.coe_coe, hex, hey] using L.le_dual hx y hy

@[simp]
theorem transport_carrier (L : IntegralLattice V) (e : V ≃ₗ[ℚ] W) :
    (L.transport e).carrier = L.carrier.map (e.restrictScalars ℤ).toLinearMap := (rfl)

@[simp]
theorem transport_form (L : IntegralLattice V) (e : V ≃ₗ[ℚ] W) :
    (L.transport e).form = L.form.comp e.symm.toLinearMap e.symm.toLinearMap := (rfl)

/-- The canonical isometry from a lattice to its transport along an ambient equivalence. -/
noncomputable def transportIsometry (L : IntegralLattice V) (e : V ≃ₗ[ℚ] W) :
    Isometry L (L.transport e) where
  toIsometryEquiv := LinearMap.BilinForm.isometryEquivOfCompLinearEquiv L.form e.symm
  -- The construction uses `e.symm.symm`, definitionally equal to `e`, as its underlying map.
  map_carrier := rfl

@[simp]
theorem transportIsometry_apply (L : IntegralLattice V) (e : V ≃ₗ[ℚ] W) (x : V) :
    L.transportIsometry e x = e x := by
  -- `isometryEquivOfCompLinearEquiv B f` has underlying equivalence `f.symm`.
  rfl

@[simp]
theorem transport_refl (L : IntegralLattice V) : L.transport (LinearEquiv.refl ℚ V) = L := by
  apply IntegralLattice.ext
  · simpa only [transport_carrier, LinearEquiv.restrictScalars_toLinearMap,
      LinearEquiv.refl_toLinearMap, LinearMap.restrictScalars_id] using
      (Submodule.map_id (p := L.carrier))
  · ext x y
    simp

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.BilinearMap.GramCongruence -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Change of basis for matrices of bilinear and sesquilinear maps

Mathlib's `LinearMap.toMatrix₂_mul_basis_toMatrix` records how the matrix of a bilinear map
responds to a change of basis, but it is stated for `B : M₁ →ₗ[R] M₂ →ₗ[R] R`, whose values are
the scalars themselves. A bilinear map valued in an `R`-algebra `S` has no such lemma, because its
matrix has entries in `S` while a change-of-basis matrix has entries in `R`; the two are related
only after pushing the latter along `algebraMap R S`. That is what this file supplies, for
`LinearMap.toMatrix₂Aux`, the combinator whose target is the map's own codomain.

The file also supplies the semilinear analogue of Mathlib's theorem: when the codomain is the
scalar ring, each coordinate matrix is first mapped by the ring homomorphism governing its
argument. This gives the involution-transpose formula for a sesquilinear form.

## Main results

* `LinearMap.toMatrix₂Aux_comp_index`: precomposing the index families takes a submatrix, of
  which reindexing a basis is the special case. Stated at the full sesquilinear generality
  `LinearMap.toMatrix₂Aux` accepts, since the equality is definitional.
* `LinearMap.toMatrix₂Aux_mul_map_basis_toMatrixₛₗ`: the change-of-basis law for a
  sesquilinear map into a commutative semiring, with each coordinate matrix transformed by the
  ring homomorphism governing the corresponding argument.
* `LinearMap.toMatrix₂Aux_mul_map_basis_toMatrix`: the change-of-basis law, oriented as Mathlib's
  is, with the change-of-basis matrices pushed into the codomain. The codomain need only be a
  possibly noncommutative semiring, and the new families need not be bases.
* `LinearMap.toMatrix₂Aux_compl₁₂`: the matrix of such a map composed with linear maps on both
  sides, with the matrices of the linear maps pushed into the codomain.
* `LinearMap.det_toMatrix₂Aux_eq_det_toMatrix₂Aux`: for a map on a single `ℤ`-module, the signed
  determinant of the matrix is independent of the basis, and of its index type. An integral
  change-of-basis matrix has determinant `±1`, so the congruence above multiplies the determinant
  by its square, namely `1`. This needs `CommRing S` and **no order**; the absolute-value
  statement is `congrArg abs` away and is left to the caller.

The statements differ in what they ask of the codomain. `toMatrix₂Aux_comp_index` needs only an
additive commutative monoid carrying the required actions. The sesquilinear change-of-basis law
allows distinct source scalar rings and has values in a commutative semiring. The bilinear law
allows values in an `R`-algebra, which may be a **noncommutative** semiring: the proof uses only
that the images of `algebraMap` are central. The determinant result needs a commutative ring, and
`ℤ` as the scalars.

## Implementation notes

`TauCeti/LinearAlgebra/IntegralLattice/Gram.lean` carries the same mathematics for an *integral*
form — `gramMatrix`, `gramMatrix_reindex`, `gramDet_eq_gramDet`, `determinant`, `discriminant` —
with the same argument about integral change-of-basis matrices having determinant `±1`. That
development is `ℤ`-valued: its Gram matrix has entries in the scalars, so it cannot serve a map
valued in a larger codomain, which is the gap filled here.
-/



open Matrix

namespace LinearMap

section CompIndex

variable {R R₁ S₁ R₂ S₂ M₁ M₂ N₂ n m n' m' : Type*} [CommSemiring R] [Semiring R₁] [Semiring S₁]
  [Semiring R₂] [Semiring S₂] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  [AddCommMonoid N₂] [Module R N₂] [Module S₁ N₂] [Module S₂ N₂] [SMulCommClass S₁ R N₂]
  [SMulCommClass S₂ R N₂] [SMulCommClass S₂ S₁ N₂] {σ₁ : R₁ →+* S₁} {σ₂ : R₂ →+* S₂}

/-- **Precomposing the index families with any maps takes a submatrix.** Reindexing a basis is
the special case where the maps are the inverses of equivalences, since `Module.Basis.coe_reindex`
puts `b.reindex σ` into the form `b ∘ σ.symm`. Stated for the sesquilinear maps
`LinearMap.toMatrix₂Aux` accepts, the equality being definitional. -/
@[simp]
theorem toMatrix₂Aux_comp_index (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] N₂) (v₁ : n → M₁) (v₂ : m → M₂)
    (e₁ : n' → n) (e₂ : m' → m) :
    toMatrix₂Aux R (v₁ ∘ e₁) (v₂ ∘ e₂) B = (toMatrix₂Aux R v₁ v₂ B).submatrix e₁ e₂ :=
  rfl

end CompIndex

section SesquilinearBasisChange

variable {R₁ R₂ S M₁ M₂ ι₁ ι₂ ι₁' ι₂' : Type*} [CommSemiring R₁] [CommSemiring R₂]
  [CommSemiring S] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  {σ₁ : R₁ →+* S} {σ₂ : R₂ →+* S}

/-- **Change of basis for a sesquilinear map.** If the first and second arguments are
semilinear for `σ₁` and `σ₂`, respectively, then their coordinate matrices enter the
change-of-basis formula after applying those ring homomorphisms entrywise.

For a Laurent-sesquilinear pairing, `σ₁` is the involution `q ↦ q⁻¹` and `σ₂` is the
identity, so the first factor is the involution-transpose of the change-of-basis matrix. -/
@[simp]
theorem toMatrix₂Aux_mul_map_basis_toMatrixₛₗ [Fintype ι₁] [Fintype ι₂]
    (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] S) (b₁ : Module.Basis ι₁ R₁ M₁)
    (b₂ : Module.Basis ι₂ R₂ M₂) (c₁ : Module.Basis ι₁' R₁ M₁)
    (c₂ : Module.Basis ι₂' R₂ M₂) :
    ((b₁.toMatrix c₁).map σ₁)ᵀ * toMatrix₂Aux S (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) B *
        ((b₂.toMatrix c₂).map σ₂) =
      toMatrix₂Aux S (c₁ : ι₁' → M₁) (c₂ : ι₂' → M₂) B := by
  ext i j
  simp only [toMatrix₂Aux_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Module.Basis.toMatrix_apply, Finset.sum_mul]
  rw [← LinearMap.sum_repr_mul_repr_mulₛₗ b₁ b₂ (c₁ i) (c₂ j),
    Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

end SesquilinearBasisChange

section BasisChange

variable {R S M₁ M₂ ι₁ ι₂ ι₁' ι₂' : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [Semiring S] [Algebra R S]

/-- **The change-of-basis law for the matrix of a bilinear map valued outside the scalars.** The
change-of-basis matrices enter through `algebraMap R S`, since the matrix of `B` has entries in
`S`. Compare `LinearMap.toMatrix₂_mul_basis_toMatrix`, which is the case `S = R`. The codomain
need not be commutative: the images of `algebraMap` are central, which is all the proof uses.
The new families `c₁` and `c₂` need not be bases. -/
@[simp]
theorem toMatrix₂Aux_mul_map_basis_toMatrix [Fintype ι₁] [Fintype ι₂] (B : M₁ →ₗ[R] M₂ →ₗ[R] S)
    (b₁ : Module.Basis ι₁ R M₁) (b₂ : Module.Basis ι₂ R M₂) (c₁ : ι₁' → M₁) (c₂ : ι₂' → M₂) :
    ((b₁.toMatrix c₁).map (algebraMap R S))ᵀ * toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) B *
        ((b₂.toMatrix c₂).map (algebraMap R S)) =
      toMatrix₂Aux R c₁ c₂ B := by
  ext i j
  simp only [toMatrix₂Aux_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Module.Basis.toMatrix_apply, Finset.sum_mul]
  -- Expand `B` over `b₁` and `b₂` with Mathlib's basis expansion, then align the two double
  -- sums: the matrix side sums over the second index outermost, the expansion over the first.
  rw [← LinearMap.sum_repr_mul_repr_mul b₁ b₂ (c₁ i) (c₂ j),
    Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  -- The second coordinate's scalar has to cross `B (b₁ k) (b₂ l)`, which `Algebra.commutes` does.
  simp only [Algebra.smul_def]
  rw [mul_assoc, ← Algebra.commutes]

variable {M₁' M₂' : Type*} [AddCommMonoid M₁'] [Module R M₁'] [AddCommMonoid M₂'] [Module R M₂']

/-- **The matrix of a bilinear map valued outside the scalars, composed with linear maps on both
sides.** The matrices of the linear maps enter through `algebraMap R S`. Compare
`LinearMap.toMatrix₂_compl₁₂`, which is the case `S = R`. -/
theorem toMatrix₂Aux_compl₁₂ [Fintype ι₁] [Fintype ι₂] [Fintype ι₁'] [DecidableEq ι₁']
    [Fintype ι₂'] [DecidableEq ι₂'] (B : M₁ →ₗ[R] M₂ →ₗ[R] S) (b₁ : Module.Basis ι₁ R M₁)
    (b₂ : Module.Basis ι₂ R M₂) (b₁' : Module.Basis ι₁' R M₁') (b₂' : Module.Basis ι₂' R M₂')
    (l : M₁' →ₗ[R] M₁) (r : M₂' →ₗ[R] M₂) :
    toMatrix₂Aux R (b₁' : ι₁' → M₁') (b₂' : ι₂' → M₂') (B.compl₁₂ l r) =
      ((toMatrix b₁' b₁ l).map (algebraMap R S))ᵀ * toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) B *
        (toMatrix b₂' b₂ r).map (algebraMap R S) := by
  -- the matrix of `l` in `b₁'`, `b₁` is the matrix of the family `l ∘ b₁'` in `b₁`, and similarly
  -- for `r`, so this is the change-of-basis law for the families `l ∘ b₁'` and `r ∘ b₂'`
  have hl : toMatrix b₁' b₁ l = b₁.toMatrix (l ∘ b₁') := by
    ext
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have hr : toMatrix b₂' b₂ r = b₂.toMatrix (r ∘ b₂') := by
    ext
    simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  rw [hl, hr, toMatrix₂Aux_mul_map_basis_toMatrix]
  ext
  simp

end BasisChange

section Determinant

variable {S M ι ι' : Type*} [CommRing S] [AddCommGroup M] [Module ℤ M]

/-- **Over `ℤ`, the determinant of the matrix is basis-independent**, and independent of the index
type too. An integral change-of-basis matrix has determinant `±1`, so the congruence of
`toMatrix₂Aux_mul_map_basis_toMatrix` multiplies the determinant by its square, namely `1`. -/
theorem det_toMatrix₂Aux_eq_det_toMatrix₂Aux [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (B : M →ₗ[ℤ] M →ₗ[ℤ] S) (b : Module.Basis ι ℤ M)
    (b' : Module.Basis ι' ℤ M) :
    (toMatrix₂Aux ℤ (b' : ι' → M) (b' : ι' → M) B).det =
      (toMatrix₂Aux ℤ (b : ι → M) (b : ι → M) B).det := by
  -- Transport `b` along `b.indexEquiv b'` so both bases share one index type; reindexing only
  -- permutes the matrix, which leaves its determinant alone.
  set c := b.reindex (b.indexEquiv b') with hc
  have hcb : (toMatrix₂Aux ℤ (c : ι' → M) (c : ι' → M) B).det =
      (toMatrix₂Aux ℤ (b : ι → M) (b : ι → M) B).det := by
    rw [hc]
    simp [Module.Basis.coe_reindex, Matrix.det_submatrix_equiv_self]
  have hcast : ((c.toMatrix b').map (algebraMap ℤ S)).det = ((c.toMatrix b').det : S) := by
    simp [algebraMap_int_eq, ← Int.cast_det]
  have hu : IsUnit ((c.toMatrix b').det) := by
    simpa [Module.Basis.det_apply] using c.isUnit_det b'
  rw [← hcb, ← toMatrix₂Aux_mul_map_basis_toMatrix B c c b' b', Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hcast]
  rcases Int.isUnit_eq_one_or hu with h | h <;> rw [h] <;> simp [mul_comm]

end Determinant

end LinearMap
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.Gram -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/





/-!
# Gram determinants of integral lattices

This file attaches an integral Gram matrix to every basis of an integral lattice. Its determinant
is independent of the carrier basis: an integral change-of-basis matrix has determinant `1` or
`-1`, and the Gram matrix changes by multiplication by that matrix and its transpose. The resulting
basis-free signed determinant and its absolute value are the determinant and discriminant of the
lattice. An integral-lattice isometry carries every carrier basis to one with the same Gram matrix,
so it preserves both basis-free invariants.

The rational scalar extension of a Gram matrix is the matrix of the ambient rational bilinear form
in the extended basis. Consequently the signed determinant is nonzero exactly when that form is
nondegenerate. This is the determinant criterion needed before constructing the finite
discriminant group.

## Main definitions

* `TauCeti.IntegralLattice.gramMatrix`: the integral matrix of the restricted form in a carrier
  basis.
* `TauCeti.IntegralLattice.gramDet`: its signed determinant.
* `TauCeti.IntegralLattice.determinant`: the basis-independent signed determinant.
* `TauCeti.IntegralLattice.discriminant`: the nonnegative absolute determinant.
* `TauCeti.IntegralLattice.determinantUnit`: the signed determinant of a nondegenerate lattice as a
  nonzero rational number.

## Main results

* `TauCeti.IntegralLattice.gramDet_eq_gramDet`: Gram determinants agree in any two bases.
* `TauCeti.IntegralLattice.gramDet_ne_zero_iff`: a Gram determinant is nonzero exactly when the
  ambient form is nondegenerate.
* `TauCeti.IntegralLattice.nondegenerate_integralForm_iff`: the integral form on the carrier is
  nondegenerate exactly when the ambient form is.
* `TauCeti.IntegralLattice.gramMatrix_ofGramMatrix`: the Gram matrix of `ofGramMatrix` in its
  canonical basis is `G`.
* `TauCeti.IntegralLattice.determinant_ofGramMatrix`: the signed determinant of `ofGramMatrix` is
  the determinant of `G`.
* `TauCeti.IntegralLattice.isNondegenerate_ofGramMatrix`: a nonsingular Gram matrix produces a
  nondegenerate integral lattice.
* `TauCeti.IntegralLattice.discriminant_ofGramMatrix`: the discriminant of `ofGramMatrix` is the
  absolute determinant of `G`.
* `TauCeti.IntegralLattice.Isometry.determinant_eq` and `Isometry.discriminant_eq`: isometry
  invariance of the basis-free invariants.
* `TauCeti.IntegralLattice.Isometry.ofGramMatrixEq`: lattices with bases of equal Gram matrices
  are isometric.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
* `TauCetiRoadmap/IntegralLattices/README.md`, Layer 1.
-/



open Module Matrix

namespace TauCeti.IntegralLattice

universe u v w

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type w} [AddCommGroup W] [Module ℚ W]

section GramMatrix

variable (L : IntegralLattice V)

/-- The integral Gram matrix of a carrier basis. -/
noncomputable def gramMatrix {ι : Type v} (e : Basis ι ℤ L) : Matrix ι ι ℤ :=
  LinearMap.BilinForm.toMatrixAux e L.integralForm

/-- A Gram-matrix entry is the value of the integral form on the corresponding basis vectors. -/
@[simp]
theorem gramMatrix_apply {ι : Type v} (e : Basis ι ℤ L) (i j : ι) :
    L.gramMatrix e i j = L.integralForm (e i) (e j) :=
  LinearMap.BilinForm.toMatrixAux_apply L.integralForm e i j

/-- The Gram matrix is Mathlib's matrix of the restricted integral bilinear form. -/
theorem gramMatrix_eq_toMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramMatrix e = LinearMap.BilinForm.toMatrix e L.integralForm :=
  LinearMap.BilinForm.toMatrixAux_eq e L.integralForm

/-- A linear map preserving integral pairings transforms Gram matrices by its matrix and
transpose. The map need not be injective, and the ambient spaces may differ. -/
theorem gramMatrix_eq_transpose_mul_gramMatrix_mul {M : IntegralLattice W}
    (f : L →ₗ[ℤ] M)
    (hf : ∀ x y, L.integralForm x y = M.integralForm (f x) (f y))
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (bL : Basis ι ℤ L) (bM : Basis κ ℤ M) :
    L.gramMatrix bL = (LinearMap.toMatrix bL bM f)ᵀ *
      M.gramMatrix bM * LinearMap.toMatrix bL bM f := by
  classical
  have h : L.integralForm = M.integralForm.comp f f := by
    ext x y
    exact hf x y
  rw [L.gramMatrix_eq_toMatrix, M.gramMatrix_eq_toMatrix, h,
    LinearMap.BilinForm.toMatrix_comp bM bL]

/-- The Gram matrix of a sublattice is obtained by multiplying the larger Gram matrix by
the inclusion matrix and its transpose. -/
theorem gramMatrix_eq_of_form_eq_of_le (M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (bL : Basis ι ℤ L) (bM : Basis κ ℤ M) :
    L.gramMatrix bL = (LinearMap.toMatrix bL bM (Submodule.inclusion hle))ᵀ *
      M.gramMatrix bM * LinearMap.toMatrix bL bM (Submodule.inclusion hle) :=
  L.gramMatrix_eq_transpose_mul_gramMatrix_mul (Submodule.inclusion hle)
    (fun x y ↦ (L.integralForm_inclusion M hform hle x y).symm) bL bM

/-- Casting a Gram-matrix entry to `ℚ` recovers the ambient rational form. -/
theorem intCast_gramMatrix_apply {ι : Type v} (e : Basis ι ℤ L) (i j : ι) :
    (L.gramMatrix e i j : ℚ) = L.form (e i : V) (e j : V) := by
  rw [gramMatrix_apply, integralForm_cast]

/-- The Gram matrix of a symmetric integral lattice is symmetric. -/
theorem isSymm_gramMatrix {ι : Type v} (e : Basis ι ℤ L) :
    (L.gramMatrix e).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gramMatrix_apply, gramMatrix_apply, L.isSymm_integralForm.eq]

/-- Extending the carrier basis and the entries of its Gram matrix to `ℚ` gives the matrix of the
ambient rational form. -/
theorem map_gramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι] (e : Basis ι ℤ L) :
    (L.gramMatrix e).map (algebraMap ℤ ℚ) =
      LinearMap.BilinForm.toMatrix (e.extendOfIsLattice ℚ) L.form := by
  ext i j
  simp only [Matrix.map_apply]
  -- `Matrix.map` displays the integer cast as `algebraMap`; the entry lemma uses cast notation.
  change (L.gramMatrix e i j : ℚ) =
    LinearMap.BilinForm.toMatrix (e.extendOfIsLattice ℚ) L.form i j
  rw [intCast_gramMatrix_apply,
    LinearMap.BilinForm.toMatrix_apply, Basis.extendOfIsLattice_apply,
    Basis.extendOfIsLattice_apply]

/-- The signed determinant of the Gram matrix in a carrier basis. -/
noncomputable def gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) : ℤ :=
  Matrix.det (L.gramMatrix e)

/-- Unfolding the signed Gram determinant to the matrix determinant. -/
theorem gramDet_def {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramDet e = Matrix.det (L.gramMatrix e) :=
  (rfl)

/-- Casting the signed Gram determinant to `ℚ` gives the determinant of the ambient rational form
in the extended basis. -/
theorem intCast_gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    (L.gramDet e : ℚ) =
      Matrix.det (LinearMap.BilinForm.toMatrix (e.extendOfIsLattice ℚ) L.form) := by
  rw [gramDet_def, Int.cast_det]
  exact congrArg Matrix.det (map_gramMatrix L e)

/-- Reindexing a carrier basis simultaneously reindexes the rows and columns of its Gram matrix. -/
theorem gramMatrix_reindex {ι : Type v} {κ : Type w}
    (e : Basis ι ℤ L) (σ : ι ≃ κ) :
    L.gramMatrix (e.reindex σ) = (L.gramMatrix e).submatrix σ.symm σ.symm := by
  ext i j
  simp only [gramMatrix_apply, Basis.reindex_apply, Matrix.submatrix_apply]

/-- Reindexing a carrier basis does not change its signed Gram determinant. -/
theorem gramDet_reindex {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : Basis ι ℤ L) (σ : ι ≃ κ) :
    L.gramDet (e.reindex σ) = L.gramDet e := by
  rw [gramDet_def, gramMatrix_reindex, Matrix.det_submatrix_equiv_self, ← gramDet_def]

/-- **The signed Gram determinant is independent of the carrier basis.** This permits both the
index type and the basis to change. -/
theorem gramDet_eq_gramDet {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : Basis ι ℤ L) (f : Basis κ ℤ L) :
    L.gramDet e = L.gramDet f := by
  have he : L.gramMatrix e = LinearMap.toMatrix₂Aux ℤ (e : ι → L) (e : ι → L) L.integralForm :=
    Matrix.ext fun i j ↦ by rw [gramMatrix_apply, LinearMap.toMatrix₂Aux_apply]
  have hf : L.gramMatrix f = LinearMap.toMatrix₂Aux ℤ (f : κ → L) (f : κ → L) L.integralForm :=
    Matrix.ext fun i j ↦ by rw [gramMatrix_apply, LinearMap.toMatrix₂Aux_apply]
  rw [gramDet_def, gramDet_def, he, hf]
  exact (LinearMap.det_toMatrix₂Aux_eq_det_toMatrix₂Aux L.integralForm e f).symm

/-- A Gram determinant is nonzero exactly when the ambient rational form is nondegenerate. -/
@[simp]
theorem gramDet_ne_zero_iff {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramDet e ≠ 0 ↔ L.form.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (e.extendOfIsLattice ℚ),
    ← intCast_gramDet]
  exact (Int.cast_ne_zero (α := ℚ) (n := L.gramDet e)).symm

/-- The Gram matrix of `ofGramMatrix b G hG` in its canonical carrier basis is `G`. -/
@[simp]
theorem gramMatrix_ofGramMatrix {ι : Type v} [Fintype ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).gramMatrix (ofGramMatrix.basis b G hG) = G := by
  ext i j
  rw [gramMatrix_apply, integralForm_ofGramMatrix_apply]

/-- The signed Gram determinant of `ofGramMatrix b G hG` in its canonical carrier basis is the
determinant of `G`. -/
@[simp]
theorem gramDet_ofGramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).gramDet (ofGramMatrix.basis b G hG) = G.det := by
  rw [gramDet_def, gramMatrix_ofGramMatrix]

end GramMatrix

section Invariants

/-- The basis-independent signed determinant of an integral lattice. -/
noncomputable def determinant (L : IntegralLattice V) : ℤ :=
  L.gramDet (Module.Free.chooseBasis ℤ L)

/-- The signed determinant agrees with the determinant of the Gram matrix in every carrier basis. -/
theorem determinant_eq_gramDet (L : IntegralLattice V) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℤ L) :
    L.determinant = L.gramDet e := by
  classical
  exact L.gramDet_eq_gramDet _ _

/-- The basis-independent signed determinant of `ofGramMatrix b G hG` is the determinant of `G`. -/
@[simp]
theorem determinant_ofGramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).determinant = G.det := by
  rw [determinant_eq_gramDet _ (ofGramMatrix.basis b G hG), gramDet_ofGramMatrix]

/-- The basis-independent determinant is nonzero exactly when the ambient rational form is
nondegenerate. -/
@[simp]
theorem determinant_ne_zero_iff (L : IntegralLattice V) :
    L.determinant ≠ 0 ↔ L.form.Nondegenerate := by
  classical
  rw [determinant, gramDet_ne_zero_iff]

/-- The signed Gram determinant of a nondegenerate integral lattice, regarded as a nonzero
rational number. -/
noncomputable def determinantUnit (L : IntegralLattice V) [L.IsNondegenerate] : ℚˣ :=
  Units.mk0 (L.determinant : ℚ) <| by
    exact_mod_cast (L.determinant_ne_zero_iff.mpr L.form_nondegenerate)

/-- The value underlying `determinantUnit` is the integral Gram determinant cast to `ℚ`. -/
@[simp]
theorem coe_determinantUnit (L : IntegralLattice V) [L.IsNondegenerate] :
    (L.determinantUnit : ℚ) = L.determinant :=
  (rfl)

/-- The integral form on the carrier is nondegenerate exactly when the ambient rational form is. -/
theorem nondegenerate_integralForm_iff (L : IntegralLattice V) :
    L.integralForm.Nondegenerate ↔ L.form.Nondegenerate := by
  classical
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.Free.chooseBasis ℤ L),
    ← gramMatrix_eq_toMatrix, ← gramDet_def, gramDet_ne_zero_iff]

open Classical in
/-- An integral lattice constructed from a nonsingular Gram matrix is nondegenerate. -/
theorem isNondegenerate_ofGramMatrix {ι : Type v} [Fintype ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) (hdet : G.det ≠ 0) :
    (ofGramMatrix b G hG).IsNondegenerate :=
  ⟨(determinant_ne_zero_iff _).mp (by
    rw [determinant_ofGramMatrix]
    exact hdet)⟩

/-- The nonnegative discriminant of an integral lattice is the absolute value of its signed
determinant. -/
noncomputable def discriminant (L : IntegralLattice V) : ℕ :=
  L.determinant.natAbs

/-- Unfolding the discriminant to the absolute value of the signed determinant. -/
theorem discriminant_def (L : IntegralLattice V) :
    L.discriminant = L.determinant.natAbs :=
  (rfl)

/-- The discriminant is the absolute value of the Gram determinant in every carrier basis. -/
theorem discriminant_eq_natAbs_gramDet (L : IntegralLattice V) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℤ L) :
    L.discriminant = (L.gramDet e).natAbs := by
  classical
  rw [discriminant_def, L.determinant_eq_gramDet e]

/-- The discriminant of `ofGramMatrix b G hG` is the absolute value of the determinant of `G`. -/
@[simp]
theorem discriminant_ofGramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).discriminant = G.det.natAbs := by
  rw [discriminant_def, determinant_ofGramMatrix]

/-- The discriminant is positive exactly when the ambient rational form is nondegenerate. -/
@[simp]
theorem discriminant_pos_iff (L : IntegralLattice V) :
    0 < L.discriminant ↔ L.form.Nondegenerate := by
  classical
  rw [discriminant_def, Int.natAbs_pos, determinant_ne_zero_iff]

end Invariants

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}

-- The two transport lemmas below are not registered with `simp`: `carrierBasisEquiv_apply` is
-- itself a `simp` lemma, so their left-hand sides are not in simp-normal form.

/-- Transporting a carrier basis along an isometry preserves its Gram matrix entrywise. -/
theorem gramMatrix_carrierBasisEquiv (e : Isometry L M) {ι : Type v} (b : Basis ι ℤ L) :
    M.gramMatrix (e.carrierBasisEquiv ι b) = L.gramMatrix b := by
  ext i j
  rw [M.gramMatrix_apply, L.gramMatrix_apply, e.carrierBasisEquiv_apply,
    Basis.map_apply, Basis.map_apply, e.carrierEquiv_map_integralForm]

/-- Transporting a carrier basis along an isometry preserves its signed Gram determinant. -/
theorem gramDet_carrierBasisEquiv (e : Isometry L M) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) :
    M.gramDet (e.carrierBasisEquiv ι b) = L.gramDet b := by
  rw [M.gramDet_def, L.gramDet_def, e.gramMatrix_carrierBasisEquiv]

/-- The basis-independent signed determinant is invariant under integral-lattice isometry. -/
theorem determinant_eq (e : Isometry L M) : L.determinant = M.determinant := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  calc
    L.determinant = L.gramDet b := L.determinant_eq_gramDet b
    _ = M.gramDet (e.carrierBasisEquiv _ b) := (e.gramDet_carrierBasisEquiv b).symm
    _ = M.determinant := (M.determinant_eq_gramDet (e.carrierBasisEquiv _ b)).symm

/-- The nonnegative discriminant is invariant under integral-lattice isometry. -/
theorem discriminant_eq (e : Isometry L M) : L.discriminant = M.discriminant := by
  rw [L.discriminant_def, M.discriminant_def, e.determinant_eq]

/-- The equivalence matching two bases with equal Gram matrices preserves the integral forms. -/
private theorem integralForm_basisEquiv {ι : Type v} (b : Basis ι ℤ L) (b' : Basis ι ℤ M)
    (h : L.gramMatrix b = M.gramMatrix b') (x y : L) :
    M.integralForm (b.equiv b' (Equiv.refl ι) x) (b.equiv b' (Equiv.refl ι) y) =
      L.integralForm x y := by
  have hforms : M.integralForm.compl₁₂ (b.equiv b' (Equiv.refl ι)).toLinearMap
      (b.equiv b' (Equiv.refl ι)).toLinearMap = L.integralForm :=
    LinearMap.BilinForm.ext_basis b fun i j ↦ by
      simpa [gramMatrix_apply] using (congrFun (congrFun h i) j).symm
  simpa using LinearMap.congr_fun₂ hforms x y

/-- **Lattices with bases of equal Gram matrices are isometric.** The isometry carries the `i`-th
vector of the first basis to the `i`-th vector of the second; this is the converse of
`TauCeti.IntegralLattice.Isometry.gramMatrix_carrierBasisEquiv`. -/
noncomputable def ofGramMatrixEq {ι : Type v} (b : Basis ι ℤ L) (b' : Basis ι ℤ M)
    (h : L.gramMatrix b = M.gramMatrix b') : Isometry L M :=
  ofCarrierEquiv (b.equiv b' (Equiv.refl ι)) (integralForm_basisEquiv b b' h)

/-- The isometry `ofGramMatrixEq b b' h` carries each vector of `b` to the corresponding vector
of `b'`. -/
@[simp]
theorem ofGramMatrixEq_apply_basis {ι : Type v} (b : Basis ι ℤ L) (b' : Basis ι ℤ M)
    (h : L.gramMatrix b = M.gramMatrix b') (i : ι) :
    ofGramMatrixEq b b' h (b i) = b' i := by
  rw [ofGramMatrixEq, ofCarrierEquiv_apply, LinearEquiv.extendOfIsLattice_apply, Basis.equiv_apply,
    Equiv.refl_apply]

end Isometry

end TauCeti.IntegralLattice
end

/- Source module: TauCeti.LinearAlgebra.BilinearForm.Basic -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# A form that is both symmetric and alternating

Away from characteristic two a bilinear form cannot be both symmetric and alternating without
being zero: symmetry and alternation give `B x y = B y x` and `B x y = -B y x`, so `2 * B x y = 0`,
and cancelling the `2` leaves `B x y = 0`.

That cancellation is all the hypothesis on the ring there is: `2` has to be regular, and nothing
is asked of any other element, so the statement covers rings with zero divisors elsewhere.  Over a
field, or over any domain, `IsRegular.of_ne_zero` supplies the hypothesis from `(2 : R) ≠ 0`.

## Main results

* `TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt`: a symmetric alternating form over a ring in which
  `2` is regular is zero.
* `TauCeti.BilinForm.nondegenerate_smul_iff`: scalar multiplication by a regular element
  preserves nondegeneracy.
* `TauCeti.BilinForm.nondegenerate_neg_iff`: negating a bilinear form preserves nondegeneracy.
* `Module.Basis.dualBasis_smul_apply`: the dual basis of a scalar multiple of a form.
* `LinearMap.BilinForm.IsSymm.apply_add_self`: polarization of a symmetric bilinear form.
-/



namespace LinearMap.BilinForm.IsSymm

/-- Polarization of a symmetric bilinear form over a commutative semiring. -/
theorem apply_add_self {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (x y : M) :
    B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
  simp only [map_add, LinearMap.add_apply, hB.eq y x]
  ring

end LinearMap.BilinForm.IsSymm

namespace TauCeti

open LinearMap (BilinForm)

namespace BilinForm

/-- **Away from characteristic two a symmetric alternating form is zero**: symmetry and alternation
force `2 * B x y = 0`, and a regular `2` cancels. -/
theorem eq_zero_of_isSymm_of_isAlt {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (h2 : IsLeftRegular (2 : R)) {B : BilinForm R M} (hsymm : B.IsSymm)
    (halt : B.IsAlt) : B = 0 := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have hzero : (2 : R) * B x y = 2 * 0 := by
    rw [mul_zero]
    linear_combination hsymm.eq x y - halt.neg_eq x y
  simpa using h2 hzero

/-- A scalar multiple of a bilinear form by a regular element is nondegenerate if and only if
the original form is nondegenerate. -/
@[simp]
theorem nondegenerate_smul_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : BilinForm R M} {c : R} (hc : IsRegular c) :
    (c • B).Nondegenerate ↔ B.Nondegenerate := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨fun x hx ↦ hl x fun y ↦ ?_, fun y hy ↦ hr y fun x ↦ ?_⟩
    · specialize hx y
      simp only [LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]
    · specialize hy x
      simp only [LinearMap.smul_apply, smul_eq_mul, hy, mul_zero]
  · rintro ⟨hl, hr⟩
    refine ⟨fun x hx ↦ hl x fun y ↦ ?_, fun y hy ↦ hr y fun x ↦ ?_⟩
    · specialize hx y
      simp only [LinearMap.smul_apply, smul_eq_mul, hc.left.mul_left_eq_zero_iff] at hx
      exact hx
    · specialize hy x
      simp only [LinearMap.smul_apply, smul_eq_mul, hc.left.mul_left_eq_zero_iff] at hy
      exact hy

/-- Negating a bilinear form preserves nondegeneracy. -/
@[simp]
theorem nondegenerate_neg_iff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : BilinForm R M} :
    (-B).Nondegenerate ↔ B.Nondegenerate := by
  rw [← neg_one_smul R B]
  exact nondegenerate_smul_iff (isUnit_neg_one : IsUnit (-1 : R)).isRegular

end BilinForm

end TauCeti

namespace Module.Basis

/-- The basis dual to `b` for a nonzero scalar multiple `c • B` of a nondegenerate bilinear form
is `c⁻¹` times the basis dual to `b` for `B`. -/
@[simp]
theorem dualBasis_smul_apply {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] [DecidableEq ι] (b : Module.Basis ι K V)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (c : K) (hc : c ≠ 0) (i : ι) :
    LinearMap.BilinForm.dualBasis (c • B)
        ((TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).mpr hB) b i =
      c⁻¹ • LinearMap.BilinForm.dualBasis B hB b i := by
  let hBc : (c • B).Nondegenerate :=
    (TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hc)).mpr hB
  apply LinearMap.ker_eq_bot.mp hBc.ker_eq_bot
  apply b.ext
  intro j
  simp only [map_smul]
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [LinearMap.BilinForm.apply_dualBasis_left]
  split_ifs
  · simp only [mul_one, inv_mul_cancel₀ hc]
  · simp only [mul_zero]

end Module.Basis
end

/- Source module: TauCeti.LinearAlgebra.QuadraticForm.Radical -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/











/-!
# Radical API for quadratic forms

This file records basic properties of the radical of a quadratic form (such as its invariance under
negation and orthogonal products), the splitting of a form into its radical and quotient parts, and
general consequences of nondegeneracy, together with the two facts about the
quadratic form `x ↦ B x x` of a *symmetric* bilinear form `B` that a Clifford construction consumes:
its polar form is `2 • B`, and nondegeneracy passes from `B` to it as soon as `2` is invertible.

It also splits off the radical. The *regular part* of a quadratic map `Q` is the map
`Q.lift Q.radical le_rfl` that `Q` induces on the quotient by its radical. Over a field, `Q` is
isometric to the orthogonal sum of the zero form on its radical and its regular part, and any
splitting of `Q` as a zero form plus a map with trivial radical recovers both summands up to
isometry. This is the step that reduces the Witt decomposition of a possibly degenerate form to the
regular case.

## Main results

* `QuadraticMap.radical_neg`: negating a quadratic map does not change its radical.
* `QuadraticMap.nondegenerate_neg`: negating a quadratic map does not change its nondegeneracy.
* `QuadraticMap.radical_smul`, `QuadraticMap.nondegenerate_smul_iff`: scaling a quadratic map by a
  unit does not change its radical or its nondegeneracy.
* `QuadraticMap.radical_prod`: the radical of an orthogonal product is the product of the radicals.
* `QuadraticMap.orthogonal_polarBilin_eq_radical_of_isCompl`: the polar orthogonal complement of
  a radical complement is the radical.
* `QuadraticMap.nondegenerate_restrict_of_isCompl_radical`: a radical complement is regular.
* `QuadraticForm.exists_equivalent_zero_radical_prod`: a quadratic form splits
  as the zero form on its radical and a regular complement.
* `QuadraticForm.finrank_radical_eq_of_equivalent_zero_prod` and
  `QuadraticForm.finrank_zeroPart_eq_of_equivalent_zero_prod`: the zero summand in a decomposition
  into a zero form and a regular form has dimension equal to the radical.
* `QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot`: a quadratic map whose polar form has
  trivial kernel is nondegenerate.
* `QuadraticMap.isSymm_polarBilin`: the polar form is symmetric.
* `QuadraticMap.polarBilin_restrict`: polarization commutes with restriction to a submodule.
* `QuadraticMap.Nondegenerate.isCompl_orthogonal`: a subspace on which the form restricts
  nondegenerately is complementary to its polar orthogonal complement.
* `QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal`: in a regular finite-dimensional
  quadratic space, the orthogonal complement of a regular subspace is regular.
* `QuadraticMap.Nondegenerate.prod`: nondegeneracy passes to an orthogonal product.
* `QuadraticMap.Nondegenerate.ne_zero`: a nondegenerate quadratic map on a nontrivial module is
  nonzero.
* `QuadraticMap.Nondegenerate.polarBilin_ne_zero`: a nonzero vector has nonzero polar functional
  for a nondegenerate quadratic form.
* `QuadraticMap.Isometry.injective_of_radical_eq_bot`: an isometry out of a quadratic map with
  trivial radical is injective.
* `QuadraticMap.liftOfSurjective`: descent of a quadratic map along a surjective linear map whose
  kernel lies in the radical.
* `QuadraticMap.IsometryEquiv.restrictComplementLiftRadical`: the restriction to a complement of
  the radical is isometric to the descended form on the quotient.
* `QuadraticMap.IsometryEquiv.prodRadicalLiftOfIsCompl` and
  `QuadraticMap.IsometryEquiv.prodRadicalLift`: a quadratic map is isometric to the product of the
  zero form on its radical and the descended form on the quotient, given a complement or over a
  field, respectively.
* `QuadraticMap.exists_isUnit_of_ne_zero`: a nonzero quadratic form over a semifield has a vector of
  unit norm.
* `QuadraticMap.isUnit_apply_smul`: scaling a vector of unit norm by a unit preserves unit norm.
* `QuadraticMap.Nondegenerate.exists_isUnit`: the same conclusion for a nondegenerate form on a
  nontrivial vector space.
* `TauCeti.nondegenerate_of_span_singleton_eq_top`: a form on a line is nondegenerate when it is
  nonzero on a spanning vector.
* `QuadraticMap.Anisotropic.radical_eq_bot`: an anisotropic quadratic map has trivial radical.
* `QuadraticMap.Anisotropic.nondegenerate`: an anisotropic quadratic map is nondegenerate when
  `2` is invertible.
* `LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip`: the polar form of the quadratic form of a
  symmetric bilinear form `B` is `2 • B`.
* `LinearMap.BilinForm.radical_toQuadraticMap`: the radical of the quadratic form of a symmetric
  bilinear form `B` equals the kernel of `B`.
* `LinearMap.BilinForm.Nondegenerate.toQuadraticMap`: over a ring in which `2` is invertible, the
  quadratic form of a nondegenerate symmetric bilinear form is nondegenerate.
* `QuadraticMap.radical_zero_prod`: the radical of the orthogonal sum of a zero form with `Q`.
* `QuadraticMap.radical_lift_radical`, `QuadraticMap.nondegenerate_lift_radical`: the regular
  part has trivial radical, so it is nondegenerate when `2` is invertible.
* `QuadraticMap.Equivalent.lift_radical`: isometric maps have isometric regular parts.
* `QuadraticMap.equivalent_lift_radical_of_equivalent_zero_prod`,
  `QuadraticMap.nonempty_linearEquiv_radical_of_equivalent_zero_prod`: in any splitting
  `Q ≅ 0 ⊥ Q'` with `Q'` of trivial radical, `Q'` is the regular part and the zero summand lives
  on a copy of the radical.
-/



namespace QuadraticMap

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
  [Module R M] [Module R P]

/-- The polar bilinear form of a scalar-valued quadratic map is symmetric. -/
theorem isSymm_polarBilin (Q : QuadraticForm R M) :
    LinearMap.BilinForm.IsSymm Q.polarBilin :=
  ⟨fun x y => polar_comm Q x y⟩

/-- Polarization commutes with restricting a quadratic map to a submodule. -/
@[simp]
theorem polarBilin_restrict (Q : QuadraticMap R M P) (W : Submodule R M) :
    (Q.restrict W).polarBilin = Q.polarBilin.domRestrict₁₂ W W := by
  ext x y
  simp only [polarBilin_apply_apply, polar, restrict_apply,
    LinearMap.domRestrict₁₂_apply]
  rw [Submodule.coe_add]

/-- Negating a quadratic map does not change its radical. -/
@[simp]
theorem radical_neg (Q : QuadraticMap R M P) : (-Q).radical = Q.radical := by
  ext x
  simp only [QuadraticMap.mem_radical_iff', neg_apply, neg_eq_zero, neg_inj]

/-- Negating a quadratic map does not change its nondegeneracy. -/
@[simp]
theorem nondegenerate_neg (Q : QuadraticMap R M P) :
    (-Q).Nondegenerate ↔ Q.Nondegenerate := by
  have hpolar : (-Q).polarBilin = -Q.polarBilin := by
    ext x y
    exact polar_neg Q x y
  have hker : (-Q).polarBilin.ker = Q.polarBilin.ker := by rw [hpolar, LinearMap.ker_neg]
  constructor
  · rintro ⟨h, hrank⟩
    refine ⟨by simpa only [radical_neg] using h, hker.symm ▸ hrank⟩
  · rintro ⟨h, hrank⟩
    refine ⟨by simpa only [radical_neg] using h, hker ▸ hrank⟩

/-- Scaling a quadratic map by a unit does not change its radical. -/
@[simp]
theorem radical_smul {a : R} (ha : IsUnit a) (Q : QuadraticMap R M P) :
    (a • Q).radical = Q.radical := by
  ext x
  simp only [mem_radical_iff', smul_apply, ha.smul_eq_zero, ha.smul_left_cancel]

/-- Scaling a quadratic map by a unit does not change its nondegeneracy. -/
@[simp]
theorem nondegenerate_smul_iff {a : R} (ha : IsUnit a) (Q : QuadraticMap R M P) :
    (a • Q).Nondegenerate ↔ Q.Nondegenerate := by
  have hker : (a • Q).polarBilin.ker = Q.polarBilin.ker := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, polarBilin_apply_apply, LinearMap.zero_apply,
      FunLike.coe_smul, polar_smul, ha.smul_eq_zero]
  constructor
  · rintro ⟨h, hrank⟩
    exact ⟨radical_smul ha Q ▸ h, hker ▸ hrank⟩
  · rintro ⟨h, hrank⟩
    exact ⟨(radical_smul ha Q).symm ▸ h, hker.symm ▸ hrank⟩

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- The radical of an orthogonal product is the product of the two radicals when two is
invertible. -/
@[simp]
theorem radical_prod [Invertible (2 : R)] (Q : QuadraticMap R M P) (Q' : QuadraticMap R M' P) :
    (Q.prod Q').radical = Q.radical.prod Q'.radical := by
  rw [radical_eq_ker_polarBilin, radical_eq_ker_polarBilin, radical_eq_ker_polarBilin]
  ext p
  simp only [Submodule.mem_prod, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.zero_apply]
  constructor
  · intro hp
    exact ⟨fun x ↦ by simpa using hp (x, 0), fun x ↦ by simpa using hp (0, x)⟩
  · rintro ⟨hp, hp'⟩ x
    simpa using congrArg₂ (· + ·) (hp x.1) (hp' x.2)

/-- A quadratic map whose polar form has trivial kernel is nondegenerate. -/
theorem nondegenerate_of_ker_polarBilin_eq_bot {Q : QuadraticMap R M P}
    (hker : Q.polarBilin.ker = ⊥) : Q.Nondegenerate := by
  refine ⟨le_antisymm (Q.radical_le_ker_polarBilin.trans hker.le) bot_le, ?_⟩
  rw [hker]
  nontriviality R
  simp only [rank_subsingleton', zero_le]

/-- The polar orthogonal complement of a complement to the radical is the radical. -/
theorem orthogonal_polarBilin_eq_radical_of_isCompl [Invertible (2 : R)]
    (Q : QuadraticForm R M) {C : Submodule R M} (hC : IsCompl Q.radical C) :
    LinearMap.BilinForm.orthogonal Q.polarBilin C = Q.radical := by
  rw [radical_eq_ker_polarBilin] at hC ⊢
  calc
    LinearMap.BilinForm.orthogonal Q.polarBilin C =
        LinearMap.BilinForm.orthogonal Q.polarBilin (C ⊔ Q.polarBilin.ker) :=
      by
        apply le_antisymm _ (Submodule.orthogonalBilin_le le_sup_left)
        intro x hx y hy
        obtain ⟨c, hc, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
        rw [map_add, LinearMap.add_apply, hx c hc,
          show Q.polarBilin k x = 0 from LinearMap.congr_fun (LinearMap.mem_ker.mp hk) x,
          add_zero]
    _ = LinearMap.BilinForm.orthogonal Q.polarBilin ⊤ := by rw [hC.symm.sup_eq_top]
    _ = Q.polarBilin.ker := LinearMap.BilinForm.orthogonal_top_eq_ker Q.isSymm_polarBilin.isRefl

/-- Restricting a quadratic form to a complement of its radical gives a nondegenerate form. -/
theorem nondegenerate_restrict_of_isCompl_radical [Invertible (2 : R)]
    (Q : QuadraticForm R M) {C : Submodule R M} (hC : IsCompl Q.radical C) :
    (Q.restrict C).Nondegenerate := by
  rw [← nondegenerate_polar_iff, polarBilin_restrict]
  apply LinearMap.IsSymm.nondegenerate_restrict_of_isCompl_ker
    (LinearMap.BilinForm.isSymm_iff.mp Q.isSymm_polarBilin)
  simpa only [← radical_eq_ker_polarBilin] using hC.symm

/-- The quadratic map that `Q` induces on the quotient by its radical has trivial radical. -/
@[simp]
theorem radical_lift_radical (Q : QuadraticMap R M P) :
    (Q.lift Q.radical le_rfl).radical = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    obtain ⟨h0, hadd⟩ := mem_radical_iff'.mp hx
    refine (Submodule.Quotient.mk_eq_zero _).mpr (mem_radical_iff'.mpr ⟨h0, fun n => ?_⟩)
    simpa only [← Submodule.Quotient.mk_add, lift_mk] using hadd (Submodule.Quotient.mk n)

/-- **The quotient by the radical is nondegenerate.** When two is invertible, the form induced
on `M ⧸ Q.radical` has no radical: a class orthogonal to every class is represented by a vector
in `Q.radical`, hence is zero. This is the regular quotient used in the Witt decomposition of a
possibly degenerate form. -/
theorem nondegenerate_lift_radical [Invertible (2 : R)] (Q : QuadraticForm R M) :
    (Q.lift Q.radical le_rfl).Nondegenerate := by
  rw [nondegenerate_iff_radical_eq_bot, radical_lift_radical]

/-- **An isometry out of a quadratic map with trivial radical is injective.** Its kernel lies in the
radical: an element `x` killed by `f` has `Q₁ x = Q₂ 0 = 0` and `Q₁ (x + n) = Q₂ (f n) = Q₁ n`. -/
theorem Isometry.injective_of_radical_eq_bot {Q₁ : QuadraticMap R M P} {Q₂ : QuadraticMap R M' P}
    (f : Q₁.Isometry Q₂) (h : Q₁.radical = ⊥) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
  have hmem : x ∈ Q₁.radical := mem_radical_iff'.2
    ⟨by rw [← f.map_app, hx, map_zero], fun n => by rw [← f.map_app, ← f.map_app, map_add, hx,
      zero_add]⟩
  simpa [h] using hmem

section QuotientRadicalIsometry

variable {N : Type*} [AddCommGroup N] [Module R N] {Q : QuadraticMap R M P}
  {S : QuadraticMap R N P}

/-- An isometry of quadratic maps descends to an isometry of their quotients by the radical. -/
noncomputable def IsometryEquiv.quotientRadical (e : Q.IsometryEquiv S) :
    (Q.lift Q.radical le_rfl).IsometryEquiv (S.lift S.radical le_rfl) where
  __ := Submodule.Quotient.equiv Q.radical S.radical e.toLinearEquiv e.map_radical
  map_app' x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp [Submodule.Quotient.equiv_apply, QuadraticMap.lift_mk]

/-- The quotient isometry sends the class of a vector to the class of its image. -/
@[simp]
theorem IsometryEquiv.quotientRadical_mk (e : Q.IsometryEquiv S) (x : M) :
    e.quotientRadical (Submodule.Quotient.mk x : M ⧸ Q.radical) =
      (Submodule.Quotient.mk (e x) : N ⧸ S.radical) := by
  dsimp [IsometryEquiv.quotientRadical]
  rfl

/-- Equivalent quadratic maps have equivalent quotients by their radicals. -/
theorem Equivalent.lift_radical (h : Q.Equivalent S) :
    (Q.lift Q.radical le_rfl).Equivalent (S.lift S.radical le_rfl) := by
  obtain ⟨e⟩ := h
  exact ⟨e.quotientRadical⟩

end QuotientRadicalIsometry

/-- A nonzero quadratic form over a semifield has a vector of unit norm. -/
theorem exists_isUnit_of_ne_zero {K V : Type*} [Semifield K] [AddCommMonoid V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q ≠ 0) : ∃ v, IsUnit (Q v) := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hQ
  exact ⟨v, isUnit_iff_ne_zero.mpr hv⟩

/-- Scaling a vector of unit norm by a unit preserves unit norm. -/
theorem isUnit_apply_smul {S N : Type*} [CommSemiring S] [AddCommMonoid N] [Module S N]
    {Q : QuadraticForm S N} {c : S} {v : N}
    (hc : IsUnit c) (hv : IsUnit (Q v)) : IsUnit (Q (c • v)) := by
  rw [QuadraticMap.map_smul]
  simpa [smul_eq_mul, mul_assoc] using (hc.mul (hc.mul hv))

section LiftOfSurjective

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Descend a quadratic map along a surjective linear map whose kernel lies in its radical.

Mathlib's `QuadraticMap.lift` descends along the quotient by a submodule of the radical.  A
quotient is usually presented instead by a surjection onto a concrete group — reduction modulo `m`
onto `ZMod m`, say — and this is that formulation. -/
noncomputable def liftOfSurjective (Q : QuadraticMap R M P) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ Q.radical) : QuadraticMap R N P :=
  (Q.lift (LinearMap.ker f) h).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap

/-- The descended quadratic map takes the original value on every representative. -/
@[simp]
theorem liftOfSurjective_apply (Q : QuadraticMap R M P) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ Q.radical) (x : M) :
    liftOfSurjective Q f hf h (f x) = Q x := by
  rw [liftOfSurjective, QuadraticMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, QuadraticMap.lift_mk]

end LiftOfSurjective

section QuotientByRadical

variable {N : Type*} [AddCommGroup N] [Module R N]

private theorem quotientEquivOfIsCompl_symm_apply {S : Submodule R M}
    (W : Submodule R M) (hW : IsCompl S W) (x : W) :
    (S.quotientEquivOfIsCompl W hW).symm x =
      (Submodule.Quotient.mk (x : M) : M ⧸ S) :=
  LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) x

/-- The restriction of a quadratic map to a complement of its radical is isometric to the
quadratic map descended to the quotient by the radical. -/
noncomputable def IsometryEquiv.restrictComplementLiftRadical (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    (Q.restrict W).IsometryEquiv (Q.lift Q.radical le_rfl) where
  toLinearEquiv := (Q.radical.quotientEquivOfIsCompl W hW).symm
  map_app' x := by
    -- Expose the quotient equivalence hidden by the isometry-equivalence coercion.
    change Q.lift Q.radical le_rfl ((Q.radical.quotientEquivOfIsCompl W hW).symm x) = _
    rw [quotientEquivOfIsCompl_symm_apply]
    simp only [QuadraticMap.lift_mk, QuadraticMap.restrict_apply]

/-- The complement-to-quotient isometry sends a vector to its quotient class. -/
@[simp]
theorem IsometryEquiv.restrictComplementLiftRadical_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : W) :
    IsometryEquiv.restrictComplementLiftRadical Q W hW x =
      (Submodule.Quotient.mk (x : M) : M ⧸ Q.radical) := by
  exact quotientEquivOfIsCompl_symm_apply W hW x

/-- The inverse complement-to-quotient isometry is the quotient equivalence. -/
@[simp]
theorem IsometryEquiv.restrictComplementLiftRadical_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M ⧸ Q.radical) :
    (IsometryEquiv.restrictComplementLiftRadical Q W hW).symm x =
      Q.radical.quotientEquivOfIsCompl W hW x := by
  rfl

/-- The direct sum of a complement and the radical maps to their sum in the ambient module. -/
noncomputable def IsometryEquiv.restrictProdRadicalOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((Q.restrict W).prod (0 : QuadraticMap R Q.radical P)).IsometryEquiv Q where
  toLinearEquiv := W.prodEquivOfIsCompl Q.radical hW.symm
  map_app' x := by
    -- Expose the sum map underlying the direct-sum equivalence.
    change Q (W.prodEquivOfIsCompl Q.radical hW.symm x) = _
    rw [Submodule.coe_prodEquivOfIsCompl', QuadraticMap.prod_apply,
      QuadraticMap.restrict_apply, add_comm,
      (QuadraticMap.mem_radical_iff'.mp x.2.2).2]
    simp

/-- The direct-sum isometry adds the complement and radical components. -/
@[simp]
theorem IsometryEquiv.restrictProdRadicalOfIsCompl_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : W × Q.radical) :
    IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW x = (x.1 : M) + x.2 := by
  -- An `IsometryEquiv` coerces to its underlying `LinearEquiv`; expose that coercion to apply
  -- the public sum formula for `prodEquivOfIsCompl`.
  change W.prodEquivOfIsCompl Q.radical hW.symm x = _
  exact Submodule.coe_prodEquivOfIsCompl' (p := W) (q := Q.radical) hW.symm x

/-- The inverse direct-sum isometry extracts the complement and radical projections. -/
@[simp]
theorem IsometryEquiv.restrictProdRadicalOfIsCompl_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M) :
    (IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW).symm x =
      (W.projectionOnto Q.radical hW.symm x, Q.radical.projectionOnto W hW x) := by
  -- The inverse isometry coerces to the inverse of its underlying `LinearEquiv`, so apply the
  -- public inverse formula for `prodEquivOfIsCompl` after exposing that coercion.
  change (W.prodEquivOfIsCompl Q.radical hW.symm).symm x = _
  exact Submodule.prodEquivOfIsCompl_symm_apply hW.symm x

/-- Given a complement to the radical, a quadratic map is isometric to the product of the zero
form on its radical and the descended form on the quotient. -/
noncomputable def IsometryEquiv.prodRadicalLiftOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((0 : QuadraticMap R Q.radical P).prod (Q.lift Q.radical le_rfl)).IsometryEquiv Q :=
  ((QuadraticMap.IsometryEquiv.prodComm (0 : QuadraticMap R Q.radical P)
      (Q.lift Q.radical le_rfl)).trans
    ((IsometryEquiv.restrictComplementLiftRadical Q W hW).symm.prod
      (QuadraticMap.IsometryEquiv.refl (0 : QuadraticMap R Q.radical P)))).trans
    (IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW)

/-- The decomposition maps a pair to its complement representative plus its radical component. -/
@[simp]
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : Q.radical × M ⧸ Q.radical) :
    IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW x =
      (Q.radical.quotientEquivOfIsCompl W hW x.2 : M) + x.1 := by
  -- Composition and product of isometries coerce to composition and product of their underlying
  -- linear equivalences; expose this composite to use the application lemmas below.
  change IsometryEquiv.restrictProdRadicalOfIsCompl Q W hW
    ((IsometryEquiv.restrictComplementLiftRadical Q W hW).symm x.2, x.1) = _
  rw [IsometryEquiv.restrictProdRadicalOfIsCompl_apply,
    IsometryEquiv.restrictComplementLiftRadical_symm_apply]

/-- The decomposition sends a radical vector and zero quotient class to that vector. -/
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_apply_radical (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : Q.radical) :
    IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW (x, 0) = x := by
  rw [IsometryEquiv.prodRadicalLiftOfIsCompl_apply]
  simp

/-- The quotient component of the image under the complement-based decomposition is the input
class. -/
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_mkQ_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W)
    (x : Q.radical × M ⧸ Q.radical) :
    Submodule.Quotient.mk (IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW x) = x.2 := by
  rw [IsometryEquiv.prodRadicalLiftOfIsCompl_apply, add_comm]
  simp

/-- The quotient component of the inverse decomposition is the quotient class of its input. -/
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply_snd (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M) :
    ((IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).symm x).2 =
      Submodule.Quotient.mk x := by
  simpa using (IsometryEquiv.prodRadicalLiftOfIsCompl_mkQ_apply Q W hW
    ((IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).symm x)).symm

/-- The inverse decomposition pairs the radical projection with the quotient class. -/
@[simp]
theorem IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M) :
    (IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).symm x =
      (Q.radical.projectionOnto W hW x, Submodule.Quotient.mk x) := by
  apply Prod.ext
  · have h := congrArg (Q.radical.projectionOnto W hW)
      ((IsometryEquiv.prodRadicalLiftOfIsCompl Q W hW).apply_symm_apply x)
    simpa only [IsometryEquiv.prodRadicalLiftOfIsCompl_apply, map_add, zero_add,
      Submodule.projectionOnto_apply_right hW,
      Submodule.projectionOnto_apply_left hW] using h
  · exact IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply_snd Q W hW x

end QuotientByRadical

section QuotientByRadical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every quadratic map over a field splits as the zero form on its radical and the descended form
on the quotient by the radical. The complement used to construct the isometry is noncanonical. -/
noncomputable def IsometryEquiv.prodRadicalLift {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) :
    ((0 : QuadraticMap K Q.radical P).prod (Q.lift Q.radical le_rfl)).IsometryEquiv Q :=
  IsometryEquiv.prodRadicalLiftOfIsCompl Q (Submodule.exists_isCompl Q.radical).choose
    (Submodule.exists_isCompl Q.radical).choose_spec

/-- The field-level decomposition maps a radical vector and zero quotient class to that vector. -/
@[simp]
theorem IsometryEquiv.prodRadicalLift_apply_radical {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P)
    (x : Q.radical) : IsometryEquiv.prodRadicalLift Q (x, 0) = x := by
  simp [IsometryEquiv.prodRadicalLift]

/-- The quotient component of the image under the field-level decomposition is the input class. -/
@[simp]
theorem IsometryEquiv.prodRadicalLift_mkQ_apply {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P)
    (x : Q.radical × V ⧸ Q.radical) :
    Submodule.Quotient.mk (IsometryEquiv.prodRadicalLift Q x) = x.2 := by
  simp [IsometryEquiv.prodRadicalLift]

/-- The quotient component of the inverse field-level decomposition is the quotient class. -/
theorem IsometryEquiv.prodRadicalLift_symm_apply_snd {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) (x : V) :
    ((IsometryEquiv.prodRadicalLift Q).symm x).2 = Submodule.Quotient.mk x := by
  simpa using (IsometryEquiv.prodRadicalLift_mkQ_apply Q
    ((IsometryEquiv.prodRadicalLift Q).symm x)).symm

/-- The inverse field-level decomposition pairs the radical projection with the quotient class. -/
@[simp]
theorem IsometryEquiv.prodRadicalLift_symm_apply {P : Type*} [AddCommGroup P] [Module K P]
    (Q : QuadraticMap K V P) (x : V) :
    (IsometryEquiv.prodRadicalLift Q).symm x =
      ((Q.radical.projectionOnto (Submodule.exists_isCompl Q.radical).choose
        (Submodule.exists_isCompl Q.radical).choose_spec x), Submodule.Quotient.mk x) := by
  simp only [IsometryEquiv.prodRadicalLift,
    IsometryEquiv.prodRadicalLiftOfIsCompl_symm_apply]

end QuotientByRadical

end QuadraticMap

namespace QuadraticMap.Nondegenerate

variable {R M M' P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup P] [Module R P]

/-- The polar functional of a nonzero vector is nonzero for a nondegenerate quadratic form. -/
theorem polarBilin_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Invertible (2 : K)] {Q : QuadraticForm K V} {u : V}
    (hQ : Q.Nondegenerate) (hu : u ≠ 0) : Q.polarBilin u ≠ 0 :=
  fun h => hu ((nondegenerate_polar_iff.mpr hQ).1 u fun y => by rw [h, LinearMap.zero_apply])

/-- The orthogonal product of two nondegenerate quadratic maps is nondegenerate, when `2` is
invertible in the coefficient ring. -/
theorem prod [Invertible (2 : R)] {Q : QuadraticMap R M P} {Q' : QuadraticMap R M' P}
    (hQ : Q.Nondegenerate) (hQ' : Q'.Nondegenerate) : (Q.prod Q').Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_prod,
    hQ.radical_eq_bot, hQ'.radical_eq_bot, Submodule.prod_bot]

/-- A nondegenerate quadratic map on a nontrivial module is nonzero. -/
theorem ne_zero [Nontrivial M] {Q : QuadraticMap R M P} (hQ : Q.Nondegenerate) : Q ≠ 0 := by
  intro hzero
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  apply hv
  have hm : v ∈ Q.radical := by
    rw [hzero, QuadraticMap.mem_radical_iff']
    simp
  rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hm

/-- A nondegenerate quadratic form on a nontrivial vector space has a vector of nonzero norm. -/
theorem exists_isUnit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) :
    ∃ v, IsUnit (Q v) := QuadraticMap.exists_isUnit_of_ne_zero hQ.ne_zero

section Orthogonal

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V} {W : Submodule K V}

/-- A subspace on which a quadratic form restricts nondegenerately is complementary to its
orthogonal complement. -/
theorem isCompl_orthogonal (hW : (Q.restrict W).Nondegenerate) :
    IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) := by
  apply LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    Q.isSymm_polarBilin.isRefl
  have hpolar := QuadraticMap.nondegenerate_polar_iff.mpr hW
  rwa [QuadraticMap.polarBilin_restrict] at hpolar

/-- In a regular finite-dimensional quadratic space, the orthogonal complement of a regular
subspace is regular. -/
theorem nondegenerate_restrict_orthogonal (hQ : Q.Nondegenerate)
    (hW : (Q.restrict W).Nondegenerate) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W)).Nondegenerate := by
  have hB : Q.polarBilin.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mpr hQ
  have hBsymm : Q.polarBilin.IsRefl := Q.isSymm_polarBilin.isRefl
  have hcomp : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) :=
    hW.isCompl_orthogonal
  apply QuadraticMap.nondegenerate_polar_iff.mp
  rw [QuadraticMap.polarBilin_restrict]
  exact
    (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal
      (B := Q.polarBilin) hBsymm).mpr (by
      rw [LinearMap.BilinForm.orthogonal_orthogonal hB hBsymm]
      exact hcomp.symm)

end Orthogonal

end QuadraticMap.Nondegenerate

namespace QuadraticMap

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A nondegenerate quadratic space of dimension at least two has an anisotropic vector
orthogonal to any given anisotropic vector. -/
theorem exists_orthogonal_anisotropic [NeZero (2 : K)]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hrank : 2 ≤ Module.finrank K V) {y : V}
    (hy : Q y ≠ 0) : ∃ z : V, Q.IsOrtho z y ∧ Q z ≠ 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  let B : LinearMap.BilinForm K V := Q.polarBilin
  let W : Submodule K V := B.orthogonal (K ∙ y)
  have hB : B.Nondegenerate := (QuadraticMap.nondegenerate_polar_iff (Q := Q)).mpr hQ
  have hBsymm : B.IsSymm := Q.isSymm_polarBilin
  have hByy : B y y ≠ 0 := by
    simpa only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat] using mul_ne_zero (NeZero.ne (2 : K)) hy
  have hWnondeg : (B.restrict W).Nondegenerate :=
    B.restrict_nondegenerate_orthogonal_spanSingleton hB hBsymm.isRefl hByy
  have hWrank : 0 < Module.finrank K W := by
    dsimp only [W]
    rw [B.finrank_orthogonal hB]
    rw [finrank_span_singleton (fun h => hy (by simp [h]))]
    omega
  let _ : Nontrivial W := Module.nontrivial_of_finrank_pos hWrank
  obtain ⟨z, hz⟩ := LinearMap.BilinForm.exists_bilinForm_self_ne_zero
    hWnondeg.ne_zero (LinearMap.BilinForm.isSymm_iff.mp (hBsymm.restrict W))
  refine ⟨z, ?_, ?_⟩
  · apply QuadraticMap.isOrtho_polarBilin.mp
    simpa only [B, W, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] using
      z.2 y (Submodule.mem_span_singleton_self y)
  · have hz' : B (z : V) (z : V) ≠ 0 := by
      simpa only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] using hz
    simpa only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
      Nat.cast_ofNat, mul_ne_zero_iff_left (NeZero.ne (2 : K))] using hz'

end QuadraticMap

namespace QuadraticMap.Anisotropic

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

/-- An anisotropic quadratic map has trivial radical. -/
theorem radical_eq_bot {Q : QuadraticMap R M P} (hQ : Q.Anisotropic) : Q.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact hQ v (QuadraticMap.mem_radical_iff'.mp hv).1

/-- An anisotropic quadratic map is nondegenerate when `2` is invertible. -/
theorem nondegenerate [Invertible (2 : R)] {Q : QuadraticMap R M P}
    (hQ : Q.Anisotropic) : Q.Nondegenerate :=
  QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hQ.radical_eq_bot

end QuadraticMap.Anisotropic

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- **The polar form of the quadratic form of a symmetric bilinear form `B` is `2 • B`.** The polar
form is `B + B.flip`, so symmetry collapses it. -/
theorem BilinMap.polarBilin_toQuadraticMap_of_flip {B : LinearMap.BilinMap R M N}
    (hB : LinearMap.flip B = B) :
    QuadraticMap.polarBilin B.toQuadraticMap = (2 : R) • B := by
  rw [BilinMap.polarBilin_toQuadraticMap, hB, two_smul]

/-- The radical of the quadratic form of a symmetric bilinear form equals the kernel of the
bilinear form over a commutative ring in which `2` is invertible. -/
theorem BilinForm.radical_toQuadraticMap [Invertible (2 : R)] (B : LinearMap.BilinForm R M)
    (hB : B.IsSymm) :
    B.toQuadraticMap.radical = B.ker := by
  rw [QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := R) hB.eq]

/-- **Nondegeneracy passes from a symmetric bilinear form to its quadratic form** over a ring in
which `2` is invertible. Some hypothesis on `2` is needed: a quadratic form is a finer invariant
than its polar form, and it is the bilinear form, not the polar form `2 • B`, that is assumed
nondegenerate here. -/
theorem BilinForm.Nondegenerate.toQuadraticMap [Invertible (2 : R)] {B : LinearMap.BilinForm R M}
    (hB : B.Nondegenerate) (hflip : LinearMap.flip B = B) :
    (BilinMap.toQuadraticMap B).Nondegenerate := by
  rw [← QuadraticMap.nondegenerate_associated_iff,
    QuadraticMap.associated_left_inverse' R hflip]
  exact hB

end LinearMap

namespace TauCeti

variable {R V : Type*} [CommRing R] [IsDomain R] [Invertible (2 : R)] [AddCommGroup V]
  [Module R V]

/-- A form on a line spanned by a vector of nonzero value is nondegenerate. -/
theorem nondegenerate_of_span_singleton_eq_top {Q : QuadraticForm R V} {v : V}
    (hspan : Submodule.span R {v} = ⊤) (hv : Q v ≠ 0) : Q.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨c, rfl⟩ := (Submodule.span_singleton_eq_top_iff R v).mp hspan z
  have hpolar : QuadraticMap.polar Q (c • v) v = 0 := by
    simpa using congrArg (fun L : V →ₗ[R] R => L v) hz
  rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_self] at hpolar
  have hc : c = 0 := by simpa [(isUnit_of_invertible (2 : R)).ne_zero, hv] using hpolar
  rw [hc, zero_smul]

/-- The form `x ↦ a x²` on `R` is nondegenerate for `a ≠ 0`. -/
theorem _root_.QuadraticMap.nondegenerate_smul_sq {a : R} (ha : a ≠ 0) :
    (a • QuadraticMap.sq : QuadraticForm R R).Nondegenerate :=
  nondegenerate_of_span_singleton_eq_top (v := 1) (by simp) (by simpa using ha)

end TauCeti

/-! ### The regular part of a quadratic map -/

namespace QuadraticMap

section RegularPart

variable {R M N T P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P]

/-- The radical of the orthogonal sum of a zero form with `Q` consists of the pairs whose second
component lies in the radical of `Q`. Unlike `QuadraticMap.radical_prod`, this needs no hypothesis
on `2`. -/
@[simp]
theorem radical_zero_prod (Q : QuadraticMap R N P) :
    ((0 : QuadraticMap R T P).prod Q).radical = (⊤ : Submodule R T).prod Q.radical := by
  ext ⟨t, x⟩
  simp [mem_radical_iff', Prod.forall]

/-- The regular part of `Q` is computed by any surjection `f` whose kernel is the radical of `Q` and
through which `Q` factors. -/
theorem equivalent_lift_radical_of_comp_eq (Q : QuadraticMap R M P) {Q' : QuadraticMap R N P}
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hker : LinearMap.ker f = Q.radical)
    (hQ : Q'.comp f = Q) : (Q.lift Q.radical le_rfl).Equivalent Q' := by
  refine ⟨{ toLinearEquiv :=
              (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)
            map_app' := fun x => ?_ }⟩
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    simpa [LinearMap.quotKerEquivOfSurjective_apply_mk] using DFunLike.congr_fun hQ m

/-- **Uniqueness of the regular part.** If `Q` is isometric to the orthogonal sum of a zero form and
a quadratic map `Q'` with trivial radical, then `Q'` is isometric to the regular part of `Q`. -/
theorem equivalent_lift_radical_of_equivalent_zero_prod (Q : QuadraticMap R M P)
    {Q' : QuadraticMap R N P} (h : Q.Equivalent ((0 : QuadraticMap R T P).prod Q'))
    (hQ' : Q'.radical = ⊥) : (Q.lift Q.radical le_rfl).Equivalent Q' :=
  h.lift_radical.trans <| ((0 : QuadraticMap R T P).prod Q').equivalent_lift_radical_of_comp_eq
    (LinearMap.snd R T N) LinearMap.snd_surjective
    (by rw [radical_zero_prod, hQ', ← Submodule.comap_snd, Submodule.comap_bot])
    (by ext; simp)

/-- **Uniqueness of the totally isotropic part.** If `Q` is isometric to the orthogonal sum of the
zero form on `T` and a quadratic map with trivial radical, then `T` is linearly equivalent to the
radical of `Q`. -/
theorem nonempty_linearEquiv_radical_of_equivalent_zero_prod (Q : QuadraticMap R M P)
    {Q' : QuadraticMap R N P} (h : Q.Equivalent ((0 : QuadraticMap R T P).prod Q'))
    (hQ' : Q'.radical = ⊥) : Nonempty (T ≃ₗ[R] Q.radical) := by
  obtain ⟨e⟩ := h
  have hrad :
      LinearMap.range (LinearMap.inl R T N) = Q.radical.map e.toLinearEquiv.toLinearMap := by
    rw [← LinearMap.ker_snd, ← Submodule.comap_bot, Submodule.comap_snd, ← hQ', ← radical_zero_prod]
    exact e.map_radical.symm
  exact ⟨((LinearEquiv.ofInjective _ LinearMap.inl_injective).trans
    (LinearEquiv.ofEq _ _ hrad)).trans (e.toLinearEquiv.submoduleMap Q.radical).symm⟩

end RegularPart

end QuadraticMap

namespace QuadraticForm

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- Every quadratic form is an orthogonal sum of the zero form on its radical
and a nondegenerate restriction to a complementary subspace.

The complement argument follows Lam, *Introduction to Quadratic Forms over Fields*, Chapter I,
§4. -/
theorem exists_equivalent_zero_radical_prod
    {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) :
    ∃ C : Submodule K V, IsCompl Q.radical C ∧ (Q.restrict C).Nondegenerate ∧
      Q.Equivalent ((0 : QuadraticForm K Q.radical).prod (Q.restrict C)) := by
  obtain ⟨C, hC⟩ := Q.radical.exists_isCompl
  -- The product-isometry API imports this module, so construct the splitting isometry here.
  have heq : ((Q.restrict C).prod (Q.restrict Q.radical)).IsometryEquiv Q :=
    { toLinearEquiv := C.prodEquivOfIsCompl Q.radical hC.symm
      map_app' := fun x => by
        -- Normalize the bundled isometry goal with `change` so `map_add` applies directly:
        -- `Submodule.prodEquivOfIsCompl` evaluates to the sum of the coerced components,
        -- and `QuadraticMap.prod` and `QuadraticMap.restrict` evaluate to the sum of their
        -- values under `Q`. These reductions are definitional.
        change Q ((x.1 : V) + x.2) = Q x.1 + Q x.2
        rw [QuadraticMap.map_add Q]
        have hx : (x.2 : V) ∈ LinearMap.BilinForm.orthogonal Q.polarBilin C := by
          rw [Q.orthogonal_polarBilin_eq_radical_of_isCompl hC]
          exact x.2.2
        rw [← QuadraticMap.polarBilin_apply_apply, hx x.1 x.1.2, add_zero] }
  have hradZero : Q.restrict Q.radical = (0 : QuadraticForm K Q.radical) := by
    ext x
    exact (QuadraticMap.mem_radical_iff'.mp x.2).1
  refine ⟨C, hC, Q.nondegenerate_restrict_of_isCompl_radical hC, ?_⟩
  rw [hradZero] at heq
  exact ⟨heq.symm.trans (QuadraticMap.IsometryEquiv.prodComm _ _)⟩

omit [Invertible (2 : K)] in
/-- If a quadratic form is isometric to a zero form orthogonally summed with a regular form, the
dimension of its radical is the dimension of the zero summand. -/
theorem finrank_radical_eq_of_equivalent_zero_prod
    {V R W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    [AddCommGroup W] [Module K W]
    (Q : QuadraticForm K V) (A : QuadraticForm K W) (hA : A.Nondegenerate)
    (e : Q.Equivalent ((0 : QuadraticForm K R).prod A)) :
    Module.finrank K Q.radical = Module.finrank K R := by
  have hradA : ((0 : QuadraticForm K R).prod A).radical =
      (⊤ : Submodule K R).prod (⊥ : Submodule K W) := by
    rw [QuadraticMap.radical_zero_prod, hA.radical_eq_bot]
  have hdimA : Module.finrank K R = Module.finrank K ((0 : QuadraticForm K R).prod A).radical := by
    rw [hradA]
    calc
      Module.finrank K R = Module.finrank K
          ((⊤ : Submodule K R) × (⊥ : Submodule K W)) := by
        rw [Module.finrank_prod, finrank_top, finrank_bot, add_zero]
      _ = Module.finrank K ((⊤ : Submodule K R).prod (⊥ : Submodule K W)) :=
        (Submodule.prodEquiv _ _).finrank_eq.symm
  exact (QuadraticMap.Equivalent.rank_radical_eq e).trans hdimA.symm

omit [Invertible (2 : K)] in
/-- The dimensions of the zero summands agree whenever one quadratic form is isometric to two
orthogonal sums of a zero form and a regular form. -/
theorem finrank_zeroPart_eq_of_equivalent_zero_prod
    {V R S W W' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W']
    (Q : QuadraticForm K V) (A : QuadraticForm K W) (B : QuadraticForm K W')
    (hA : A.Nondegenerate) (hB : B.Nondegenerate)
    (e : Q.Equivalent ((0 : QuadraticForm K R).prod A))
    (e' : Q.Equivalent ((0 : QuadraticForm K S).prod B)) :
    Module.finrank K R = Module.finrank K S := by
  rw [← finrank_radical_eq_of_equivalent_zero_prod Q A hA e,
    ← finrank_radical_eq_of_equivalent_zero_prod Q B hB e']

end QuadraticForm
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.Norm -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/









/-!
# Norms of integral lattices

The norm of a vector in an integral lattice is its self-pairing under the lattice bilinear form.
On lattice vectors this rational value has a canonical integral lift, the integral norm.

This file develops the rational and integral norm quadratic forms, their basic properties and
polarization identities, and the set of lattice vectors having a prescribed norm. An
integral-lattice isometry induces an isometry equivalence of the rational norm forms and preserves
the integral norm on the carrier.

## Main definitions

* `TauCeti.IntegralLattice.norm`: the rational quadratic form on ambient vectors.
* `TauCeti.IntegralLattice.integralNorm`: the induced integer quadratic form on lattice vectors.
* `TauCeti.IntegralLattice.normParity`: the integral norm modulo two as an additive character.
* `TauCeti.IntegralLattice.vectorsOfNorm`: the lattice vectors of a specified rational norm.

## Main results

* `TauCeti.IntegralLattice.norm_apply`: evaluating the rational norm yields self-pairing.
* `TauCeti.IntegralLattice.nondegenerate_norm`: the rational norm of a nondegenerate lattice is
  nondegenerate.
* `TauCeti.IntegralLattice.integralNorm_apply`: evaluating the integral norm yields
  integral self-pairing.
* `TauCeti.IntegralLattice.integralNorm_cast`: the integral norm recovers the rational norm in `ℚ`.
* `TauCeti.IntegralLattice.exists_integralNorm_ne_zero`: a nondegenerate lattice in a nonzero
  space has a vector of nonzero norm.
* `TauCeti.IntegralLattice.Isometry.normIsometryEquiv`: the norm-form isometry induced by a lattice
  isometry.
* `TauCeti.IntegralLattice.norm_add`: polarization identity for the rational norm.
* `TauCeti.IntegralLattice.norm_sub`: subtractive polarization identity for the rational norm.
* `TauCeti.IntegralLattice.integralNorm_add`: polarization identity for the integral norm.
* `TauCeti.IntegralLattice.integralNorm_sub`: subtractive polarization identity for the integral
  norm.
* `TauCeti.IntegralLattice.mem_vectorsOfNorm_intCast` and
  `TauCeti.IntegralLattice.mem_vectorsOfNorm_natCast`: characterization of integer-norm vectors.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
* `TauCetiRoadmap/IntegralLattices/README.md`
* `TauCetiRoadmap/IntegralLattices/Suggested.lean`
-/



namespace TauCeti

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

namespace IntegralLattice

/-! ## Norms -/

/-- The rational quadratic form on ambient vectors given by self-pairing. -/
def norm (L : IntegralLattice V) : QuadraticForm ℚ V := L.form.toQuadraticMap

/-- The rational norm form is the quadratic form associated to the ambient bilinear form. -/
theorem norm_def (L : IntegralLattice V) :
    L.norm = L.form.toQuadraticMap :=
  (rfl)

/-- The ambient rational norm form of a nondegenerate integral lattice is nondegenerate. -/
theorem nondegenerate_norm (L : IntegralLattice V) [L.IsNondegenerate] :
    L.norm.Nondegenerate := by
  rw [norm_def]
  exact L.form_nondegenerate.toQuadraticMap L.form_flip

-- The evaluation and negation identities below remain explicit rewrite lemmas. Registering them
-- with `simp` makes the specialized cast, zero, and scaling rules fail the `simpNF` linter.

/-- Evaluating the rational norm of an ambient vector yields its self-pairing. -/
theorem norm_apply (L : IntegralLattice V) (x : V) : L.norm x = L.form x x :=
  LinearMap.BilinMap.toQuadraticMap_apply L.form x

/-- The canonical integer quadratic form induced on the lattice carrier. -/
noncomputable def integralNorm (L : IntegralLattice V) : QuadraticForm ℤ L :=
  L.integralForm.toQuadraticMap

/-- Evaluating the integral norm of a lattice vector yields its integral self-pairing. -/
theorem integralNorm_apply (L : IntegralLattice V) (x : L) :
    L.integralNorm x = L.integralForm x x :=
  LinearMap.BilinMap.toQuadraticMap_apply L.integralForm x

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- An integral-lattice isometry, regarded as an isometry equivalence of the associated rational
norm forms. -/
def normIsometryEquiv (e : Isometry L M) : L.norm.IsometryEquiv M.norm where
  toLinearEquiv := e
  map_app' x := e.toIsometryEquiv.map_app x x

/-- The linear equivalence underlying the norm isometry is the original ambient equivalence. -/
@[simp]
theorem normIsometryEquiv_toLinearEquiv (e : Isometry L M) :
    e.normIsometryEquiv.toLinearEquiv = (e : V ≃ₗ[ℚ] W) :=
  (rfl)

/-- An integral-lattice isometry preserves the rational norm. -/
@[simp]
theorem norm_apply (e : Isometry L M) (x : V) : M.norm (e x) = L.norm x :=
  e.normIsometryEquiv.map_app x

/-- The carrier equivalence of an integral-lattice isometry preserves the integral norm. -/
@[simp]
theorem integralNorm_carrierEquiv (e : Isometry L M) (x : L) :
    M.integralNorm (e.carrierEquiv x) = L.integralNorm x := by
  rw [M.integralNorm_apply, L.integralNorm_apply, e.carrierEquiv_map_integralForm]

end Isometry

/-- The integral norm recovers the rational norm after coercion to `ℚ`. -/
@[simp]
theorem integralNorm_cast (L : IntegralLattice V) (x : L) :
    (L.integralNorm x : ℚ) = L.norm x := by
  simpa only [integralNorm_apply, norm_apply] using L.integralForm_cast x x

/-- The rational norm of zero is zero. -/
@[simp]
theorem norm_zero (L : IntegralLattice V) : L.norm 0 = 0 :=
  L.norm.map_zero

/-- The rational norm is invariant under negation. -/
theorem norm_neg (L : IntegralLattice V) (x : V) : L.norm (-x) = L.norm x :=
  L.norm.map_neg x

/-- Scaling an ambient vector squares its rational norm. -/
@[simp]
theorem norm_smul (L : IntegralLattice V) (a : ℚ) (x : V) :
    L.norm (a • x) = a ^ 2 * L.norm x := by
  rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]

/-- Polarization of the norm using symmetry of the lattice form. -/
theorem norm_add (L : IntegralLattice V) (x y : V) :
    L.norm (x + y) = L.norm x + L.norm y + 2 * L.form x y := by
  simp only [norm_apply]
  exact L.isSymm.apply_add_self x y

/-- The subtraction form of the norm polarization identity. -/
theorem norm_sub (L : IntegralLattice V) (x y : V) :
    L.norm (x - y) = L.norm x + L.norm y - 2 * L.form x y := by
  rw [sub_eq_add_neg, L.norm_add, L.norm_neg, map_neg, mul_neg, sub_eq_add_neg]

/-- The integral norm of zero is zero. -/
@[simp]
theorem integralNorm_zero (L : IntegralLattice V) : L.integralNorm 0 = 0 :=
  L.integralNorm.map_zero

/-- The integral norm is invariant under negation. -/
theorem integralNorm_neg (L : IntegralLattice V) (x : L) :
    L.integralNorm (-x) = L.integralNorm x :=
  L.integralNorm.map_neg x

/-- Scaling a lattice vector by an integer scales its integral norm by the square. -/
@[simp]
theorem integralNorm_zsmul (L : IntegralLattice V) (a : ℤ) (x : L) :
    L.integralNorm (a • x) = a ^ 2 * L.integralNorm x := by
  rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]

/-- Integral polarization of the norm. -/
theorem integralNorm_add (L : IntegralLattice V) (x y : L) :
    L.integralNorm (x + y) =
      L.integralNorm x + L.integralNorm y + 2 * L.integralForm x y := by
  simp only [integralNorm_apply]
  exact L.isSymm_integralForm.apply_add_self x y

/-- The norm modulo two, as an additive character of the carrier. -/
noncomputable def normParity (L : IntegralLattice V) : L →+ ZMod 2 where
  toFun x := (L.integralNorm x : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    rw [L.integralNorm_add]
    push_cast
    simp only [show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]

/-- The norm parity character evaluates to the norm modulo two. -/
@[simp]
theorem normParity_apply (L : IntegralLattice V) (x : L) :
    L.normParity x = (L.integralNorm x : ZMod 2) :=
  (rfl)

/-- Integral polarization for a difference. -/
theorem integralNorm_sub (L : IntegralLattice V) (x y : L) :
    L.integralNorm (x - y) =
      L.integralNorm x + L.integralNorm y - 2 * L.integralForm x y := by
  rw [sub_eq_add_neg, L.integralNorm_add, L.integralNorm_neg, map_neg, mul_neg, sub_eq_add_neg]

/-! ## Vectors of prescribed norm -/

/-- The lattice vectors having the prescribed rational norm. -/
def vectorsOfNorm (L : IntegralLattice V) (n : ℚ) : Set L := {x | L.norm x = n}

/-- Membership condition for `vectorsOfNorm`. -/
@[simp]
theorem mem_vectorsOfNorm {L : IntegralLattice V} {n : ℚ} {x : L} :
    x ∈ L.vectorsOfNorm n ↔ L.norm x = n := Iff.rfl

/-- Membership in `vectorsOfNorm (n : ℚ)` for an integer `n` is equivalent to having integral norm
equal to `n`.  This remains an explicit rewrite lemma because `mem_vectorsOfNorm` already
simplifies its left-hand side, so tagging both lemmas would violate `simpNF`. -/
theorem mem_vectorsOfNorm_intCast (L : IntegralLattice V) {n : ℤ} {x : L} :
    x ∈ L.vectorsOfNorm (n : ℚ) ↔ L.integralNorm x = n := by
  rw [mem_vectorsOfNorm, ← L.integralNorm_cast x]
  exact Int.cast_inj

/-- Membership in `vectorsOfNorm (n : ℚ)` for a natural number `n` is equivalent to having integral
norm equal to `n`. -/
theorem mem_vectorsOfNorm_natCast (L : IntegralLattice V) {n : ℕ} {x : L} :
    x ∈ L.vectorsOfNorm (n : ℚ) ↔ L.integralNorm x = n := by
  rw [← Int.cast_natCast, L.mem_vectorsOfNorm_intCast]

/-- The zero vector in an integral lattice has norm zero. -/
theorem zero_mem_vectorsOfNorm (L : IntegralLattice V) : (0 : L) ∈ L.vectorsOfNorm 0 := by
  simp

/-- A lattice vector has norm `n` if and only if its negation does. -/
theorem neg_mem_vectorsOfNorm_iff {L : IntegralLattice V} {n : ℚ} (x : L) :
    -x ∈ L.vectorsOfNorm n ↔ x ∈ L.vectorsOfNorm n := by
  simp [mem_vectorsOfNorm]

-- This membership transport is not registered with `simp`: `mem_vectorsOfNorm`,
-- `coe_carrierEquiv_apply`, and `Isometry.norm_apply` already prove it, so tagging it fails the
-- `simpNF` linter.

/-- A carrier vector belongs to a prescribed norm set if and only if its image under an isometry
does. -/
theorem Isometry.carrierEquiv_mem_vectorsOfNorm_iff {L : IntegralLattice V}
    {M : IntegralLattice W} (e : Isometry L M) (x : L) (n : ℚ) :
    e.carrierEquiv x ∈ M.vectorsOfNorm n ↔ x ∈ L.vectorsOfNorm n := by
  simp only [mem_vectorsOfNorm, e.coe_carrierEquiv_apply, e.norm_apply]

/-- If a rational number is not an integer, no lattice vector has that norm. -/
theorem vectorsOfNorm_eq_empty_of_forall_ne_intCast (L : IntegralLattice V) {n : ℚ}
    (hn : ∀ z : ℤ, n ≠ z) : L.vectorsOfNorm n = ∅ := by
  ext x
  simp only [mem_vectorsOfNorm, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hn (L.integralNorm x) (hx.symm.trans (L.integralNorm_cast x).symm)

/-- **A nondegenerate lattice in a nonzero space has a vector of nonzero norm.** -/
theorem exists_integralNorm_ne_zero (L : IntegralLattice V) [L.IsNondegenerate] [Nontrivial V] :
    ∃ x : L, L.integralNorm x ≠ 0 := by
  by_contra! h
  -- Otherwise the form vanishes on the lattice by polarization, hence on its rational span.
  have hnorm (x : L) : L.norm x = 0 := by
    rw [← integralNorm_cast, h x, Int.cast_zero]
  have hform (x y : L) : L.form x y = 0 := by
    have hxy := L.norm_add x y
    rw [← Submodule.coe_add, hnorm, hnorm, hnorm] at hxy
    linarith
  have hzero : L.form = 0 := LinearMap.BilinForm.ext_basis L.rationalBasis fun i j ↦ by
    rw [rationalBasis_apply, rationalBasis_apply, hform, LinearMap.zero_apply,
      LinearMap.zero_apply]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (L.form_nondegenerate.1 v fun w ↦ by rw [hzero, LinearMap.zero_apply,
    LinearMap.zero_apply])

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.BilinearForm.PosSemidef -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Positive-semidefinite bilinear forms

This file records a pointwise characterization of positive semidefiniteness for symmetric
bilinear forms. It converts `IsPosSemidef` into diagonal nonnegativity, the form consumed by
quadratic-form signature criteria and other pointwise positivity arguments. Over an ordered ring,
it also bounds the value of a positive-semidefinite form on a sum of `k` vectors by `k` times the
sum of their values, the inequality `‖x₁ + ⋯ + xₖ‖² ≤ k (‖x₁‖² + ⋯ + ‖xₖ‖²)` of inner product
spaces.

## Main results

* `LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg`: a symmetric bilinear form is
  positive-semidefinite exactly when its diagonal values are nonnegative.
* `LinearMap.BilinForm.IsPosSemidef.apply_sum_sum_le_card_mul_sum`: the value of a
  positive-semidefinite form on a sum of vectors is at most the number of summands times the sum
  of their values.
-/



namespace LinearMap.BilinForm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [LE R]

/-- A symmetric bilinear form is positive-semidefinite if and only if its values on all vectors
are nonnegative. -/
@[grind =]
theorem isPosSemidef_iff_forall_nonneg (B : LinearMap.BilinForm R M) (hB : B.IsSymm) :
    B.IsPosSemidef ↔ ∀ x, 0 ≤ B x x := by
  rw [LinearMap.BilinForm.isPosSemidef_def, LinearMap.BilinForm.isNonneg_def]
  simp only [hB, true_and]

section OrderedRing

variable {R M ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M]

/-- A positive-semidefinite bilinear form satisfies
`B (x₁ + ⋯ + xₖ) (x₁ + ⋯ + xₖ) ≤ k * (B x₁ x₁ + ⋯ + B xₖ xₖ)`. -/
theorem IsPosSemidef.apply_sum_sum_le_card_mul_sum {B : LinearMap.BilinForm R M}
    (hB : B.IsPosSemidef) (s : Finset ι) (x : ι → M) :
    B (∑ i ∈ s, x i) (∑ i ∈ s, x i) ≤ s.card * ∑ i ∈ s, B (x i) (x i) := by
  -- Each cross term satisfies `2 B(x, y) ≤ B(x, x) + B(y, y)`, since `B(x - y, x - y) ≥ 0`.
  have hpair (i j : ι) : 2 * B (x i) (x j) ≤ B (x i) (x i) + B (x j) (x j) := by
    have h := hB.isNonneg.nonneg (x i - x j)
    simp only [map_sub, LinearMap.sub_apply, hB.isSymm.eq (x j) (x i)] at h
    linarith
  have hsum : 2 * B (∑ i ∈ s, x i) (∑ i ∈ s, x i) ≤
      2 * (s.card * ∑ i ∈ s, B (x i) (x i)) := by
    simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum]
    calc ∑ j ∈ s, ∑ i ∈ s, 2 * B (x i) (x j)
        ≤ ∑ j ∈ s, ∑ i ∈ s, (B (x i) (x i) + B (x j) (x j)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hpair i j
      _ = ∑ i ∈ s, 2 * (s.card * B (x i) (x i)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
  exact le_of_mul_le_mul_left hsum two_pos

end OrderedRing

end LinearMap.BilinForm
end

/- Source module: TauCeti.LinearAlgebra.QuadraticForm.PosDef -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/








/-!
# Positive definite quadratic maps

Multiplication by a positive scalar preserves and reflects positive-definiteness when the scalar
action preserves and reflects strict inequalities on values.

A positive definite quadratic form on a finitely generated free `ℤ`-module takes each of its values
only finitely often: the sets `{x | q x ≤ n}` and `{x | q x = n}` are finite. This is the
finiteness that makes "the vectors of norm `n`" of a positive definite lattice a finite list, and
the one that turns an orbit lying in a level set into a periodic orbit.

## Main results

* `QuadraticMap.posDef_smul_iff_of_pos`: a quadratic map is positive definite if and only if
  its multiple by a positive scalar is positive definite.
* `QuadraticMap.PosDef.finite_setOf_apply_le`: a positive definite quadratic form on a
  finitely generated free `ℤ`-module has only finitely many vectors of value at most `n`.
* `QuadraticMap.PosDef.finite_setOf_apply_eq`: consequently only finitely many vectors of
  value exactly `n`.

The finiteness results live in the root `QuadraticMap.PosDef` namespace so that they are
available by dot notation on a `QuadraticForm.PosDef` hypothesis.

## Implementation notes

The finiteness argument stays inside `ℤ`; no rational or real coefficients, no compactness, and no
diagonalization enter. Write `B` for the polar form, which is symmetric with `B x x = 2 * q x`,
hence nonnegative, and let `b` be a basis. The coordinates of `x` in the dual-like map
`T x = fun i ↦ B x (b i)` are bounded by Cauchy-Schwarz for a positive semidefinite symmetric form
(`LinearMap.BilinForm.apply_sq_le_of_symm`), since `(B x (b i)) ^ 2 ≤ B x x * B (b i) (b i)` and
the right-hand side is bounded once `q x` is. The map `T` is injective: a vector it kills is
orthogonal to a basis, hence to itself, hence isotropic, hence zero. So the set in question is the
preimage under an injective map of a box of integer vectors.

Note that `T` is *not* claimed to be surjective, and need not be: the polar form of a positive
definite integral quadratic form is generally not unimodular. Injectivity is all the argument
uses.
-/



namespace QuadraticMap

variable {R M N : Type*} [CommSemiring R] [Preorder R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [PartialOrder N] [Module R N]
  [PosSMulStrictMono R N] [PosSMulReflectLT R N]

/-- Multiplication by a positive scalar preserves and reflects positive-definiteness when the
scalar action preserves and reflects strict inequalities on values. -/
@[simp]
theorem posDef_smul_iff_of_pos (Q : QuadraticMap R M N) {a : R} (ha : 0 < a) :
    (a • Q).PosDef ↔ Q.PosDef :=
  forall₂_congr fun _ _ ↦ smul_pos_iff_of_pos_left ha

end QuadraticMap

namespace TauCeti

/-- Over `ℤ` a bound on the square is a bound on the absolute value: a nonzero integer is at most
its own square in absolute value. -/
private theorem abs_le_of_sq_le {y c : ℤ} (h : y ^ 2 ≤ c) : |y| ≤ c := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using h
  · have h1 : 1 ≤ |y| := by
      rcases hy.lt_or_gt with h' | h'
      · rw [abs_of_neg h']; omega
      · rw [abs_of_pos h']; omega
    calc |y| ≤ |y| * |y| := le_mul_of_one_le_left (abs_nonneg y) h1
      _ = y ^ 2 := by rw [← sq, sq_abs]
      _ ≤ c := h

end TauCeti

namespace QuadraticMap.PosDef

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **A positive definite integral quadratic form has finitely many vectors of bounded value.**
For a positive definite quadratic form `q` on a finitely generated free `ℤ`-module and any integer
`n`, only finitely many vectors satisfy `q x ≤ n`. -/
theorem finite_setOf_apply_le {q : QuadraticForm ℤ M} (hq : q.PosDef) (n : ℤ) :
    {x : M | q x ≤ n}.Finite := by
  classical
  set b := Module.Free.chooseBasis ℤ M
  set B : LinearMap.BilinForm ℤ M := q.polarBilin with hBdef
  have hBself : ∀ x : M, B x x = 2 * q x := fun x ↦ by
    rw [hBdef, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul]
    ring
  have hBnonneg : ∀ x : M, 0 ≤ B x x := fun x ↦ by
    rw [hBself]
    exact mul_nonneg (by norm_num) (hq.nonneg x)
  have hsymm : LinearMap.IsSymm B :=
    LinearMap.BilinForm.isSymm_iff.mp <| LinearMap.BilinForm.isSymm_def.mpr fun x y ↦ by
      rw [hBdef, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_comm]
  -- Pairing against the basis is injective, because the polar form detects isotropy.
  set T : M →ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ M → ℤ) :=
    LinearMap.pi fun i ↦ B.flip (b i)
  have hTapply : ∀ (x : M) (i : Module.Free.ChooseBasisIndex ℤ M), T x i = B x (b i) :=
    fun x i ↦ by simp only [T, LinearMap.pi_apply, LinearMap.BilinForm.flip_apply]
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx ↦ ?_
    have hzero : B x = 0 := b.ext fun i ↦ by
      simpa [hTapply] using congrFun hx i
    refine hq.anisotropic x ?_
    have : B x x = 0 := by rw [hzero, LinearMap.zero_apply]
    rw [hBself] at this
    omega
  -- Cauchy-Schwarz bounds each coordinate of `T x` in terms of `n` alone.
  set C : Module.Free.ChooseBasisIndex ℤ M → ℤ := fun i ↦ 2 * n * (2 * q (b i))
  refine Set.Finite.subset
    (Set.Finite.preimage hTinj.injOn (Set.Finite.pi' fun i ↦ Set.finite_Icc (-(C i)) (C i)))
    fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
  intro i
  have hcs : (T x i) ^ 2 ≤ B x x * B (b i) (b i) := by
    rw [hTapply]
    exact B.apply_sq_le_of_symm hBnonneg hsymm x (b i)
  have hle : B x x * B (b i) (b i) ≤ C i := by
    have h2 : (0 : ℤ) ≤ 2 * q (b i) := by
      have := hq.nonneg (b i); omega
    calc B x x * B (b i) (b i) = 2 * q x * (2 * q (b i)) := by rw [hBself, hBself]
      _ ≤ 2 * n * (2 * q (b i)) := by
          exact mul_le_mul_of_nonneg_right (by omega) h2
      _ = C i := rfl
  exact abs_le.mp (TauCeti.abs_le_of_sq_le (hcs.trans hle))

/-- **A positive definite integral quadratic form takes each value finitely often.** For a
positive definite quadratic form `q` on a finitely generated free `ℤ`-module, only finitely many
vectors satisfy `q x = n`; for a positive definite lattice this is the finiteness of the set of
vectors of a given norm. -/
theorem finite_setOf_apply_eq {q : QuadraticForm ℤ M} (hq : q.PosDef) (n : ℤ) :
    {x : M | q x = n}.Finite :=
  (finite_setOf_apply_le hq n).subset fun _ hx ↦ le_of_eq hx

end QuadraticMap.PosDef
end

/- Source module: TauCeti.LinearAlgebra.Submodule.Prod -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Products of submodules

Products of submodules preserve indexed suprema and independence of families of submodules, and
the two coordinate copies `Submodule.fst` and `Submodule.snd` of the factors of a product module
are cut out by the vanishing of the other coordinate and are complementary.

## Main declarations

* `TauCeti.iSup_prod_submodule`: products commute with indexed suprema.
* `TauCeti.iSupIndep.prod`: products of independent families are independent.
* `Submodule.mem_fst_iff`, `Submodule.mem_snd_iff`: membership in the coordinate copies of the
  factors.
* `Submodule.isCompl_fst_snd`: the coordinate copies of the two factors are complementary.
-/



namespace Submodule

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- A vector of a product module lies in the copy of the first factor exactly when its second
coordinate vanishes. -/
@[simp]
theorem mem_fst_iff {x : M × N} : x ∈ Submodule.fst R M N ↔ x.2 = 0 :=
  mem_comap.trans (mem_bot R)

/-- A vector of a product module lies in the copy of the second factor exactly when its first
coordinate vanishes. -/
@[simp]
theorem mem_snd_iff {x : M × N} : x ∈ Submodule.snd R M N ↔ x.1 = 0 :=
  mem_comap.trans (mem_bot R)

variable (R M N)

/-- The copies of the two factors of a product module are complementary submodules. -/
theorem isCompl_fst_snd : IsCompl (Submodule.fst R M N) (Submodule.snd R M N) :=
  .of_eq (fst_inf_snd R M N) (fst_sup_snd R M N)

end Submodule

namespace TauCeti

/-- Taking products of submodules commutes with indexed suprema, including the empty one. -/
@[simp]
theorem iSup_prod_submodule {R M N : Type*} {ι : Sort*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (P : ι → Submodule R M) (Q : ι → Submodule R N) :
    (⨆ i, (P i).prod (Q i)) = (⨆ i, P i).prod (⨆ i, Q i) := by
  simp only [LinearMap.prod_eq_sup_map, _root_.Submodule.map_iSup, iSup_sup_eq]

/-- Componentwise products of independent families of submodules are independent.

Use `TauCeti.iSupIndep.prod hP hQ`, or `hP.prod hQ` after `open TauCeti`. -/
theorem iSupIndep.prod {R M N : Type*} {ι : Sort*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {P : ι → Submodule R M} {Q : ι → Submodule R N}
    (hP : iSupIndep P) (hQ : iSupIndep Q) : iSupIndep (fun i ↦ (P i).prod (Q i)) := by
  intro i
  simp only [iSup_prod_submodule, disjoint_iff, _root_.Submodule.prod_inf_prod,
    (hP i).eq_bot, (hQ i).eq_bot, _root_.Submodule.prod_bot]

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.QuadraticForm.Signature -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/









/-!
# Definiteness and the signature of a quadratic form

This file characterizes positive and negative semidefiniteness by the vanishing of the
opposite index of inertia. It also characterizes positive-definiteness by the negative
index and the radical. These are convenient consequences of Sylvester's law of inertia which
complement Mathlib's definitions of `QuadraticMap.PosDef`, `sigPos`, and `sigNeg`.

It also proves that restriction to a subspace cannot increase either index of inertia, that
quotienting a quadratic form by its radical preserves both indices, and that multiplication by a
positive scalar preserves both indices while multiplication by a negative scalar exchanges them.
Finally, both indices are additive under orthogonal products.

## Main results

* `QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero`: nonnegativity is characterized by
  vanishing negative index of inertia.
* `QuadraticForm.forall_nonpos_iff_sigPos_eq_zero`: nonpositivity is characterized by
  vanishing positive index of inertia.
* `QuadraticForm.sigPos_restrict_le`: restriction to a subspace cannot increase the
  positive index of inertia.
* `QuadraticForm.sigNeg_restrict_le`: restriction to a subspace cannot increase the
  negative index of inertia.
* `QuadraticForm.sigPos_smul_of_pos` and `QuadraticForm.sigNeg_smul_of_pos`: positive scaling
  preserves both indices.
* `QuadraticForm.sigPos_smul_of_neg` and `QuadraticForm.sigNeg_smul_of_neg`: negative scaling
  exchanges the two indices.
* `QuadraticForm.sigPos_lift_radical`: quotienting by the radical preserves the positive
  index of inertia.
* `QuadraticForm.sigNeg_lift_radical`: quotienting by the radical preserves the negative
  index of inertia.
* `QuadraticForm.sigPos_prod` and `QuadraticForm.sigNeg_prod`: the indices of
  inertia are additive under orthogonal products.
* `QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot`: positive-definiteness
  is characterized by vanishing negative index and trivial radical.
* `QuadraticForm.sigPos_add_sigNeg_of_nondegenerate`: the two indices of inertia of a
  nondegenerate quadratic form add up to the dimension.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/



open Finset QuadraticMap

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- Multiplication by a positive scalar preserves the positive index of inertia. -/
@[simp]
theorem sigPos_smul_of_pos (Q : _root_.QuadraticForm K M) {a : K} (ha : 0 < a) :
    sigPos (a • Q) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨U, hUrank, hU⟩ := exists_finrank_eq_sigPos_and_posDef (a • Q)
    rw [← hUrank]
    apply le_sigPos_of_posDef
    exact (QuadraticMap.posDef_smul_iff_of_pos (Q.restrict U) ha).mp hU
  · obtain ⟨U, hUrank, hU⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hUrank]
    apply le_sigPos_of_posDef
    exact (QuadraticMap.posDef_smul_iff_of_pos (Q.restrict U) ha).mpr hU

/-- Multiplication by a positive scalar preserves the negative index of inertia. -/
@[simp]
theorem sigNeg_smul_of_pos (Q : _root_.QuadraticForm K M) {a : K} (ha : 0 < a) :
    sigNeg (a • Q) = sigNeg Q := by
  calc
    sigNeg (a • Q) = sigPos (-(a • Q)) := (sigPos_neg (Q := a • Q)).symm
    _ = sigPos (a • (-Q)) := by rw [smul_neg]
    _ = sigPos (-Q) := sigPos_smul_of_pos (-Q) ha
    _ = sigNeg Q := sigPos_neg

/-- Multiplication by a negative scalar exchanges the positive and negative indices of inertia. -/
@[simp]
theorem sigPos_smul_of_neg (Q : _root_.QuadraticForm K M) {a : K} (ha : a < 0) :
    sigPos (a • Q) = sigNeg Q := by
  have hpos : 0 < -a := neg_pos.mpr ha
  have hform : a • Q = (-a) • (-Q) := by simp
  rw [hform, sigPos_smul_of_pos (-Q) hpos, sigPos_neg]

/-- Multiplication by a negative scalar exchanges the negative and positive indices of inertia. -/
@[simp]
theorem sigNeg_smul_of_neg (Q : _root_.QuadraticForm K M) {a : K} (ha : a < 0) :
    sigNeg (a • Q) = sigPos Q := by
  have hpos : 0 < -a := neg_pos.mpr ha
  calc
    sigNeg (a • Q) = sigPos (-(a • Q)) := (sigPos_neg (Q := a • Q)).symm
    _ = sigPos ((-a) • Q) := congrArg sigPos (neg_smul a Q).symm
    _ = sigPos Q := sigPos_smul_of_pos Q hpos

/-- A quadratic form is nonnegative exactly when its negative index of inertia vanishes. -/
theorem forall_nonneg_iff_sigNeg_eq_zero (Q : _root_.QuadraticForm K M) :
    (∀ x, 0 ≤ Q x) ↔ sigNeg Q = 0 := by
  constructor
  · intro hQ
    have h := sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := ⊤) (fun x _ ↦ by
      simp only [neg_apply]
      exact neg_nonpos.mpr (hQ x))
    rw [sigPos_neg, finrank_top] at h
    omega
  · intro hsig x
    by_contra hlt
    have hQx : 0 < -Q x := neg_pos.mpr (not_le.mp hlt)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, neg_zero] at hQx
      exact lt_irrefl 0 hQx
    have hpos : ((-Q).restrict (Submodule.span K {x})).PosDef := by
      rintro ⟨v, hv⟩ hv0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hv0 (by simp)
      rw [restrict_apply, neg_apply, Q.map_smul, smul_eq_mul]
      have : -(c * c * Q x) = (c * c) * -Q x := by ring
      rw [this]
      exact mul_pos (mul_self_pos.mpr hc0) hQx
    have hrank : Module.finrank K (Submodule.span K {x}) = 1 := finrank_span_singleton hx0
    have hle := le_sigNeg_of_negDef (Q := Q) hpos
    rw [hrank, hsig] at hle
    omega

/-- A quadratic form is nonpositive exactly when its positive index of inertia vanishes. -/
theorem forall_nonpos_iff_sigPos_eq_zero (Q : _root_.QuadraticForm K M) :
    (∀ x, Q x ≤ 0) ↔ sigPos Q = 0 := by
  simpa only [neg_apply, neg_nonneg, sigNeg_neg] using forall_nonneg_iff_sigNeg_eq_zero (-Q)

omit [IsStrictOrderedRing K] in
/-- Restricting a quadratic form to a subspace cannot increase its positive index. -/
theorem sigPos_restrict_le (Q : _root_.QuadraticForm K M) (W : Subspace K M) :
    sigPos (Q.restrict W) ≤ sigPos Q := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict W)
  rw [← hUrank, ← Submodule.finrank_map_subtype_eq W U]
  apply le_sigPos_of_posDef (V := U.map W.subtype)
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ hx0
  rw [restrict_apply]
  exact hUpos ⟨x, hx⟩ (by simpa using hx0)

omit [IsStrictOrderedRing K] in
/-- Restricting a quadratic form to a subspace cannot increase its negative index. -/
theorem sigNeg_restrict_le (Q : _root_.QuadraticForm K M) (W : Subspace K M) :
    sigNeg (Q.restrict W) ≤ sigNeg Q := by
  have hneg : (-Q).restrict W = -(Q.restrict W) := by
    ext x
    simp only [QuadraticMap.restrict_apply, neg_apply]
  simpa only [hneg, sigPos_neg] using sigPos_restrict_le (-Q) W

section Prod

variable {M' : Type*} [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']

/-- The sum of the positive indices of two quadratic forms is a lower bound for the positive
index of their orthogonal product. -/
private theorem add_sigPos_le_sigPos_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigPos Q + sigPos Q' ≤ sigPos (Q.prod Q') := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨W, hWrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q'
  have hprod : ((Q.prod Q').restrict (U.prod W)).PosDef := by
    rintro ⟨⟨u, w⟩, hu, hw⟩ hp
    simpa only [QuadraticMap.restrict_apply, QuadraticMap.prod_apply] using
      (hUpos.prod hWpos) (⟨u, hu⟩, ⟨w, hw⟩)
        (by simpa only [ne_eq, Subtype.ext_iff, Prod.mk_eq_zero, Submodule.coe_zero] using hp)
  calc
    sigPos Q + sigPos Q' = Module.finrank K U + Module.finrank K W := by
      rw [hUrank, hWrank]
    _ = Module.finrank K (U × W) := Module.finrank_prod.symm
    _ = Module.finrank K (U.prod W) := LinearEquiv.finrank_eq (Submodule.prodEquiv U W).symm
    _ ≤ sigPos (Q.prod Q') := le_sigPos_of_posDef (Q := Q.prod Q') hprod

/-- The sum of the negative indices of two quadratic forms is a lower bound for the negative
index of their orthogonal product. -/
private theorem add_sigNeg_le_sigNeg_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigNeg Q + sigNeg Q' ≤ sigNeg (Q.prod Q') := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  simpa only [← sigPos_neg, hneg] using add_sigPos_le_sigPos_prod (-Q) (-Q')

/-- The positive index of inertia is additive under orthogonal products. -/
@[simp]
theorem sigPos_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigPos (Q.prod Q') = sigPos Q + sigPos Q' := by
  have hpos := add_sigPos_le_sigPos_prod Q Q'
  have hneg := add_sigNeg_le_sigNeg_prod Q Q'
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.prod Q')
  have hsumQ := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hsumQ' := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q')
  have hrad : Module.finrank K (Q.prod Q').radical =
      Module.finrank K Q.radical + Module.finrank K Q'.radical := by
    let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.radical_prod, ← LinearEquiv.finrank_eq
      (Submodule.prodEquiv Q.radical Q'.radical).symm,
      Module.finrank_prod]
  rw [hrad, Module.finrank_prod] at hsum
  omega

/-- The negative index of inertia is additive under orthogonal products. -/
@[simp]
theorem sigNeg_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  rw [← sigPos_neg, ← hneg, sigPos_prod, sigPos_neg, sigPos_neg]

end Prod

end QuadraticForm

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M]

/-- Quotienting a quadratic form by its radical preserves its positive index of inertia. -/
theorem sigPos_lift_radical (Q : _root_.QuadraticForm K M) :
    sigPos (Q.lift Q.radical le_rfl) = sigPos Q := by
  rw [QuadraticMap.Equivalent.sigPos_eq ⟨(IsometryEquiv.prodRadicalLift Q).symm⟩, sigPos_prod,
    (forall_nonpos_iff_sigPos_eq_zero (0 : _root_.QuadraticForm K Q.radical)).mp fun _ => le_rfl,
    zero_add]

/-- Lifting by a subspace known to be the radical preserves the positive index of inertia. -/
theorem sigPos_lift_of_eq_radical (Q : _root_.QuadraticForm K M) (N : Subspace K M)
    (hN : N = Q.radical) : sigPos (Q.lift N hN.le) = sigPos Q := by
  subst N
  simpa using sigPos_lift_radical Q

/-- Quotienting a quadratic form by its radical preserves its negative index of inertia. -/
theorem sigNeg_lift_radical (Q : _root_.QuadraticForm K M) :
    sigNeg (Q.lift Q.radical le_rfl) = sigNeg Q := by
  have hlift : (-Q).lift Q.radical (radical_neg Q).symm.le =
      -(Q.lift Q.radical le_rfl) := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [QuadraticMap.lift_mk, neg_apply]
  rw [← sigPos_neg, ← hlift,
    sigPos_lift_of_eq_radical (-Q) Q.radical (radical_neg Q).symm,
    sigPos_neg]

/-- Lifting by a subspace known to be the radical preserves the negative index of inertia. -/
theorem sigNeg_lift_of_eq_radical (Q : _root_.QuadraticForm K M) (N : Subspace K M)
    (hN : N = Q.radical) : sigNeg (Q.lift N hN.le) = sigNeg Q := by
  subst N
  simpa using sigNeg_lift_radical Q

/-- A quadratic form is positive-definite exactly when its negative index vanishes and its
radical is trivial. -/
@[grind =]
theorem posDef_iff_sigNeg_eq_zero_and_radical_eq_bot (Q : _root_.QuadraticForm K M) :
    Q.PosDef ↔ sigNeg Q = 0 ∧ Q.radical = ⊥ := by
  constructor
  · intro hQ
    refine ⟨(forall_nonneg_iff_sigNeg_eq_zero Q).mp hQ.nonneg, ?_⟩
    exact QuadraticMap.Anisotropic.radical_eq_bot hQ.anisotropic
  · rintro ⟨hneg, hrad⟩
    obtain ⟨W, hWrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have hsig := sigPos_add_sigNeg_add_radical (Q := Q)
    rw [hneg, hrad] at hsig
    have hsig' : sigPos Q = Module.finrank K M := by
      simpa only [add_zero, finrank_bot] using hsig
    have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (hWrank.trans hsig')
    intro x hx
    have hxW : x ∈ W := hWtop.symm ▸ Submodule.mem_top
    exact hWpos ⟨x, hxW⟩ (by simpa only [ne_eq, Submodule.mk_eq_zero])

/-- The positive and negative indices of inertia of a nondegenerate quadratic form add up to the
dimension of the space. -/
theorem sigPos_add_sigNeg_of_nondegenerate (Q : _root_.QuadraticForm K M) (hQ : Q.Nondegenerate) :
    sigPos Q + sigNeg Q = Module.finrank K M := by
  have hsig := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hQ.radical_eq_bot] at hsig
  simpa only [finrank_bot, add_zero] using hsig

end QuadraticForm

namespace LinearMap.BilinForm

open _root_.QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A symmetric bilinear form is positive-semidefinite if and only if the negative index of its
associated quadratic form vanishes. -/
@[grind =]
theorem isPosSemidef_iff_sigNeg_eq_zero (B : LinearMap.BilinForm K M) (hB : B.IsSymm) :
    B.IsPosSemidef ↔ _root_.sigNeg B.toQuadraticMap = 0 := by
  rw [isPosSemidef_iff_forall_nonneg B hB]
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
    QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero B.toQuadraticMap

/-- The quadratic form of a symmetric bilinear form is positive-definite if and only if the
bilinear form is positive-semidefinite and nondegenerate. -/
@[grind =]
theorem posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate (B : LinearMap.BilinForm K M)
    (hB : B.IsSymm) :
    B.toQuadraticMap.PosDef ↔ B.IsPosSemidef ∧ B.Nondegenerate := by
  have _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  rw [isPosSemidef_iff_sigNeg_eq_zero B hB,
    QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    _root_.LinearMap.BilinForm.radical_toQuadraticMap B hB]

/-- The quadratic form of a symmetric bilinear form is positive-definite if and only if the
kernel of the bilinear form and the negative index of the quadratic form both vanish. -/
@[grind =]
theorem posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    (B : LinearMap.BilinForm K M) (hB : B.IsSymm) :
    B.toQuadraticMap.PosDef ↔ Module.finrank K B.ker = 0 ∧ _root_.sigNeg B.toQuadraticMap = 0 := by
  rw [posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate B hB,
    isPosSemidef_iff_sigNeg_eq_zero B hB,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    Submodule.finrank_eq_zero, and_comm]

end LinearMap.BilinForm
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.Signature -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/








/-!
# Signature and definiteness of integral lattices

This file defines the radical and signature `(n₊, n₀, n₋)` of an integral symmetric lattice and
the standard definiteness predicates. The indices of inertia are Mathlib's `sigPos`
and `sigNeg`; the null index is the dimension of the kernel of the bilinear form.

Positive- and negative-semidefiniteness are expressed using Mathlib's bilinear-form predicates.
The characteristic theorems relate every predicate both to the signature and to the usual
elementwise inequalities. In particular, an indefinite lattice has vectors of both signs, and a
degenerate lattice has a nonzero vector in its radical. The final section proves that an
integral-lattice isometry transports the radical and preserves all three inertia indices and every
definiteness predicate.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
* `TauCetiRoadmap/IntegralLattices/README.md`, Layer 1.

## Main definitions

* `TauCeti.IntegralLattice.radical`: the kernel of the rational bilinear form.
* `TauCeti.IntegralLattice.signature`: the positive, null, and negative indices.
* `TauCeti.IntegralLattice.IsPosSemidef` and related definiteness predicates.
* `TauCeti.IntegralLattice.isPosDef_ofGramMatrix_iff`: a lattice presented by a Gram matrix is
  positive definite exactly when the matrix is, read over `ℚ`.
* `TauCeti.IntegralLattice.Isometry.map_radical` and the `Isometry.sigPos_eq`, `sigNull_eq`, and
  `sigNeg_eq` theorems: isometry invariance of the signature.
-/



namespace TauCeti

open QuadraticMap

universe u v

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

/-- The radical of an integral lattice is the kernel of its rational bilinear form. -/
def radical : Submodule ℚ V := L.form.ker

/-- A vector lies in the radical of an integral lattice if and only if it annihilates all
vectors under the rational bilinear form. -/
@[simp]
theorem mem_radical_iff (x : V) : x ∈ L.radical ↔ ∀ y : V, L.form x y = 0 := by
  simp only [radical, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]

/-- The radical of the quadratic form associated to a lattice is its bilinear radical. -/
@[simp]
theorem radical_toQuadraticMap : L.form.toQuadraticMap.radical = L.radical :=
  LinearMap.BilinForm.radical_toQuadraticMap L.form L.isSymm

/-- The positive index of inertia of an integral lattice. -/
noncomputable abbrev sigPos : ℕ := _root_.sigPos L.form.toQuadraticMap

/-- The dimension of the radical of an integral lattice. -/
noncomputable abbrev sigNull : ℕ := Module.finrank ℚ L.radical

/-- The negative index of inertia of an integral lattice. -/
noncomputable abbrev sigNeg : ℕ := _root_.sigNeg L.form.toQuadraticMap

/-- The signature `(n₊, n₀, n₋)` of an integral lattice. -/
noncomputable abbrev signature : ℕ × ℕ × ℕ := (L.sigPos, L.sigNull, L.sigNeg)

/-- The positive, null, and negative indices exhaust the rank of the lattice. -/
theorem signature_sum_eq_finrank :
    L.sigPos + L.sigNull + L.sigNeg = Module.finrank ℚ V := by
  have := L.finiteDimensional
  have h := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := L.form.toQuadraticMap)
  rw [L.radical_toQuadraticMap] at h
  simpa only [sigPos, sigNull, sigNeg, add_comm, add_left_comm, add_assoc] using h

/-- An integral lattice is positive-definite when its quadratic form is positive on every nonzero
vector. -/
abbrev IsPosDef : Prop := L.form.toQuadraticMap.PosDef

/-- An integral lattice is positive-semidefinite when its symmetric bilinear form is nonnegative. -/
abbrev IsPosSemidef : Prop := L.form.IsPosSemidef

/-- An integral lattice is negative-definite when the negative of its quadratic form is
positive-definite. -/
abbrev IsNegDef : Prop := (-L.form.toQuadraticMap).PosDef

/-- An integral lattice is negative-semidefinite when the negative of its symmetric bilinear form
is positive-semidefinite. -/
abbrev IsNegSemidef : Prop := (-L.form).IsPosSemidef

/-- An integral lattice is degenerate when its radical is nontrivial. -/
def IsDegenerate : Prop := L.radical ≠ ⊥

/-- An integral lattice is indefinite when both its positive and negative indices are nonzero. -/
def IsIndefinite : Prop := 0 < L.sigPos ∧ 0 < L.sigNeg

/-- The radical of an integral lattice is trivial if and only if its null index vanishes. -/
theorem radical_eq_bot_iff_sigNull_eq_zero : L.radical = ⊥ ↔ L.sigNull = 0 := by
  have := L.finiteDimensional
  exact Submodule.finrank_eq_zero.symm

/-- Positive-definiteness has its usual elementwise characterization. -/
@[grind =]
theorem isPosDef_iff :
    L.IsPosDef ↔ ∀ x : V, x ≠ 0 → 0 < L.form x x := by
  simp only [IsPosDef, QuadraticMap.PosDef, LinearMap.BilinMap.toQuadraticMap_apply]

open Classical in
/-- **A lattice presented by a Gram matrix is positive definite exactly when the matrix is**,
read over `ℚ`. The form of `ofGramMatrix b G hG` is the bilinear form of `G` in the coordinates
of `b`, so this is Mathlib's comparison of a quadratic map with the matrix of its bilinear form
in a basis. -/
theorem isPosDef_ofGramMatrix_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ V)
    (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).IsPosDef ↔ (G.map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [IsPosDef,
    LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b _ (ofGramMatrix b G hG).isSymm,
    ofGramMatrix_form, LinearMap.BilinForm.toMatrix_toBilin]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]

/-- Positive-semidefiniteness has its usual elementwise characterization. -/
@[grind =]
theorem isPosSemidef_iff :
    L.IsPosSemidef ↔ ∀ x : V, 0 ≤ L.form x x :=
  LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg L.form L.isSymm

/-- Negative-definiteness has its usual elementwise characterization. -/
@[grind =]
theorem isNegDef_iff :
    L.IsNegDef ↔ ∀ x : V, x ≠ 0 → L.form x x < 0 := by
  simp only [IsNegDef, QuadraticMap.PosDef, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, neg_pos]

/-- Negative-semidefiniteness has its usual elementwise characterization. -/
@[grind =]
theorem isNegSemidef_iff :
    L.IsNegSemidef ↔ ∀ x : V, L.form x x ≤ 0 := by
  rw [IsNegSemidef, LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg (-L.form) L.isSymm.neg]
  simp only [LinearMap.neg_apply, neg_nonneg]

/-- Positive-semidefiniteness is equivalent to the vanishing of the negative index. -/
@[grind =]
theorem isPosSemidef_iff_sigNeg_eq_zero :
    L.IsPosSemidef ↔ L.sigNeg = 0 := by
  have := L.finiteDimensional
  exact LinearMap.BilinForm.isPosSemidef_iff_sigNeg_eq_zero L.form L.isSymm

/-- Negative-semidefiniteness is equivalent to the vanishing of the positive index. -/
@[grind =]
theorem isNegSemidef_iff_sigPos_eq_zero :
    L.IsNegSemidef ↔ L.sigPos = 0 := by
  have := L.finiteDimensional
  rw [IsNegSemidef,
    LinearMap.BilinForm.isPosSemidef_iff_sigNeg_eq_zero (-L.form) L.isSymm.neg]
  simp only [LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg, sigPos]

/-- Positive-definiteness is positive-semidefiniteness together with nondegeneracy. -/
@[grind =]
theorem isPosDef_iff_isPosSemidef_and_nondegenerate :
    L.IsPosDef ↔ L.IsPosSemidef ∧ L.form.Nondegenerate := by
  have := L.finiteDimensional
  exact LinearMap.BilinForm.posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate
    L.form L.isSymm

/-- A positive-definite lattice is positive-semidefinite. -/
theorem IsPosDef.isPosSemidef (hL : L.IsPosDef) : L.IsPosSemidef :=
  (L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).1

/-- Positive-definiteness is equivalent to zero null and negative indices. -/
@[grind =]
theorem isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero :
    L.IsPosDef ↔ L.sigNull = 0 ∧ L.sigNeg = 0 := by
  have := L.finiteDimensional
  exact LinearMap.BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    L.form L.isSymm

/-- Negative-definiteness is negative-semidefiniteness together with nondegeneracy. -/
@[grind =]
theorem isNegDef_iff_isNegSemidef_and_nondegenerate :
    L.IsNegDef ↔ L.IsNegSemidef ∧ L.form.Nondegenerate := by
  have := L.finiteDimensional
  rw [IsNegDef, IsNegSemidef, ← LinearMap.BilinMap.toQuadraticMap_neg]
  have h := LinearMap.BilinForm.posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate
    (-L.form) L.isSymm.neg
  rw [h, LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_neg]

/-- Negative-definiteness is equivalent to zero positive and null indices. -/
@[grind =]
theorem isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero :
    L.IsNegDef ↔ L.sigPos = 0 ∧ L.sigNull = 0 := by
  have := L.finiteDimensional
  have h := LinearMap.BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    (-L.form) L.isSymm.neg
  rw [LinearMap.ker_neg, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] at h
  rw [IsNegDef, h, and_comm, sigNull, radical]

/-- Degeneracy is equivalent to a positive null index. -/
@[grind =]
theorem isDegenerate_iff_sigNull_pos : L.IsDegenerate ↔ 0 < L.sigNull := by
  have := L.finiteDimensional
  simp only [IsDegenerate, ne_eq, L.radical_eq_bot_iff_sigNull_eq_zero]
  exact Nat.pos_iff_ne_zero.symm

/-- A lattice is degenerate exactly when its bilinear form is not nondegenerate. -/
@[grind =]
theorem isDegenerate_iff_not_nondegenerate : L.IsDegenerate ↔ ¬L.form.Nondegenerate := by
  have := L.finiteDimensional
  simp only [IsDegenerate, radical, LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]

/-- A lattice is degenerate exactly when its radical contains a nonzero vector. -/
@[grind =]
theorem isDegenerate_iff_exists_mem_radical_ne_zero :
    L.IsDegenerate ↔ ∃ x : V, x ∈ L.radical ∧ x ≠ 0 := by
  simp only [IsDegenerate]
  exact L.radical.ne_bot_iff

/-- Indefiniteness is equivalent to the failure of both semidefiniteness conditions. -/
@[grind =]
theorem isIndefinite_iff_not_semidef :
    L.IsIndefinite ↔ ¬L.IsPosSemidef ∧ ¬L.IsNegSemidef := by
  rw [IsIndefinite, L.isPosSemidef_iff_sigNeg_eq_zero,
    L.isNegSemidef_iff_sigPos_eq_zero]
  omega

/-- An indefinite lattice has, and is characterized by, vectors of both signs. -/
@[grind =]
theorem isIndefinite_iff_exists_pos_and_exists_neg :
    L.IsIndefinite ↔ (∃ x : V, 0 < L.form x x) ∧ (∃ x : V, L.form x x < 0) := by
  rw [L.isIndefinite_iff_not_semidef, L.isPosSemidef_iff,
    L.isNegSemidef_iff]
  simp only [not_forall, not_le]
  exact and_comm

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- An integral-lattice isometry maps the source radical onto the target radical. -/
@[simp]
theorem map_radical (e : Isometry L M) :
    L.radical.map (e : V ≃ₗ[ℚ] W).toLinearMap = M.radical := by
  rw [← L.radical_toQuadraticMap, ← M.radical_toQuadraticMap,
    ← L.norm_def, ← M.norm_def]
  simpa only [e.normIsometryEquiv_toLinearEquiv] using e.normIsometryEquiv.map_radical

/-- Isometric integral lattices have the same positive index. -/
theorem sigPos_eq (e : Isometry L M) : L.sigPos = M.sigPos := by
  have := L.finiteDimensional
  have := M.finiteDimensional
  rw [sigPos, sigPos, ← L.norm_def, ← M.norm_def]
  exact QuadraticMap.Equivalent.sigPos_eq ⟨e.normIsometryEquiv⟩

/-- Isometric integral lattices have the same null index. -/
theorem sigNull_eq (e : Isometry L M) : L.sigNull = M.sigNull := by
  have := L.finiteDimensional
  have := M.finiteDimensional
  rw [sigNull, sigNull, ← e.map_radical]
  exact (LinearEquiv.finrank_map_eq (e : V ≃ₗ[ℚ] W) L.radical).symm

/-- Isometric integral lattices have the same negative index. -/
theorem sigNeg_eq (e : Isometry L M) : L.sigNeg = M.sigNeg := by
  have := L.finiteDimensional
  have := M.finiteDimensional
  rw [sigNeg, sigNeg, ← L.norm_def, ← M.norm_def]
  exact QuadraticMap.Equivalent.sigNeg_eq ⟨e.normIsometryEquiv⟩

/-- Isometric integral lattices have the same signature. -/
theorem signature_eq (e : Isometry L M) : L.signature = M.signature := by
  rw [signature, signature, e.sigPos_eq, e.sigNull_eq, e.sigNeg_eq]

/-- Nondegeneracy of the ambient form is invariant under integral-lattice isometry. -/
theorem form_nondegenerate_iff (e : Isometry L M) :
    L.form.Nondegenerate ↔ M.form.Nondegenerate := by
  have := L.finiteDimensional
  have := M.finiteDimensional
  have hL : L.form.ker = L.radical :=
    (LinearMap.BilinForm.radical_toQuadraticMap L.form L.isSymm).symm.trans
      L.radical_toQuadraticMap
  have hM : M.form.ker = M.radical :=
    (LinearMap.BilinForm.radical_toQuadraticMap M.form M.isSymm).symm.trans
      M.radical_toQuadraticMap
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, hL, hM, ← e.map_radical]
  exact Submodule.map_eq_bot_iff.symm

/-- The nondegeneracy mixin is invariant under integral-lattice isometry. -/
theorem isNondegenerate_iff (e : Isometry L M) : L.IsNondegenerate ↔ M.IsNondegenerate := by
  constructor <;> rintro ⟨h⟩
  · exact ⟨e.form_nondegenerate_iff.mp h⟩
  · exact ⟨e.form_nondegenerate_iff.mpr h⟩

/-- Transport the nondegeneracy mixin along an integral-lattice isometry. -/
theorem isNondegenerate (e : Isometry L M) [L.IsNondegenerate] : M.IsNondegenerate :=
  e.isNondegenerate_iff.mp (by infer_instance)

/-- Positive-definiteness is invariant under integral-lattice isometry. -/
theorem isPosDef_iff (e : Isometry L M) : L.IsPosDef ↔ M.IsPosDef := by
  rw [M.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero,
    L.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero, ← e.sigNull_eq, ← e.sigNeg_eq]

/-- Positive-semidefiniteness is invariant under integral-lattice isometry. -/
theorem isPosSemidef_iff (e : Isometry L M) : L.IsPosSemidef ↔ M.IsPosSemidef := by
  rw [M.isPosSemidef_iff_sigNeg_eq_zero, L.isPosSemidef_iff_sigNeg_eq_zero, ← e.sigNeg_eq]

/-- Negative-definiteness is invariant under integral-lattice isometry. -/
theorem isNegDef_iff (e : Isometry L M) : L.IsNegDef ↔ M.IsNegDef := by
  rw [M.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero,
    L.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero, ← e.sigPos_eq, ← e.sigNull_eq]

/-- Negative-semidefiniteness is invariant under integral-lattice isometry. -/
theorem isNegSemidef_iff (e : Isometry L M) : L.IsNegSemidef ↔ M.IsNegSemidef := by
  rw [M.isNegSemidef_iff_sigPos_eq_zero, L.isNegSemidef_iff_sigPos_eq_zero, ← e.sigPos_eq]

/-- Degeneracy is invariant under integral-lattice isometry. -/
theorem isDegenerate_iff (e : Isometry L M) : L.IsDegenerate ↔ M.IsDegenerate := by
  rw [M.isDegenerate_iff_sigNull_pos, L.isDegenerate_iff_sigNull_pos, ← e.sigNull_eq]

/-- Indefiniteness is invariant under integral-lattice isometry. -/
theorem isIndefinite_iff (e : Isometry L M) : L.IsIndefinite ↔ M.IsIndefinite := by
  rw [IsIndefinite, IsIndefinite, ← e.sigPos_eq, ← e.sigNeg_eq]

end Isometry

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/







/-!
# The covolume of an integral lattice realized in Euclidean space

A *realization* of an integral lattice `L` in a real inner product space `E` is a `ℤ`-linear map
`φ : L → E` carrying the integral form to the inner product,
`⟪φ x, φ y⟫ = β(x, y)`, whose image spans `E` over `ℝ`. When `L` is nondegenerate, this file
proves that the image `φ(L)` is a `ℤ`-lattice in `E` (discrete and of full rank) and that its
covolume, for the volume measure of the inner product, satisfies

`covolume(φ(L))² = det L`, equivalently `covolume(φ(L)) = √(disc L)`.

This reconciles the analytic covolume of Mathlib's `ZLattice` with the algebraic determinant of
the lattice. The form of a realized lattice is the pullback of an inner product, so only positive
semidefinite lattices have realizations, and nondegeneracy is the hypothesis that rules out a
collapsing `φ`: the zero form on `ℤ`, realized by the zero map into the zero space, has
determinant `0` but covolume `1`.

Conversely every positive semidefinite lattice of rank `n` has a map to Euclidean space
`ℝⁿ` carrying its form to the inner product: diagonalize the rational form in an orthogonal
basis and rescale the coordinates by the square roots of its nonnegative diagonal values. For a
positive definite lattice the image spans, so every positive definite lattice has a realization;
this is what lets geometry-of-numbers arguments in `ℝⁿ` be applied to an abstract positive
definite lattice. In particular the determinant of a positive definite lattice is the square of a
covolume, hence positive.

## Main results

* `TauCeti.IntegralLattice.gram_comp_eq_map_gramMatrix`: the Gram matrix of the image of a carrier
  basis is the integral Gram matrix of the lattice.
* `TauCeti.IntegralLattice.injective_of_inner_eq`: a realization of a nondegenerate lattice is
  injective.
* `TauCeti.IntegralLattice.linearIndependent_comp_basis`: it carries carrier bases to
  `ℝ`-linearly independent families.
* `TauCeti.IntegralLattice.discreteTopology_range`: the image of a map carrying the integral form
  to the inner product is discrete; for a full realization it is a `ℤ`-lattice in `E`.
* `TauCeti.IntegralLattice.covolume_range_sq_eq_determinant`: `covolume(φ(L))² = det L`.
* `TauCeti.IntegralLattice.covolume_range_eq_sqrt_discriminant`: `covolume(φ(L)) = √(disc L)`.
* `TauCeti.IntegralLattice.IsPosSemidef.exists_inner_eq`: a positive semidefinite lattice maps to
  `ℝⁿ` with its form carried to the inner product.
* `TauCeti.IntegralLattice.IsPosDef.exists_realization`: a positive definite lattice has a
  realization in `ℝⁿ`.
* `TauCeti.IntegralLattice.IsPosDef.determinant_pos`: a positive definite lattice has positive
  determinant.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Chapter I, §2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1, §1.
-/



open Module MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : L →ₗ[ℤ] E}

section Gram

variable (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
include hφ

/-- A map carrying the integral form to the inner product carries the integral Gram matrix of a
carrier basis to the real Gram matrix of its image. -/
theorem gram_comp_eq_map_gramMatrix {ι : Type*} (e : Basis ι ℤ L) :
    Matrix.gram ℝ (fun i ↦ φ (e i)) = (L.gramMatrix e).map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.gram_apply, hφ]

/-- A map carrying the integral form to the inner product carries every carrier basis to a family
whose Gram determinant is the determinant of the lattice. -/
theorem det_gram_comp_eq_determinant {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℤ L) :
    (Matrix.gram ℝ (fun i ↦ φ (e i))).det = L.determinant := by
  rw [gram_comp_eq_map_gramMatrix hφ, ← Int.cast_det, ← gramDet_def, L.determinant_eq_gramDet e]

/-- The image of a map carrying the integral form to the inner product is discrete: its nonzero
vectors have integral squared norm, hence norm at least `1`. -/
theorem discreteTopology_range : DiscreteTopology (LinearMap.range φ) := by
  refine discreteTopology_of_isOpen_singleton_zero <| Metric.isOpen_singleton_iff.mpr
    ⟨1, one_pos, fun ⟨_, x, rfl⟩ hx ↦ Subtype.ext ?_⟩
  have hlt : (L.integralForm x x : ℝ) < 1 := by
    rw [← hφ, real_inner_self_eq_norm_sq]
    have h1 : ‖φ x‖ < 1 := by simpa using hx
    nlinarith [norm_nonneg (φ x)]
  have h0 : (0 : ℝ) ≤ L.integralForm x x := hφ x x ▸ real_inner_self_nonneg
  have hx0 : L.integralForm x x = 0 := by
    have : L.integralForm x x < 1 := by exact_mod_cast hlt
    have : 0 ≤ L.integralForm x x := by exact_mod_cast h0
    omega
  rw [ZeroMemClass.coe_zero, ← inner_self_eq_zero (𝕜 := ℝ), hφ, hx0, Int.cast_zero]

variable [L.IsNondegenerate]

/-- A map carrying the form of a nondegenerate lattice to the inner product is injective. -/
theorem injective_of_inner_eq : Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1 x fun y ↦ ?_
  have h := hφ x y
  rw [hx, inner_zero_left] at h
  exact_mod_cast h.symm

/-- A map carrying the form of a nondegenerate lattice to the inner product carries every carrier
basis to an `ℝ`-linearly independent family. -/
theorem linearIndependent_comp_basis {ι : Type*} [Finite ι] (e : Basis ι ℤ L) :
    LinearIndependent ℝ (fun i ↦ φ (e i)) := by
  classical
  have := Fintype.ofFinite ι
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent, det_gram_comp_eq_determinant hφ]
  exact_mod_cast (determinant_ne_zero_iff L).mpr L.form_nondegenerate

variable (hspan : Submodule.span ℝ (Set.range φ) = ⊤)
include hspan

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The covolume identity.** The square of the covolume of a nondegenerate integral lattice,
realized in a real inner product space, is its determinant. -/
theorem covolume_range_sq_eq_determinant :
    ZLattice.covolume (LinearMap.range φ) ^ 2 = L.determinant := by
  classical
  have := discreteTopology_range hφ
  have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  let e := Free.chooseBasis ℤ L
  rw [ZLattice.covolume_sq_eq_det_gram _ (e.map (LinearEquiv.ofInjective φ
    (injective_of_inner_eq hφ))), ← det_gram_comp_eq_determinant hφ e]
  simp

/-- The covolume of a nondegenerate integral lattice, realized in a real inner product space, is
the square root of its discriminant. -/
theorem covolume_range_eq_sqrt_discriminant :
    ZLattice.covolume (LinearMap.range φ) = √(L.discriminant : ℝ) := by
  have := discreteTopology_range hφ
  have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  rw [discriminant_def, Nat.cast_natAbs, Int.cast_abs,
    ← covolume_range_sq_eq_determinant hφ hspan, abs_sq,
    Real.sqrt_sq (ZLattice.covolume_pos _ _).le]

end Gram

/-! ### Existence of realizations -/

/-- **A positive semidefinite lattice maps to Euclidean space by its form.** A positive
semidefinite integral lattice of rank `n` has a `ℤ`-linear map to `ℝⁿ` carrying its integral form
to the inner product. In an orthogonal basis of the rational form the map sends a vector to its
coordinates, rescaled by the square roots of the nonnegative diagonal values. -/
theorem IsPosSemidef.exists_inner_eq (hL : L.IsPosSemidef) :
    ∃ φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin (finrank ℤ L)),
      ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y := by
  classical
  have := L.finiteDimensional
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp L.isSymm)
  set w := v.reindex (finCongr L.finrank_carrier.symm)
  have hw : ∀ i j, i ≠ j → L.form (w i) (w j) = 0 := fun i j hij ↦ by
    simpa [w] using hv (i := Fin.cast L.finrank_carrier i) (j := Fin.cast L.finrank_carrier j)
      (by simpa using hij)
  set d : Fin (finrank ℤ L) → ℝ := fun i ↦ √(L.form (w i) (w i) : ℝ)
  let φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin (finrank ℤ L)) :=
    { toFun x := WithLp.toLp 2 fun i ↦ d i * (w.repr x i : ℝ)
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp; ring }
  refine ⟨φ, fun x y ↦ ?_⟩
  -- In the orthogonal basis `w` the rational form is diagonal.
  have hexp : L.form x y = ∑ i, w.repr x i * w.repr y i * L.form (w i) (w i) := by
    conv_lhs => rw [← w.sum_repr (x : V), ← w.sum_repr (y : V)]
    simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hw _ _ hji]) (by simp)]
    ring
  have hd : ∀ i, d i * d i = L.form (w i) (w i) := fun i ↦
    Real.mul_self_sqrt (by exact_mod_cast L.isPosSemidef_iff.mp hL (w i))
  rw [← Rat.cast_intCast, L.integralForm_cast, hexp]
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Rat.cast_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hd i]
  ring

/-- **A positive definite lattice has a realization.** A positive definite integral lattice of
rank `n` has a `ℤ`-linear map to `ℝⁿ` carrying its integral form to the inner product, whose
image spans `ℝⁿ`. -/
theorem IsPosDef.exists_realization (hL : L.IsPosDef) :
    ∃ φ : L →ₗ[ℤ] EuclideanSpace ℝ (Fin (finrank ℤ L)),
      (∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y) ∧
        Submodule.span ℝ (Set.range φ) = ⊤ := by
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).2⟩
  obtain ⟨φ, hφ⟩ := hL.isPosSemidef.exists_inner_eq
  refine ⟨φ, hφ, eq_top_iff.mpr ?_⟩
  rw [← (linearIndependent_comp_basis hφ (finBasis ℤ L)).span_eq_top_of_card_eq_finrank'
    (by simp)]
  exact Submodule.span_mono (Set.range_comp_subset_range _ _)

/-- **A positive definite lattice has positive determinant**, the square of the covolume of any
of its realizations. -/
theorem IsPosDef.determinant_pos (hL : L.IsPosDef) : 0 < L.determinant := by
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).2⟩
  obtain ⟨φ, hφ, hspan⟩ := hL.exists_realization
  have := discreteTopology_range hφ
  have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  have h := covolume_range_sq_eq_determinant hφ hspan
  exact_mod_cast h ▸ pow_pos (ZLattice.covolume_pos _ _) 2

end TauCeti.IntegralLattice
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.Even -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Even integral lattices

An integral lattice is **even** when the integral norm of every lattice vector is an even integer.
This file characterizes evenness on generating sets, integral bases, and Gram matrices, and
establishes non-existence results for odd or non-even norm vectors in even lattices. It also proves
that evenness is invariant under integral-lattice isometry.

The basis characterization is the practical entry point: a lattice given by a Gram matrix is even
exactly when every diagonal entry is even. In particular, off-diagonal entries impose no parity
condition, because they occur twice in the norm of an integral linear combination.

## Main definitions and results

* `TauCeti.IntegralLattice.IsEven`: every lattice-vector norm is even.
* `TauCeti.IntegralLattice.even_integralNorm_iff`: rational characterization of pointwise evenness.
* `TauCeti.IntegralLattice.isEven_iff_forall_norm`: rational characterization of lattice evenness.
* `TauCeti.IntegralLattice.isEven_of_span`: evenness can be checked on any generating set.
* `TauCeti.IntegralLattice.isEven_iff_basis`: evenness can be checked on any integral basis.
* `TauCeti.IntegralLattice.isEven_ofBasis_iff`: an `ofBasis` lattice is even iff basis norms are
  even.
* `TauCeti.IntegralLattice.isEven_ofGramMatrix_iff`: a Gram lattice is even exactly when its
  diagonal entries are even.
* `TauCeti.IntegralLattice.isEven_iff_of_integralForm_equiv`: an equivalence preserving
  self-pairings identifies lattice evenness with even self-pairings in the source module.
* `TauCeti.IntegralLattice.Isometry.isEven_iff`: evenness is invariant under lattice isometry.
* `TauCeti.IntegralLattice.IsEven.exists_eq_two_mul_of_mem_vectorsOfNorm`: a norm represented by an
  even lattice is twice an integer.
* `TauCeti.IntegralLattice.IsEven.vectorsOfNorm_eq_empty_of_not_even`: an even lattice has no
  vector of odd integer norm.
* `TauCeti.IntegralLattice.IsEven.vectorsOfNorm_eq_empty_of_not_exists_two_mul`: an even lattice has
  no vector of non-even rational norm.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
* `TauCetiRoadmap/IntegralLattices/README.md`
* `TauCetiRoadmap/IntegralLattices/Suggested.lean`
-/



namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

open Module

namespace IntegralLattice

/-! ## Evenness -/

/-- An integral lattice is even when the norm of every lattice vector is an even integer. -/
def IsEven (L : IntegralLattice V) : Prop := ∀ x : L, Even (L.integralNorm x)

/-- Pointwise equivalence between evenness of the integral norm and two-divisibility of the
rational norm in `ℚ`. -/
theorem even_integralNorm_iff (L : IntegralLattice V) (x : L) :
    Even (L.integralNorm x) ↔ ∃ z : ℤ, L.norm x = 2 * z := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← L.integralNorm_cast x, hz]
    push_cast
    ring
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [L.integralNorm_cast, hz]
    ring

/-- Evenness is equivalently the existence of an integer halving every lattice-vector norm. -/
theorem isEven_iff_forall_norm (L : IntegralLattice V) :
    L.IsEven ↔ ∀ x : L, ∃ z : ℤ, L.norm x = 2 * z := by
  simp only [IsEven, even_integralNorm_iff]

/-- The norm of a vector in an even lattice is twice an integer, as an equality in `ℚ`. -/
theorem IsEven.exists_norm_eq_two_mul {L : IntegralLattice V} (hL : L.IsEven) (x : L) :
    ∃ z : ℤ, L.norm x = 2 * z :=
  (L.even_integralNorm_iff x).mp (hL x)

/-- The sum of two vectors with even integral norm again has even integral norm. -/
theorem even_integralNorm_add (L : IntegralLattice V) {x y : L}
    (hx : Even (L.integralNorm x)) (hy : Even (L.integralNorm y)) :
    Even (L.integralNorm (x + y)) := by
  rw [L.integralNorm_add]
  exact (hx.add hy).add (even_two_mul _)

/-- Every integer multiple of a vector with even integral norm has even integral norm. -/
theorem even_integralNorm_zsmul (L : IntegralLattice V) {x : L}
    (hx : Even (L.integralNorm x)) (a : ℤ) : Even (L.integralNorm (a • x)) := by
  rw [L.integralNorm_zsmul]
  exact hx.mul_left _

/-- It is enough to check evenness on any `ℤ`-spanning subset of lattice vectors. -/
theorem isEven_of_span (L : IntegralLattice V) {s : Set L} (hs : Submodule.span ℤ s = ⊤)
    (h : ∀ x ∈ s, Even (L.integralNorm x)) : L.IsEven := by
  intro x
  have hx : x ∈ Submodule.span ℤ s := by rw [hs]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv => exact L.even_integralNorm_add hu hv
  | smul a u _ hu => exact L.even_integralNorm_zsmul hu a

/-- It is enough to check evenness on the vectors of any integral basis. -/
theorem isEven_iff_basis {ι : Type*} (L : IntegralLattice V) (b : Basis ι ℤ L) :
    L.IsEven ↔ ∀ i, Even (L.integralNorm (b i)) := by
  constructor
  · exact fun h i ↦ h (b i)
  · intro h
    exact L.isEven_of_span b.span_eq (by rintro x ⟨i, rfl⟩; exact h i)

/-- An `ofBasis` lattice is even exactly when every basis vector has an even self-pairing. -/
theorem isEven_ofBasis_iff {ι : Type*} [Finite ι] (b : Basis ι ℚ V)
    (B : LinearMap.BilinForm ℚ V) (hB : B.IsSymm)
    (hint : ∀ i j, B (b i) (b j) ∈ (1 : Submodule ℤ ℚ)) :
    (ofBasis b B hB hint).IsEven ↔ ∀ i, ∃ z : ℤ, B (b i) (b i) = 2 * z := by
  rw [isEven_iff_basis (ofBasis b B hB hint) (ofBasis.basis b B hB hint)]
  apply forall_congr'
  intro i
  rw [even_integralNorm_iff, norm_apply, ofBasis_form, ofBasis.coe_basis]

/-- A lattice constructed from a Gram matrix is even exactly when every diagonal entry is even. -/
theorem isEven_ofGramMatrix_iff {ι : Type*} [Fintype ι] (b : Basis ι ℚ V)
    (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).IsEven ↔ ∀ i, Even (G i i) := by
  rw [isEven_iff_basis (ofGramMatrix b G hG) (ofGramMatrix.basis b G hG)]
  apply forall_congr'
  intro i
  rw [integralNorm_apply, integralForm_ofGramMatrix_apply]

/-- An equivalence preserving self-pairings identifies lattice evenness with even self-pairings
in an arbitrary integral module. -/
theorem isEven_iff_of_integralForm_equiv (L : IntegralLattice V) {M : Type*}
    [AddCommGroup M] [Module ℤ M] (B : LinearMap.BilinForm ℤ M) (e : M ≃ₗ[ℤ] L)
    (hB : ∀ x, L.integralForm (e x) (e x) = B x x) :
    L.IsEven ↔ ∀ x, Even (B x x) := by
  rw [IsEven, e.surjective.forall]
  simp only [integralNorm_apply, hB]

/-- Evenness is invariant under integral-lattice isometry. -/
theorem Isometry.isEven_iff {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} (e : Isometry L M) :
    L.IsEven ↔ M.IsEven := by
  simpa only [IsEven, integralNorm_apply] using
    (M.isEven_iff_of_integralForm_equiv L.integralForm e.carrierEquiv
      (fun x ↦ e.carrierEquiv_map_integralForm x x)).symm

/-! ## Prescribed norm properties for even lattices -/

/-- A norm represented by an even lattice is twice an integer. -/
theorem IsEven.exists_eq_two_mul_of_mem_vectorsOfNorm {L : IntegralLattice V} (hL : L.IsEven)
    {n : ℚ} {x : L} (hx : x ∈ L.vectorsOfNorm n) : ∃ z : ℤ, n = 2 * z := by
  obtain ⟨z, hz⟩ := hL.exists_norm_eq_two_mul x
  have hx' : L.norm x = n := mem_vectorsOfNorm.mp hx
  exact ⟨z, hx'.symm.trans hz⟩

/-- An even lattice has no vector of integer norm that is odd. -/
theorem IsEven.vectorsOfNorm_eq_empty_of_not_even (L : IntegralLattice V) (hL : L.IsEven) {n : ℤ}
    (hn : ¬ Even n) : L.vectorsOfNorm (n : ℚ) = ∅ := by
  ext x
  simp only [mem_vectorsOfNorm_intCast, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hn (hx ▸ hL x)

/-- An even lattice has no vector of a rational norm that is not twice an integer. -/
theorem IsEven.vectorsOfNorm_eq_empty_of_not_exists_two_mul (L : IntegralLattice V) (hL : L.IsEven)
    {n : ℚ} (hn : ¬∃ z : ℤ, n = 2 * z) : L.vectorsOfNorm n = ∅ := by
  ext x
  simp only [mem_vectorsOfNorm, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hn (hL.exists_eq_two_mul_of_mem_vectorsOfNorm (mem_vectorsOfNorm.mpr hx))

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# Finiteness in a definite lattice: bounded-norm sets, shells and isometries

A positive definite integral lattice has only finitely many vectors of norm at most any given
bound, and hence only finitely many vectors of any given norm. This is what makes the minimum,
the shells and the representation numbers of a positive definite lattice finite quantities.
A negative definite lattice likewise has only finitely many vectors of norm at least any given
bound, and finite shells.

Finite shells make the isometry group finite: an isometry `L → M` is determined by the images of
a `ℤ`-basis of `L`, and each of these lies in the shell of `M` of the corresponding norm. Hence
there are only finitely many isometries into a definite lattice, and in particular the isometry
group `O(L) = Isometry L L` of a definite lattice `L` is finite.

Definiteness is load-bearing: the hyperbolic plane is nondegenerate, yet its isotropic
vectors form an infinite shell of norm zero
(`TauCeti.IntegralLattice.infinite_vectorsOfNorm_zero_hyperbolicPlane`).

## Main results

* `TauCeti.IntegralLattice.IsPosSemidef.integralNorm_nonneg`,
  `TauCeti.IntegralLattice.IsPosSemidef.isPosSemidef_integralForm` and
  `TauCeti.IntegralLattice.IsPosDef.posDef_integralNorm`: the integral norm form of a positive
  semidefinite lattice is nonnegative (and its integral bilinear form is positive semidefinite),
  and that of a positive definite lattice is positive definite.
* `TauCeti.IntegralLattice.IsPosDef.finite_setOf_norm_le`: only finitely many lattice vectors have
  norm at most a given rational bound.
* `TauCeti.IntegralLattice.IsPosDef.finite_vectorsOfNorm` and
  `TauCeti.IntegralLattice.IsNegDef.finite_vectorsOfNorm`: every shell of a definite lattice is
  finite.
* `TauCeti.IntegralLattice.finite_isometry_of_forall_finite_vectorsOfNorm`: there are only
  finitely many isometries into a lattice all of whose shells are finite.
* `TauCeti.IntegralLattice.IsPosDef.finite_isometry` and
  `TauCeti.IntegralLattice.IsNegDef.finite_isometry`: there are only finitely many isometries
  into a definite lattice; in particular the isometry group of a definite lattice is finite.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §102.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1, §2.
-/



namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

variable {L : IntegralLattice V}

/-- The integral norm of a positive semidefinite lattice is nonnegative. -/
theorem IsPosSemidef.integralNorm_nonneg (hL : L.IsPosSemidef) (x : L) :
    0 ≤ L.integralNorm x := by
  have h : (0 : ℚ) ≤ L.norm x := by
    rw [L.norm_apply]
    exact L.isPosSemidef_iff.mp hL x
  rw [← L.integralNorm_cast x] at h
  exact_mod_cast h

/-- The integral bilinear form of a positive semidefinite lattice is positive semidefinite. -/
theorem IsPosSemidef.isPosSemidef_integralForm (hL : L.IsPosSemidef) :
    L.integralForm.IsPosSemidef :=
  (LinearMap.BilinForm.isPosSemidef_iff_forall_nonneg _ L.isSymm_integralForm).2 fun x ↦ by
    simpa only [integralNorm_apply] using hL.integralNorm_nonneg x

/-- The integral norm form of a positive definite lattice is positive definite. -/
theorem IsPosDef.posDef_integralNorm (hL : L.IsPosDef) : L.integralNorm.PosDef := by
  intro x hx
  have h : (0 : ℚ) < L.norm x := by
    rw [L.norm_def]
    exact hL (x : V) (Submodule.coe_eq_zero.not.mpr hx)
  rw [← L.integralNorm_cast x] at h
  exact_mod_cast h

/-- **Bounded-norm sets of a positive definite lattice are finite.** Only finitely many vectors of
a positive definite integral lattice have norm at most a given rational bound. -/
theorem IsPosDef.finite_setOf_norm_le (hL : L.IsPosDef) (C : ℚ) :
    {x : L | L.norm x ≤ C}.Finite := by
  refine (hL.posDef_integralNorm.finite_setOf_apply_le ⌊C⌋).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [Int.le_floor, L.integralNorm_cast]
  exact hx

/-- **Every shell of a positive definite lattice is finite.** -/
theorem IsPosDef.finite_vectorsOfNorm (hL : L.IsPosDef) (n : ℚ) :
    (L.vectorsOfNorm n).Finite :=
  (hL.finite_setOf_norm_le n).subset fun _ hx ↦ (mem_vectorsOfNorm.mp hx).le

/-- The negated integral norm form of a negative definite lattice is positive definite. -/
theorem IsNegDef.posDef_neg_integralNorm (hL : L.IsNegDef) : (-L.integralNorm).PosDef := by
  intro x hx
  have h : L.norm x < 0 := by
    rw [L.norm_def]
    exact L.isNegDef_iff.mp hL (x : V) (Submodule.coe_eq_zero.not.mpr hx)
  rw [← L.integralNorm_cast x] at h
  rw [neg_apply, neg_pos]
  exact_mod_cast h

/-- **Sets of bounded norm in a negative definite lattice are finite.** Only finitely many vectors
of a negative definite integral lattice have norm at least a given rational bound. -/
theorem IsNegDef.finite_setOf_le_norm (hL : L.IsNegDef) (C : ℚ) :
    {x : L | C ≤ L.norm x}.Finite := by
  refine (hL.posDef_neg_integralNorm.finite_setOf_apply_le ⌊-C⌋).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [neg_apply, Int.le_floor, Int.cast_neg, L.integralNorm_cast, neg_le_neg_iff]
  exact hx

/-- **Every shell of a negative definite lattice is finite.** -/
theorem IsNegDef.finite_vectorsOfNorm (hL : L.IsNegDef) (n : ℚ) :
    (L.vectorsOfNorm n).Finite :=
  (hL.finite_setOf_le_norm n).subset fun _ hx ↦ (mem_vectorsOfNorm.mp hx).ge

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {M : IntegralLattice W}

/-- **Finite shells give finitely many isometries.** An isometry `L → M` is determined by the
images of a `ℤ`-basis of `L`, each of which lies in the shell of `M` of the corresponding norm; so
if every shell of `M` is finite, there are only finitely many isometries from `L` to `M`. -/
theorem finite_isometry_of_forall_finite_vectorsOfNorm
    (h : ∀ n : ℚ, (M.vectorsOfNorm n).Finite) : Finite (Isometry L M) := by
  let b := Module.Free.chooseBasis ℤ L
  have : ∀ i, Finite (M.vectorsOfNorm (L.norm (b i))) := fun i ↦ (h _).to_subtype
  refine Finite.of_injective
    (fun e : Isometry L M ↦ fun i ↦ (⟨e.carrierEquiv (b i),
      (e.carrierEquiv_mem_vectorsOfNorm_iff (b i) _).mpr (mem_vectorsOfNorm.mpr rfl)⟩ :
        M.vectorsOfNorm (L.norm (b i))))
    fun e f hef ↦ ?_
  refine Isometry.carrierEquiv_injective (LinearEquiv.toLinearMap_injective (b.ext fun i ↦ ?_))
  exact congrArg Subtype.val (congrFun hef i)

/-- **The isometry group of a positive definite lattice is finite.** More generally, there are only
finitely many isometries into a positive definite lattice. -/
theorem IsPosDef.finite_isometry (hM : M.IsPosDef) : Finite (Isometry L M) :=
  finite_isometry_of_forall_finite_vectorsOfNorm hM.finite_vectorsOfNorm

/-- **The isometry group of a negative definite lattice is finite.** More generally, there are only
finitely many isometries into a negative definite lattice. -/
theorem IsNegDef.finite_isometry (hM : M.IsNegDef) : Finite (Isometry L M) :=
  finite_isometry_of_forall_finite_vectorsOfNorm hM.finite_vectorsOfNorm

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/





/-!
# Shells and representation numbers of an integral lattice

The shell of norm `n` of an integral lattice `L` is the set `S_n(L)` of lattice vectors of norm
`n`, and the representation number `r_L(n)` is its cardinality:

```text
r_L(n) = #S_n(L) = #{x ∈ L | B(x, x) = n}.
```

The shells are the sets `TauCeti.IntegralLattice.vectorsOfNorm`, defined for every lattice and
every rational `n`. For a positive definite lattice every shell is finite, so its representation
numbers are genuine counts; the representation number is defined for every lattice, and takes the
value `0` on an infinite shell.

This file records the basic behaviour of these counts: the zero shell of an anisotropic lattice,
in particular of a positive definite one, is `{0}`, so `r_L(0) = 1`; negative norms are not
represented by a positive semidefinite lattice; in rank zero the zero shell is `{0}` and every
other shell is empty, so `r_L(0) = 1` and `r_L(n) = 0` for `n ≠ 0`; and an isometry carries shells
onto shells, so representation numbers are isometry invariants.

Representation numbers are the counts that the theta series of a positive definite lattice
expands; that identification is not made here.

## Main declarations

* `TauCeti.IntegralLattice.representationNumber`: the number `r_L(n)` of lattice vectors of
  norm `n`.
* `TauCeti.IntegralLattice.vectorsOfNorm_zero_of_anisotropic` and
  `TauCeti.IntegralLattice.representationNumber_zero_of_anisotropic`: the zero shell of an
  anisotropic lattice is `{0}`, so `r_L(0) = 1`.
* `TauCeti.IntegralLattice.IsPosDef.representationNumber_eq_zero_iff`: for a positive definite
  lattice, `r_L(n) = 0` exactly when the shell of norm `n` is empty.
* `TauCeti.IntegralLattice.IsPosSemidef.vectorsOfNorm_eq_empty_of_neg`: a positive semidefinite
  lattice represents no negative number.
* `TauCeti.IntegralLattice.representationNumber_zero_of_subsingleton` and
  `TauCeti.IntegralLattice.representationNumber_eq_zero_of_subsingleton`: in rank zero,
  `r_L(0) = 1` and `r_L(n) = 0` for `n ≠ 0`.
* `TauCeti.IntegralLattice.Isometry.carrierEquiv_image_vectorsOfNorm` and
  `TauCeti.IntegralLattice.Isometry.representationNumber_eq`: isometries carry shells onto shells
  and preserve representation numbers.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 2, §2.3.
* W. Ebeling, *Lattices and Codes*, Chapter 2.
-/



namespace TauCeti

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

namespace IntegralLattice

/-- The representation number `r_L(n)` of an integral lattice: the number of lattice vectors of
norm `n`. For a positive definite lattice every shell is finite, so this is a genuine count; on an
infinite shell it is `0`. -/
noncomputable def representationNumber (L : IntegralLattice V) (n : ℚ) : ℕ :=
  (L.vectorsOfNorm n).ncard

/-- The representation number is the cardinality of the shell. -/
theorem representationNumber_def (L : IntegralLattice V) (n : ℚ) :
    L.representationNumber n = (L.vectorsOfNorm n).ncard :=
  (rfl)

/-! ## Shells of an anisotropic lattice -/

variable {L : IntegralLattice V}

/-- The norm-zero shell of an anisotropic lattice consists of the zero vector alone. For a positive
definite lattice `hL`, the hypothesis is `hL.anisotropic`. -/
theorem vectorsOfNorm_zero_of_anisotropic (hL : L.norm.Anisotropic) :
    L.vectorsOfNorm 0 = {0} := by
  ext x
  simp only [mem_vectorsOfNorm, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact Submodule.coe_eq_zero.mp (hL (x : V) hx)
  · rintro rfl
    simp

/-- An anisotropic lattice represents `0` exactly once: `r_L(0) = 1`. -/
theorem representationNumber_zero_of_anisotropic (hL : L.norm.Anisotropic) :
    L.representationNumber 0 = 1 := by
  rw [representationNumber_def, vectorsOfNorm_zero_of_anisotropic hL, Set.ncard_singleton]

/-- For a positive definite lattice, whose shells are finite, the representation number of `n`
vanishes exactly when no lattice vector has norm `n`. -/
theorem IsPosDef.representationNumber_eq_zero_iff (hL : L.IsPosDef) {n : ℚ} :
    L.representationNumber n = 0 ↔ L.vectorsOfNorm n = ∅ := by
  rw [representationNumber_def, Set.ncard_eq_zero (hL.finite_vectorsOfNorm n)]

/-- A positive semidefinite lattice has no vector of negative norm. -/
theorem IsPosSemidef.vectorsOfNorm_eq_empty_of_neg (hL : L.IsPosSemidef) {n : ℚ} (hn : n < 0) :
    L.vectorsOfNorm n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_vectorsOfNorm, norm_apply] at hx
  exact absurd (hx ▸ (L.isPosSemidef_iff.mp hL) (x : V)) (not_le.mpr hn)

/-- A positive semidefinite lattice represents no negative number. -/
theorem IsPosSemidef.representationNumber_eq_zero_of_neg (hL : L.IsPosSemidef) {n : ℚ}
    (hn : n < 0) : L.representationNumber n = 0 := by
  rw [representationNumber_def, hL.vectorsOfNorm_eq_empty_of_neg hn, Set.ncard_empty]

/-! ## Shells in rank zero -/

/-- In rank zero the norm-zero shell is `{0}`. -/
@[simp]
theorem vectorsOfNorm_zero_of_subsingleton [Subsingleton L] : L.vectorsOfNorm 0 = {0} := by
  ext x
  simp only [mem_vectorsOfNorm, Set.mem_singleton_iff]
  constructor
  · intro _
    exact Subsingleton.elim x 0
  · rintro rfl
    simp

/-- In rank zero every shell of nonzero norm is empty. -/
@[simp]
theorem vectorsOfNorm_eq_empty_of_subsingleton [Subsingleton L] {n : ℚ} (hn : n ≠ 0) :
    L.vectorsOfNorm n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ hn ?_
  rw [mem_vectorsOfNorm] at hx
  rw [← hx, Subsingleton.elim x 0]
  simp

/-- In rank zero `0` is represented exactly once: `r_L(0) = 1`. -/
@[simp]
theorem representationNumber_zero_of_subsingleton [Subsingleton L] :
    L.representationNumber 0 = 1 := by
  rw [representationNumber_def, vectorsOfNorm_zero_of_subsingleton, Set.ncard_singleton]

/-- In rank zero no nonzero number is represented: `r_L(n) = 0` for `n ≠ 0`. -/
@[simp]
theorem representationNumber_eq_zero_of_subsingleton [Subsingleton L] {n : ℚ} (hn : n ≠ 0) :
    L.representationNumber n = 0 := by
  rw [representationNumber_def, vectorsOfNorm_eq_empty_of_subsingleton hn, Set.ncard_empty]

/-! ## Isometry invariance -/

namespace Isometry

variable {M : IntegralLattice W}

/-- An isometry carries each shell of the source onto the shell of the same norm of the target. -/
theorem carrierEquiv_image_vectorsOfNorm (e : Isometry L M) (n : ℚ) :
    e.carrierEquiv '' L.vectorsOfNorm n = M.vectorsOfNorm n := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (e.carrierEquiv_mem_vectorsOfNorm_iff x n).mpr hx
  · intro hy
    refine ⟨e.carrierEquiv.symm y, ?_, e.carrierEquiv.apply_symm_apply y⟩
    rw [← e.carrierEquiv_mem_vectorsOfNorm_iff, e.carrierEquiv.apply_symm_apply]
    exact hy

/-- Representation numbers are isometry invariants. -/
theorem representationNumber_eq (e : Isometry L M) (n : ℚ) :
    L.representationNumber n = M.representationNumber n := by
  rw [representationNumber_def, representationNumber_def, ← e.carrierEquiv_image_vectorsOfNorm,
    Set.ncard_image_of_injective _ e.carrierEquiv.injective]

end Isometry

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minimum -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/






/-!
# The minimum and the kissing number of a positive definite lattice

The minimum of a positive definite integral lattice `L` of positive rank is the least norm of a
nonzero lattice vector,

```text
min L = min {B(x, x) | x ∈ L, x ≠ 0},
```

a positive integer, and the kissing number is the number of nonzero vectors attaining it, that is
the representation number `r_L(min L)`.

Both are defined for every integral lattice, as natural numbers: the minimum is the least natural
number that is the norm of a nonzero lattice vector, and it is `0` when there is none, which for a
positive definite lattice happens exactly in rank zero; the kissing number is the cardinality of
the set of nonzero vectors of norm `min L`, so that it is `0` in rank zero. For a positive definite
lattice that set is finite and the kissing number is a genuine count; for a lattice whose minimal
shell is infinite it is `0`, as for `representationNumber`. The attainment and order properties of
the minimum need only that norms are nonnegative, and are stated for positive semidefinite lattices:
the minimum of a nontrivial positive semidefinite lattice is attained and bounds every nonzero norm
from below, so it is the least element of the set of norms of nonzero vectors, which is the form in
which a stored minimum is certified. Positive definiteness enters where it is needed: the minimum
of a nontrivial positive definite lattice is positive, and its kissing number is a positive count
of a finite shell.

An even positive definite lattice has minimum at least `2`, and its minimum is exactly `2` as soon
as it has a root, a vector of norm `2`. Minimum and kissing number are isometry invariants.

## Main declarations

* `TauCeti.IntegralLattice.minimum`: the minimum `min L`.
* `TauCeti.IntegralLattice.IsPosSemidef.isLeast_minimum`: for a nontrivial positive semidefinite
  lattice the minimum is the least norm of a nonzero vector.
* `TauCeti.IntegralLattice.IsPosDef.minimum_pos` and
  `TauCeti.IntegralLattice.IsPosDef.minimum_eq_zero_iff`: the minimum of a positive definite
  lattice vanishes exactly in rank zero.
* `TauCeti.IntegralLattice.IsPosSemidef.vectorsOfNorm_eq_empty_of_lt_minimum`: no nonzero norm
  below the minimum is represented.
* `TauCeti.IntegralLattice.IsPosDef.two_le_minimum` and
  `TauCeti.IntegralLattice.IsPosDef.minimum_eq_two`: the minimum of an even positive definite
  lattice is at least `2`, and equals `2` when the lattice has a root.
* `TauCeti.IntegralLattice.kissingNumber`: the number of nonzero minimal vectors, with
  `TauCeti.IntegralLattice.kissingNumber_eq_representationNumber`,
  `TauCeti.IntegralLattice.kissingNumber_eq_zero_of_subsingleton` and
  `TauCeti.IntegralLattice.IsPosDef.kissingNumber_pos`.
* `TauCeti.IntegralLattice.Isometry.minimum_eq` and
  `TauCeti.IntegralLattice.Isometry.kissingNumber_eq`: isometry invariance.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1, §§1.1–1.2.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/



namespace TauCeti

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

namespace IntegralLattice

/-- The minimum `min L` of an integral lattice: the least natural number that is the integral norm
of a nonzero lattice vector, and `0` if there is none. For a positive definite lattice of positive
rank this is the least norm of a nonzero vector, and it is positive. -/
noncomputable def minimum (L : IntegralLattice V) : ℕ :=
  sInf {k : ℕ | ∃ x : L, x ≠ 0 ∧ L.integralNorm x = k}

/-- The minimum is the infimum of the natural numbers that are norms of nonzero lattice
vectors. -/
theorem minimum_def (L : IntegralLattice V) :
    L.minimum = sInf {k : ℕ | ∃ x : L, x ≠ 0 ∧ L.integralNorm x = k} :=
  (rfl)

variable {L : IntegralLattice V}

/-- In rank zero there is no nonzero vector, so the minimum is `0`. -/
@[simp]
theorem minimum_eq_zero_of_subsingleton [Subsingleton L] : L.minimum = 0 := by
  refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem ?_))
  rintro k ⟨x, hx, -⟩
  exact hx (Subsingleton.elim x 0)

/-! ## Positive semidefinite lattices -/

/-- In a nontrivial positive semidefinite lattice the minimum is the norm of some nonzero
vector. -/
theorem IsPosSemidef.exists_ne_zero_integralNorm_eq_minimum (hL : L.IsPosSemidef) [Nontrivial L] :
    ∃ x : L, x ≠ 0 ∧ L.integralNorm x = L.minimum := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hmem : (L.integralNorm x).toNat ∈ {k : ℕ | ∃ x : L, x ≠ 0 ∧ L.integralNorm x = k} :=
    ⟨x, hx, (Int.toNat_of_nonneg (hL.integralNorm_nonneg x)).symm⟩
  exact Nat.sInf_mem ⟨_, hmem⟩

/-- In a positive semidefinite lattice the minimum bounds the norm of every nonzero vector from
below. -/
theorem IsPosSemidef.minimum_le_integralNorm (hL : L.IsPosSemidef) {x : L} (hx : x ≠ 0) :
    (L.minimum : ℤ) ≤ L.integralNorm x := by
  have hnonneg := hL.integralNorm_nonneg x
  have hmem : (L.integralNorm x).toNat ∈ {k : ℕ | ∃ x : L, x ≠ 0 ∧ L.integralNorm x = k} :=
    ⟨x, hx, (Int.toNat_of_nonneg hnonneg).symm⟩
  have := Nat.sInf_le hmem
  rw [← Int.toNat_of_nonneg hnonneg]
  exact_mod_cast this

/-- **The minimum of a nontrivial positive semidefinite lattice is the least norm of a nonzero
vector.** -/
theorem IsPosSemidef.isLeast_minimum (hL : L.IsPosSemidef) [Nontrivial L] :
    IsLeast {k : ℤ | ∃ x : L, x ≠ 0 ∧ L.integralNorm x = k} (L.minimum : ℤ) := by
  refine ⟨?_, fun k ⟨x, hx, hk⟩ ↦ hk ▸ hL.minimum_le_integralNorm hx⟩
  obtain ⟨x, hx, hmin⟩ := hL.exists_ne_zero_integralNorm_eq_minimum
  exact ⟨x, hx, hmin⟩

/-- In a nontrivial positive semidefinite lattice the shell of the minimum is nonempty. -/
theorem IsPosSemidef.nonempty_vectorsOfNorm_minimum (hL : L.IsPosSemidef) [Nontrivial L] :
    (L.vectorsOfNorm L.minimum).Nonempty := by
  obtain ⟨x, -, hmin⟩ := hL.exists_ne_zero_integralNorm_eq_minimum
  exact ⟨x, (L.mem_vectorsOfNorm_natCast).mpr hmin⟩

/-- A positive semidefinite lattice represents no nonzero number below its minimum. -/
theorem IsPosSemidef.vectorsOfNorm_eq_empty_of_lt_minimum (hL : L.IsPosSemidef) {n : ℚ}
    (hn₀ : n ≠ 0) (hn : n < L.minimum) : L.vectorsOfNorm n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [mem_vectorsOfNorm] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hn₀ (by simpa using hx.symm)
  have hle : ((L.minimum : ℤ) : ℚ) ≤ L.norm x := by
    rw [← L.integralNorm_cast x]
    exact_mod_cast hL.minimum_le_integralNorm hx0
  rw [hx, Int.cast_natCast] at hle
  exact absurd hn (not_lt.mpr hle)

/-! ## Positive definite lattices -/

/-- The minimum of a nontrivial positive definite lattice is positive. -/
theorem IsPosDef.minimum_pos (hL : L.IsPosDef) [Nontrivial L] : 0 < L.minimum := by
  obtain ⟨x, hx, hmin⟩ := hL.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum
  have := hL.posDef_integralNorm x hx
  rw [hmin] at this
  exact_mod_cast this

/-- The minimum of a positive definite lattice vanishes exactly when the lattice has rank zero. -/
theorem IsPosDef.minimum_eq_zero_iff (hL : L.IsPosDef) : L.minimum = 0 ↔ Subsingleton L := by
  refine ⟨fun h ↦ ?_, fun _ ↦ minimum_eq_zero_of_subsingleton⟩
  by_contra hns
  have : Nontrivial L := not_subsingleton_iff_nontrivial.mp hns
  exact (hL.minimum_pos).ne' h

/-! ## Even lattices -/

/-- The minimum of a nontrivial even positive definite lattice is at least `2`. -/
theorem IsPosDef.two_le_minimum (hL : L.IsPosDef) (he : L.IsEven) [Nontrivial L] :
    2 ≤ L.minimum := by
  obtain ⟨x, hx, hmin⟩ := hL.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum
  have hpos := hL.posDef_integralNorm x hx
  obtain ⟨r, hr⟩ := (L.even_integralNorm_iff x).mpr (he.exists_norm_eq_two_mul x)
  have h2 : (2 : ℤ) ≤ L.minimum := by
    rw [← hmin]
    omega
  exact_mod_cast h2

/-- **An even positive definite lattice with a root has minimum `2`.** A root is a lattice vector
of norm `2`. -/
theorem IsPosDef.minimum_eq_two (hL : L.IsPosDef) (he : L.IsEven) {x : L}
    (hx : L.integralNorm x = 2) : L.minimum = 2 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have : Nontrivial L := nontrivial_of_ne x 0 hx0
  have hle : (L.minimum : ℤ) ≤ 2 := hx ▸ hL.isPosSemidef.minimum_le_integralNorm hx0
  have hge := hL.two_le_minimum he
  omega

/-! ## The kissing number -/

/-- The kissing number of an integral lattice: the number of nonzero vectors of norm `min L`. For a
positive definite lattice the minimal shell is finite, so this is a genuine count; on an infinite
minimal shell it is `0`. When the minimum is nonzero, in particular for a positive definite lattice
of positive rank, this is the representation number `r_L(min L)`
(`kissingNumber_eq_representationNumber`); in rank zero it is `0`
(`kissingNumber_eq_zero_of_subsingleton`), the zero vector not being a minimal vector. -/
noncomputable def kissingNumber (L : IntegralLattice V) : ℕ :=
  (L.vectorsOfNorm L.minimum \ {0}).ncard

/-- The kissing number is the cardinality of the set of nonzero vectors in the shell of the
minimum, which is `0` when that set is infinite. -/
theorem kissingNumber_def (L : IntegralLattice V) :
    L.kissingNumber = (L.vectorsOfNorm L.minimum \ {0}).ncard :=
  (rfl)

/-- In rank zero there is no nonzero vector, so the kissing number is `0`. -/
@[simp]
theorem kissingNumber_eq_zero_of_subsingleton [Subsingleton L] : L.kissingNumber = 0 := by
  rw [kissingNumber_def, minimum_eq_zero_of_subsingleton, Nat.cast_zero,
    vectorsOfNorm_zero_of_subsingleton, sdiff_self, Set.bot_eq_empty, Set.ncard_empty]

/-- When the minimum is nonzero, the kissing number is the representation number of the
minimum. -/
theorem kissingNumber_eq_representationNumber (h : L.minimum ≠ 0) :
    L.kissingNumber = L.representationNumber L.minimum := by
  rw [kissingNumber_def, representationNumber_def, Set.sdiff_singleton_eq_self]
  simp only [mem_vectorsOfNorm, Submodule.coe_zero, norm_zero]
  exact_mod_cast h.symm

/-- A nontrivial positive definite lattice has a positive kissing number. -/
theorem IsPosDef.kissingNumber_pos (hL : L.IsPosDef) [Nontrivial L] : 0 < L.kissingNumber := by
  rw [kissingNumber_def, Set.ncard_pos (hL.finite_vectorsOfNorm _).sdiff]
  obtain ⟨x, hx, hmin⟩ := hL.isPosSemidef.exists_ne_zero_integralNorm_eq_minimum
  exact ⟨x, (L.mem_vectorsOfNorm_natCast).mpr hmin, hx⟩

/-! ## Isometry invariance -/

namespace Isometry

variable {M : IntegralLattice W}

/-- The minimum is an isometry invariant. -/
theorem minimum_eq (e : Isometry L M) : L.minimum = M.minimum := by
  rw [minimum_def, minimum_def]
  congr 1
  ext k
  constructor
  · rintro ⟨x, hx, hk⟩
    refine ⟨e.carrierEquiv x, e.carrierEquiv.map_ne_zero_iff.mpr hx, ?_⟩
    rw [e.integralNorm_carrierEquiv]
    exact hk
  · rintro ⟨y, hy, hk⟩
    refine ⟨e.carrierEquiv.symm y, e.carrierEquiv.symm.map_ne_zero_iff.mpr hy, ?_⟩
    rw [← e.integralNorm_carrierEquiv, e.carrierEquiv.apply_symm_apply]
    exact hk

/-- The kissing number is an isometry invariant. -/
theorem kissingNumber_eq (e : Isometry L M) : L.kissingNumber = M.kissingNumber := by
  rw [kissingNumber_def, kissingNumber_def, e.minimum_eq, ← e.carrierEquiv_image_vectorsOfNorm,
    ← Set.ncard_image_of_injective _ e.carrierEquiv.injective,
    Set.image_sdiff e.carrierEquiv.injective, Set.image_singleton, map_zero]

end Isometry

end IntegralLattice

end TauCeti
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.PosDef.SuccessiveMinima -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/







/-!
# Successive minima of integral lattices

The successive minima are squared norms, rather than lengths. With indices starting at zero,
`L.successiveMinimum i` is the least natural bound containing `i + 1` linearly independent
lattice vectors. Indices lie in `Fin (Module.finrank ℤ L)`, so there are no successive minima
in rank zero. Linear independence is over `ℤ`, equivalently over `ℚ` after embedding in the
ambient rational space.

The construction is defined for every integral lattice. For positive semidefinite lattices each
successive minimum is represented by a nonzero vector, the first is the ordinary minimum,
and an independent family attains all values simultaneously. The sequence is nondecreasing.
For positive definite lattices the values are positive. The characterization by independent bounded
vectors is intended for estimates and reduction theory;
it does not assert that those vectors form an integral basis. A vector independent of `i` vectors
whose norms are bounded by the first `i` successive minima has norm at least the next one; this is
the lattice-theoretic input to Minkowski's second theorem.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Chapter VIII.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 2.
-/



namespace TauCeti.IntegralLattice

universe u v
variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

/-- The `(i + 1)`-st successive minimum, measured as an integral squared norm. It is the least
natural bound containing `i + 1` independent lattice vectors. -/
noncomputable def successiveMinimum (L : IntegralLattice V)
    (i : Fin (Module.finrank ℤ L)) : ℕ :=
  sInf {c : ℕ | ∃ x : Fin (i.val + 1) → L,
    LinearIndependent ℤ x ∧ ∀ j, L.integralNorm (x j) ≤ c}

/-- The defining infimum of the successive minimum. -/
theorem successiveMinimum_def (L : IntegralLattice V) (i : Fin (Module.finrank ℤ L)) :
    L.successiveMinimum i = sInf {c : ℕ | ∃ x : Fin (i.val + 1) → L,
      LinearIndependent ℤ x ∧ ∀ j, L.integralNorm (x j) ≤ c} := (rfl)

variable {L : IntegralLattice V}

/-- Each successive minimum contains the required number of independent bounded vectors. -/
theorem exists_linearIndependent_integralNorm_le_successiveMinimum
    (L : IntegralLattice V) (i : Fin (Module.finrank ℤ L)) :
    ∃ x : Fin (i.val + 1) → L,
      LinearIndependent ℤ x ∧ ∀ j, L.integralNorm (x j) ≤ L.successiveMinimum i := by
  rw [successiveMinimum_def]
  refine Nat.sInf_mem (s := {c : ℕ | ∃ x : Fin (i.val + 1) → L,
    LinearIndependent ℤ x ∧ ∀ j, L.integralNorm (x j) ≤ c}) ?_
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := L)
    (Nat.succ_le_of_lt i.isLt)
  refine ⟨∑ j, (L.integralNorm (x j)).toNat, x, hx, fun j ↦ ?_⟩
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
    (Finset.single_le_sum (f := fun j ↦ (L.integralNorm (x j)).toNat)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))

/-- A successive minimum is at most any bound containing enough independent vectors. -/
theorem successiveMinimum_le_of_linearIndependent (L : IntegralLattice V)
    (i : Fin (Module.finrank ℤ L)) {c : ℕ} {x : Fin (i.val + 1) → L}
    (hx : LinearIndependent ℤ x) (hc : ∀ j, L.integralNorm (x j) ≤ c) :
    L.successiveMinimum i ≤ c := by
  rw [successiveMinimum_def]
  exact Nat.sInf_le ⟨x, hx, hc⟩

/-- A natural bound reaches the successive minimum exactly when it contains enough independent
lattice vectors. -/
theorem successiveMinimum_le_iff (L : IntegralLattice V)
    (i : Fin (Module.finrank ℤ L)) (c : ℕ) :
    L.successiveMinimum i ≤ c ↔ ∃ x : Fin (i.val + 1) → L,
      LinearIndependent ℤ x ∧ ∀ j, L.integralNorm (x j) ≤ c := by
  constructor
  · intro hc
    obtain ⟨x, hx, hbound⟩ := L.exists_linearIndependent_integralNorm_le_successiveMinimum i
    exact ⟨x, hx, fun j ↦ (hbound j).trans (Int.ofNat_le.mpr hc)⟩
  · rintro ⟨x, hx, hc⟩
    exact L.successiveMinimum_le_of_linearIndependent i hx hc

/-- Successive minima form a nondecreasing sequence. -/
theorem monotone_successiveMinimum (L : IntegralLattice V) : Monotone L.successiveMinimum := by
  intro i j hij
  obtain ⟨x, hx, hbound⟩ := L.exists_linearIndependent_integralNorm_le_successiveMinimum j
  let f : Fin (i.val + 1) → Fin (j.val + 1) := Fin.castLE (Nat.add_le_add_right hij 1)
  exact L.successiveMinimum_le_of_linearIndependent i
    (hx.comp f (Fin.castLE_injective _)) (fun k ↦ hbound (f k))

/-- The first successive minimum of a positive semidefinite lattice is its ordinary minimum. -/
@[simp]
theorem IsPosSemidef.successiveMinimum_zero (hL : L.IsPosSemidef)
    (h : 0 < Module.finrank ℤ L) : L.successiveMinimum ⟨0, h⟩ = L.minimum := by
  have : Nontrivial L := Module.nontrivial_of_finrank_pos h
  apply Nat.le_antisymm
  · obtain ⟨x, hx, hnorm⟩ := hL.exists_ne_zero_integralNorm_eq_minimum
    apply L.successiveMinimum_le_of_linearIndependent (x := fun _ ↦ x)
    · have hx' : LinearIndependent ℤ (fun _ : Fin 1 ↦ x) :=
        linearIndependent_unique_iff.mpr hx
      exact hx'
    · intro _
      exact hnorm.le
  · obtain ⟨x, hx, hnorm⟩ := L.exists_linearIndependent_integralNorm_le_successiveMinimum ⟨0, h⟩
    have hle := (hL.minimum_le_integralNorm (hx.ne_zero 0)).trans (hnorm 0)
    exact_mod_cast hle

/-- At the next successive minimum there is a bounded vector outside the rational span of any
family of fewer vectors. -/
theorem exists_integralNorm_le_successiveMinimum_not_mem_span (L : IntegralLattice V)
    (i : Fin (Module.finrank ℤ L)) (x : Fin i.val → L) :
    ∃ y : L, L.integralNorm y ≤ L.successiveMinimum i ∧
      (y : V) ∉ Submodule.span ℚ (Set.range (fun j ↦ (x j : V))) := by
  let : FiniteDimensional ℚ V := L.finiteDimensional
  obtain ⟨y, hy, hbound⟩ := L.exists_linearIndependent_integralNorm_le_successiveMinimum i
  have hyq : LinearIndependent ℚ (fun j ↦ (y j : V)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (hy.map' L.carrier.subtype (Submodule.ker_subtype _))
  by_contra! h
  let S := Submodule.span ℚ (Set.range (fun j ↦ (x j : V)))
  have hmem (j) : (y j : V) ∈ S := h (y j) (hbound j)
  have hli : LinearIndependent ℚ (fun j ↦ (⟨(y j : V), hmem j⟩ : S)) :=
    hyq.of_comp S.subtype
  have hlo := hli.fintype_card_le_finrank
  have hhi : Module.finrank ℚ S ≤ i.val := by
    simpa only [S, Set.finrank, Fintype.card_fin] using
      finrank_range_le_card (R := ℚ) (fun j ↦ (x j : V))
  simp only [Fintype.card_fin] at hlo
  omega

/-- In a positive semidefinite lattice, let `x₀, …, x_{i-1}` be lattice vectors of norms at most
the corresponding successive minima. Every vector `z` for which `x₀, …, x_{i-1}, z` are linearly
independent has norm at least the next successive minimum `λᵢ`. For a family attaining the
successive minima, this bounds below every vector outside the span of its first `i` members. -/
theorem IsPosSemidef.successiveMinimum_le_integralNorm_of_linearIndependent (hL : L.IsPosSemidef)
    (i : Fin (Module.finrank ℤ L)) {x : Fin i.val → L}
    (hx : ∀ j, L.integralNorm (x j) ≤ L.successiveMinimum (Fin.castLE i.isLt.le j)) {z : L}
    (hz : LinearIndependent ℤ (Fin.snoc x z : Fin (i.val + 1) → L)) :
    (L.successiveMinimum i : ℤ) ≤ L.integralNorm z := by
  classical
  by_contra! hlt
  -- The least index `m ≤ i` whose successive minimum exceeds the norm of `z`.
  have hex : ∃ m, ∃ hm : m ≤ i.val, L.integralNorm z <
      L.successiveMinimum ⟨m, hm.trans_lt i.isLt⟩ := ⟨i.val, le_rfl, hlt⟩
  set m := Nat.find hex
  obtain ⟨hmi, hm⟩ : ∃ hm : m ≤ i.val, L.integralNorm z <
      L.successiveMinimum ⟨m, hm.trans_lt i.isLt⟩ := Nat.find_spec hex
  have hbelow (j : Fin m) : L.integralNorm (x (Fin.castLE hmi j)) ≤ L.integralNorm z := by
    have h := Nat.find_min hex j.isLt
    push Not at h
    exact (hx _).trans (h (j.isLt.le.trans hmi))
  -- The vectors `x₀, …, x_{m-1}, z` are independent and of norm at most `B(z, z)`.
  let f : Fin (m + 1) → Fin (i.val + 1) :=
    Fin.snoc (fun j : Fin m ↦ (Fin.castLE hmi j).castSucc) (Fin.last i.val)
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp_all [f, Fin.ext_iff] <;> omega
  have hcomp : (Fin.snoc x z : Fin (i.val + 1) → L) ∘ f =
      Fin.snoc (fun j : Fin m ↦ x (Fin.castLE hmi j)) z := by
    ext j
    induction j using Fin.lastCases <;>
      simp only [Function.comp_apply, f, Fin.snoc_castSucc, Fin.snoc_last]
  have hle := L.successiveMinimum_le_of_linearIndependent ⟨m, hmi.trans_lt i.isLt⟩
    (c := (L.integralNorm z).toNat) (hcomp ▸ hz.comp f hf) fun j ↦ by
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using (hbelow j).trans (Int.self_le_toNat _)
  have := Int.toNat_of_nonneg (hL.integralNorm_nonneg z)
  omega

/-- A positive semidefinite lattice admits independent vectors attaining all successive minima
simultaneously. These vectors are not asserted to be an integral basis. -/
theorem IsPosSemidef.exists_linearIndependent_integralNorm_eq_successiveMinimum
    (hL : L.IsPosSemidef) :
    ∃ x : Fin (Module.finrank ℤ L) → L,
      LinearIndependent ℤ x ∧ ∀ i, L.integralNorm (x i) = L.successiveMinimum i := by
  -- Greedily take a least-norm vector outside the rational span. The extra invariant says
  -- that every selected vector has norm at most every vector outside the current span.
  have haux (m : ℕ) (hm : m ≤ Module.finrank ℤ L) :
      ∃ x : Fin m → L, LinearIndependent ℤ x ∧
        (∀ j, L.integralNorm (x j) = L.successiveMinimum ⟨j.val, j.isLt.trans_le hm⟩) ∧
        (∀ y : L, (y : V) ∉ Submodule.span ℚ (Set.range (fun j ↦ (x j : V))) →
          ∀ j, L.integralNorm (x j) ≤ L.integralNorm y) := by
    induction m with
    | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, by simp, by simp⟩
    | succ m ih =>
      have hm' : m < Module.finrank ℤ L := by omega
      obtain ⟨x, hx, hnorm, hmin⟩ := ih (by omega)
      let S := Submodule.span ℚ (Set.range (fun j ↦ (x j : V)))
      obtain ⟨y, -, hy⟩ := L.exists_integralNorm_le_successiveMinimum_not_mem_span ⟨m, hm'⟩ x
      obtain ⟨w, hwmin⟩ := exists_minimalFor_of_wellFoundedLT
        (fun y : L ↦ (y : V) ∉ S) (fun y ↦ (L.integralNorm y).toNat) ⟨y, hy⟩
      have hw := hwmin.1
      have hleast (y : L) (hy : (y : V) ∉ S) : L.integralNorm w ≤ L.integralNorm y := by
        have hle := hwmin.le hy
        have hwcast := Int.toNat_of_nonneg (hL.integralNorm_nonneg w)
        have hycast := Int.toNat_of_nonneg (hL.integralNorm_nonneg y)
        exact hwcast ▸ hycast ▸ Int.ofNat_le.mpr hle
      have hcw : L.integralNorm w = ((L.integralNorm w).toNat : ℤ) :=
        (Int.toNat_of_nonneg (hL.integralNorm_nonneg w)).symm
      have hsnoc : LinearIndependent ℤ (Fin.snoc x w) := by
        have h := (hx.map' L.carrier.subtype
          (Submodule.ker_subtype _)).finSnoc_of_not_mem_span_over hw
        have h' : LinearIndependent ℤ (L.carrier.subtype ∘ Fin.snoc x w) := by
          simpa only [Fin.comp_snoc, Submodule.subtype_apply] using h
        exact h'.of_comp L.carrier.subtype
      have hcw' : L.integralNorm w = L.successiveMinimum ⟨m, hm'⟩ := by
        obtain ⟨y, hybound, hy⟩ :=
          L.exists_integralNorm_le_successiveMinimum_not_mem_span ⟨m, hm'⟩ x
        apply le_antisymm ((hleast y hy).trans hybound)
        have hle := L.successiveMinimum_le_of_linearIndependent ⟨m, hm'⟩ hsnoc
          (c := (L.integralNorm w).toNat) (fun j ↦ Fin.lastCases (by simp)
            (fun k ↦ by simpa using (hmin w hw k).trans hcw.le) j)
        rw [hcw]
        exact_mod_cast hle
      refine ⟨Fin.snoc x w, hsnoc, ?_, ?_⟩
      · intro j
        induction j using Fin.lastCases with
        | last => simpa using hcw'
        | cast k => simpa using hnorm k
      · intro y hy j
        have hsub : S ≤ Submodule.span ℚ
            (Set.range (L.carrier.subtype ∘ (Fin.snoc x w : Fin (m + 1) → L))) := by
          apply Submodule.span_mono
          rintro z ⟨k, rfl⟩
          exact ⟨k.castSucc, by simp⟩
        have hyS : (y : V) ∉ S := fun h ↦ hy (hsub h)
        exact Fin.lastCases (by simpa using hleast y hyS)
          (fun k ↦ by simpa using hmin y hyS k) j
  obtain ⟨x, hx, hnorm, -⟩ := haux (Module.finrank ℤ L) le_rfl
  exact ⟨x, hx, hnorm⟩

/-- Every successive minimum of a positive semidefinite lattice is the norm of a nonzero vector.
This asserts attainment as a squared norm, rather than merely existence of a bounding infimum. -/
theorem IsPosSemidef.exists_ne_zero_integralNorm_eq_successiveMinimum
    (hL : L.IsPosSemidef) (i : Fin (Module.finrank ℤ L)) :
    ∃ x : L, x ≠ 0 ∧ L.integralNorm x = L.successiveMinimum i := by
  obtain ⟨x, hx, hnorm⟩ := hL.exists_linearIndependent_integralNorm_eq_successiveMinimum
  exact ⟨x i, hx.ne_zero i, hnorm i⟩

/-- Successive minima of a positive definite lattice are positive. -/
theorem IsPosDef.successiveMinimum_pos (hL : L.IsPosDef)
    (i : Fin (Module.finrank ℤ L)) : 0 < L.successiveMinimum i := by
  obtain ⟨x, hx, hnorm⟩ := hL.isPosSemidef.exists_ne_zero_integralNorm_eq_successiveMinimum i
  have := hL.posDef_integralNorm x hx
  rw [hnorm] at this
  exact_mod_cast this

/-- The successive minimum is invariant under isometry; indices are transported by equality of
carrier ranks. -/
theorem Isometry.successiveMinimum_eq {M : IntegralLattice W} (e : Isometry L M)
    (i : Fin (Module.finrank ℤ L)) :
    L.successiveMinimum i = M.successiveMinimum (Fin.cast e.carrierEquiv.finrank_eq i) := by
  apply Nat.le_antisymm
  · obtain ⟨x, hx, hbound⟩ := M.exists_linearIndependent_integralNorm_le_successiveMinimum
      (Fin.cast e.carrierEquiv.finrank_eq i)
    apply L.successiveMinimum_le_of_linearIndependent i (x := fun j ↦ e.carrierEquiv.symm (x j))
    · exact hx.map' e.carrierEquiv.symm.toLinearMap e.carrierEquiv.symm.ker
    · intro j
      simpa only [← e.integralNorm_carrierEquiv, e.carrierEquiv.apply_symm_apply] using hbound j
  · obtain ⟨x, hx, hbound⟩ := L.exists_linearIndependent_integralNorm_le_successiveMinimum i
    apply M.successiveMinimum_le_of_linearIndependent _ (x := fun j ↦ e.carrierEquiv (x j))
    · exact hx.map' e.carrierEquiv.toLinearMap e.carrierEquiv.ker
    · intro j
      simpa only [e.integralNorm_carrierEquiv] using hbound j

end TauCeti.IntegralLattice
end

/- Source module: TauCeti.LinearAlgebra.IntegralLattice.PosDef.Minkowski -/
section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/








/-!
# Minkowski's theorems on the minima of a positive definite lattice

Let `L` be a positive definite integral lattice of rank `n`, with successive minima
`λ₀ ≤ ⋯ ≤ λ_{n-1}` measured as norms `B(x, x)`, so that `λ₀ = min L`. Minkowski's convex body
theorem, applied to a realization of `L` in `ℝⁿ`, bounds their product by the determinant:

```text
λ₀ ⋯ λ_{n-1} ≤ cₙⁿ · det L,   cₙ = (4 / π) · Γ(n / 2 + 1) ^ (2 / n).
```

This is Minkowski's second theorem, with the explicit constant `cₙ` of the convex body theorem for
the Euclidean ball; `cₙ` is an upper bound for the Hermite constant `γₙ`. Since every `λᵢ` is at
least `min L`, it contains Minkowski's bound for the minimum (his first theorem),

```text
min L ≤ (4 / π) · Γ(n / 2 + 1) ^ (2 / n) · (det L) ^ (1 / n).
```

For the proof, let `x₀, …, x_{n-1}` be independent lattice vectors with `B(xᵢ, xᵢ) = λᵢ`, let
`φ : L → ℝⁿ` be a realization, and let `e₀, …, e_{n-1}` be the Gram–Schmidt orthonormalization of
`φ x₀, …, φ x_{n-1}`. If the last nonzero coordinate of `φ y` in the basis `e` is the `k`-th, then
`y` is independent of `x₀, …, x_{k-1}`, so `B(y, y) ≥ λₖ` and hence `∑ⱼ ⟪eⱼ, φ y⟫² / λⱼ ≥ 1`. The
open ellipsoid `∑ⱼ ⟪eⱼ, v⟫² / λⱼ < 1` thus contains no nonzero vector of `φ(L)`, and by the convex
body theorem its volume `√(λ₀ ⋯ λ_{n-1}) · π^(n/2) / Γ(n/2 + 1)` is at most `2ⁿ` times the covolume
`√(det L)`.

The bounds are stated without real powers, as `(∏ᵢ λᵢ) · πⁿ ≤ 4ⁿ · Γ(n/2 + 1)² · det L` and
`(min L)ⁿ · πⁿ ≤ 4ⁿ · Γ(n/2 + 1)² · det L`, and the bound for the minimum also in the root form
displayed above. None needs a rank hypothesis: in rank zero the product is empty, the minimum is
`0`, and all statements hold trivially.

## Main results

* `TauCeti.IntegralLattice.exists_ne_zero_mem_of_two_pow_mul_sqrt_determinant_lt`: the convex body
  theorem for a realization of a nondegenerate lattice: a symmetric convex set of volume greater
  than `2ⁿ √(det L)` contains a nonzero lattice vector.
* `TauCeti.IntegralLattice.IsPosDef.prod_successiveMinimum_mul_pi_pow_le`: Minkowski's second
  theorem, `(∏ᵢ λᵢ) · πⁿ ≤ 4ⁿ · Γ(n/2 + 1)² · det L`.
* `TauCeti.IntegralLattice.IsPosDef.minimum_pow_mul_pi_pow_le`:
  `(min L)ⁿ · πⁿ ≤ 4ⁿ · Γ(n/2 + 1)² · det L`.
* `TauCeti.IntegralLattice.IsPosDef.minimum_le_mul_determinant_rpow`:
  `min L ≤ (4 / π) · Γ(n/2 + 1) ^ (2/n) · (det L) ^ (1/n)`.

## References

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Chapter III, §2, Chapter VIII,
  and Chapter X.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1, §1.5.
-/



open Module MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- **Minkowski's convex body theorem for a realized lattice.** Let `φ` realize a nondegenerate
integral lattice `L` in a real inner product space `E` of dimension `n`. A convex set `K ⊆ E`,
symmetric about the origin, of volume greater than `2ⁿ · √(det L)` contains `φ y` for some
nonzero `y ∈ L`. -/
theorem exists_ne_zero_mem_of_two_pow_mul_sqrt_determinant_lt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [L.IsNondegenerate] {φ : L →ₗ[ℤ] E}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hspan : Submodule.span ℝ (Set.range φ) = ⊤) {K : Set E} (hsymm : ∀ v ∈ K, -v ∈ K)
    (hconv : Convex ℝ K)
    (hK : ENNReal.ofReal (2 ^ finrank ℝ E * √(L.determinant : ℝ)) < volume K) :
    ∃ y : L, y ≠ 0 ∧ φ y ∈ K := by
  have := discreteTopology_range hφ
  have : IsZLattice ℝ (LinearMap.range φ) := ⟨by rw [LinearMap.coe_range, hspan]⟩
  set Λ := LinearMap.range φ
  have hc : √(L.determinant : ℝ) = ZLattice.covolume Λ := by
    rw [← covolume_range_sq_eq_determinant hφ hspan, Real.sqrt_sq (ZLattice.covolume_pos _ _).le]
  let b := Free.chooseBasis ℤ Λ
  have hfund := ZLattice.isAddFundamentalDomain b volume
  have : Countable Λ.toAddSubgroup := (inferInstance : Countable Λ)
  -- Convert the `ENNReal` power in the geometry-of-numbers theorem to the `ofReal` form in `hK`.
  have htwo_pow : (2 : ENNReal) ^ finrank ℝ E = ENNReal.ofReal (2 ^ finrank ℝ E) := by
    simp [ENNReal.ofReal_pow]
  have hvol : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) * 2 ^ finrank ℝ E <
      volume K := by
    rwa [← ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne,
      ← ZLattice.covolume_eq_measure_fundamentalDomain _ _ hfund, ← hc, htwo_pow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm]
  obtain ⟨⟨_, ⟨y, rfl⟩⟩, hy0, hyK⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure (L := Λ.toAddSubgroup) hfund
      hsymm hconv hvol
  refine ⟨y, ?_, hyK⟩
  rintro rfl
  exact hy0 (by simp)

section SecondTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let `φ` carry the form of a positive definite lattice `L` to the inner product, and let `e` be
the Gram–Schmidt orthonormalization of the images of independent vectors `x₀, …, x_{n-1}`
attaining the successive minima `λ₀, …, λ_{n-1}`. Every nonzero `y ∈ L` satisfies
`∑ⱼ ⟪eⱼ, φ y⟫² / λⱼ ≥ 1`: if the last nonzero coordinate of `φ y` is the `k`-th, then `y` is
independent of `x₀, …, x_{k-1}`, so `B(y, y) ≥ λₖ ≥ λⱼ` for every `j ≤ k`. -/
private lemma one_le_sum_inner_sq_div_successiveMinimum [FiniteDimensional ℝ E] (hL : L.IsPosDef)
    {φ : L →ₗ[ℤ] E}
    (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y) {x : Fin (finrank ℤ L) → L}
    (hx : LinearIndependent ℤ x) (hnorm : ∀ i, L.integralNorm (x i) = L.successiveMinimum i)
    (hE : finrank ℝ E = Fintype.card (Fin (finrank ℤ L))) {y : L} (hy : y ≠ 0) :
    1 ≤ ∑ j, ⟪InnerProductSpace.gramSchmidtOrthonormalBasis hE (fun i ↦ φ (x i)) j, φ y⟫_ℝ ^ 2 /
      L.successiveMinimum j := by
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).2⟩
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis hE (fun i ↦ φ (x i))
  set μ : Fin (finrank ℤ L) → ℝ := fun i ↦ L.successiveMinimum i
  have hμ (i : Fin (finrank ℤ L)) : 0 < μ i := by
    simpa [μ] using hL.successiveMinimum_pos i
  have hφy : φ y ≠ 0 := fun h ↦ hy (injective_of_inner_eq hφ (h.trans (map_zero φ).symm))
  have hne : (Finset.univ.filter fun j ↦ ⟪e j, φ y⟫_ℝ ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply hφy
    rw [← e.sum_repr' (φ y)]
    simp_all
  -- `k` is the last index at which `φ y` has a nonzero coordinate.
  set k := (Finset.univ.filter fun j ↦ ⟪e j, φ y⟫_ℝ ≠ 0).max' hne
  have hk : ⟪e k, φ y⟫_ℝ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hzero (j : Fin (finrank ℤ L)) (hj : k < j) : ⟪e j, φ y⟫_ℝ = 0 := by
    by_contra h
    exact (Finset.le_max' _ j (by simp [h])).not_gt hj
  -- Since `e k` is orthogonal to `φ x₀, …, φ x_{k-1}`, `y` is independent of `x₀, …, x_{k-1}`.
  have hind : LinearIndependent ℤ
      (Fin.snoc (fun j : Fin k.val ↦ x (Fin.castLE k.isLt.le j)) y : Fin (k.val + 1) → L) := by
    refine (hx.comp _ (Fin.castLE_injective _)).finSnoc' _ y fun a w hw hsum ↦ ?_
    let f : L →ₗ[ℤ] ℝ := ((innerSL ℝ (e k)).toLinearMap.restrictScalars ℤ).comp φ
    have hfw : f w = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker f)).mpr ?_ hw
      rintro _ ⟨j, rfl⟩
      exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hE
        (fun i ↦ φ (x i)) (i := Fin.castLE k.isLt.le j) (j := k) j.isLt
    have h := congrArg f hsum
    rw [map_add, map_zsmul, hfw, add_zero, map_zero, zsmul_eq_mul] at h
    simpa [f, hk] using h
  have hle := hL.isPosSemidef.successiveMinimum_le_integralNorm_of_linearIndependent k
    (x := fun j ↦ x (Fin.castLE k.isLt.le j)) (fun j ↦ (hnorm _).le) hind
  have hNy : (L.integralNorm y : ℝ) = ∑ j, ⟪e j, φ y⟫_ℝ ^ 2 := by
    rw [integralNorm_apply, ← hφ, real_inner_self_eq_norm_sq, ← e.sum_sq_norm_inner_right]
    simp [Real.norm_eq_abs, sq_abs]
  calc 1 ≤ (∑ j, ⟪e j, φ y⟫_ℝ ^ 2) / μ k := by
        rw [le_div_iff₀ (hμ k), one_mul, ← hNy]
        simpa [μ] using (Int.cast_le (R := ℝ)).mpr hle
    _ = ∑ j, ⟪e j, φ y⟫_ℝ ^ 2 / μ k := Finset.sum_div _ _ _
    _ ≤ ∑ j, ⟪e j, φ y⟫_ℝ ^ 2 / μ j := Finset.sum_le_sum fun j _ ↦ by
        rcases le_or_gt j k with hjk | hjk
        · exact div_le_div_of_nonneg_left (sq_nonneg _) (hμ j)
            (by simpa [μ] using L.monotone_successiveMinimum hjk)
        · simp [hzero j hjk]

/-- Let `φ` carry the form of a positive definite lattice `L` of rank `n` to the inner product of
an `n`-dimensional space `E`. There is a linear map `T : E → E` with `|det T|⁻¹ = √(λ₀ ⋯ λ_{n-1})`
sending every nonzero vector of `φ(L)` outside the open unit ball. In the Gram–Schmidt
orthonormalization `e` of the images of independent vectors attaining the successive minima, it
scales the `j`-th coordinate by `1 / √λⱼ`, so that `T⁻¹(ball 0 1)` is the open ellipsoid
`∑ⱼ ⟪eⱼ, v⟫² / λⱼ < 1`. -/
private lemma exists_linearMap_one_le_norm [FiniteDimensional ℝ E] (hL : L.IsPosDef)
    {φ : L →ₗ[ℤ] E} (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
    (hE : finrank ℝ E = Fintype.card (Fin (finrank ℤ L))) :
    ∃ T : E →ₗ[ℝ] E, LinearMap.det T ≠ 0 ∧
      |(LinearMap.det T)⁻¹| = √(∏ i, (L.successiveMinimum i : ℝ)) ∧
      ∀ y : L, y ≠ 0 → 1 ≤ ‖T (φ y)‖ := by
  classical
  obtain ⟨x, hx, hnorm⟩ :=
    hL.isPosSemidef.exists_linearIndependent_integralNorm_eq_successiveMinimum
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis hE (fun i ↦ φ (x i))
  set μ : Fin (finrank ℤ L) → ℝ := fun i ↦ L.successiveMinimum i
  have hμ (i : Fin (finrank ℤ L)) : 0 < μ i := by
    simpa [μ] using hL.successiveMinimum_pos i
  let T : E →ₗ[ℝ] E := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal fun j ↦ (√(μ j))⁻¹)
  have hdet : LinearMap.det T = ∏ j, (√(μ j))⁻¹ := by
    simp [T, LinearMap.det_toLin, Matrix.det_diagonal]
  have hpos : 0 < ∏ j, √(μ j) := Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (hμ j)
  have hT (v : E) : ‖T v‖ ^ 2 = ∑ j, ⟪e j, v⟫_ℝ ^ 2 / μ j := by
    rw [← e.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : ⟪e j, T v⟫_ℝ = (√(μ j))⁻¹ * ⟪e j, v⟫_ℝ := by
      simp only [T, Matrix.toLin_apply, Matrix.mulVec_diagonal, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact e.orthonormal.inner_right_fintype _ j
    rw [this, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (hμ j).le, inv_mul_eq_div]
  refine ⟨T, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [hdet, Finset.prod_inv_distrib]
    exact inv_ne_zero hpos.ne'
  · rw [hdet, Finset.prod_inv_distrib, inv_inv, abs_of_pos hpos,
      Real.sqrt_prod _ fun j _ ↦ (hμ j).le]
  have h1 := one_le_sum_inner_sq_div_successiveMinimum hL hφ hx hnorm hE hy
  rw [← hT] at h1
  nlinarith [norm_nonneg (T (φ y))]

end SecondTheorem

/-- **Minkowski's second theorem.** The successive minima `λ₀, …, λ_{n-1}` of a positive definite
integral lattice of rank `n` satisfy `(∏ᵢ λᵢ) · πⁿ ≤ 4ⁿ · Γ(n/2 + 1)² · det L`, that is,
`∏ᵢ λᵢ ≤ cₙⁿ · det L` with `cₙ = (4 / π) · Γ(n/2 + 1) ^ (2/n)` the constant of Minkowski's bound for
the minimum. -/
theorem IsPosDef.prod_successiveMinimum_mul_pi_pow_le (hL : L.IsPosDef) :
    (∏ i, (L.successiveMinimum i : ℝ)) * Real.pi ^ finrank ℤ L ≤
      4 ^ finrank ℤ L * Real.Gamma (finrank ℤ L / 2 + 1) ^ 2 * L.determinant := by
  rcases subsingleton_or_nontrivial L with hL0 | hL0
  · have hn : finrank ℤ L = 0 := finrank_zero_of_subsingleton
    have : IsEmpty (Fin (finrank ℤ L)) := by rw [hn]; infer_instance
    rw [Finset.univ_eq_empty, Finset.prod_empty, hn]
    simpa [Real.Gamma_one] using (Int.cast_le (R := ℝ)).mpr hL.determinant_pos
  set n := finrank ℤ L
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp hL).2⟩
  obtain ⟨φ, hφ, hspan⟩ := hL.exists_realization
  set E := EuclideanSpace ℝ (Fin n)
  have hE : finrank ℝ E = n := by simp [E]
  have : Nontrivial E := by
    rw [← finrank_pos_iff (R := ℝ), hE]
    exact finrank_pos
  set Γ := Real.Gamma (n / 2 + 1)
  have hΓ : 0 < Γ := Real.Gamma_pos_of_pos (by positivity)
  set P := ∏ i, (L.successiveMinimum i : ℝ)
  have hμ (i : Fin n) : (0 : ℝ) < L.successiveMinimum i := by
    exact_mod_cast hL.successiveMinimum_pos i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hμ i
  -- The open ellipsoid `T⁻¹(ball 0 1)` has volume `√P` times that of the unit ball and contains
  -- no nonzero vector of `φ(L)`.
  obtain ⟨T, hT0, hTdet, hT⟩ := exists_linearMap_one_le_norm hL hφ (by simp)
  by_contra! h
  -- Suppose the bound fails. Then the ellipsoid has volume larger than `2ⁿ √(det L)`.
  have hball : 2 ^ n * √(L.determinant : ℝ) < √P * (√Real.pi ^ n / Γ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hΓ]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have hr : (√P * √Real.pi ^ n) ^ 2 = P * Real.pi ^ n := by
      calc (√P * √Real.pi ^ n) ^ 2 = √P ^ 2 * (√Real.pi ^ 2) ^ n := by ring
        _ = P * Real.pi ^ n := by rw [Real.sq_sqrt hP.le, Real.sq_sqrt Real.pi_pos.le]
    have hl : (2 ^ n * √(L.determinant : ℝ) * Γ) ^ 2 = 4 ^ n * Γ ^ 2 * L.determinant := by
      have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      rw [h4, mul_pow, mul_pow, Real.sq_sqrt (by exact_mod_cast hL.determinant_pos.le)]
      ring
    rw [hr, hl]
    exact h
  have hvol : ENNReal.ofReal (2 ^ finrank ℝ E * √(L.determinant : ℝ)) <
      volume (T ⁻¹' Metric.ball 0 1) := by
    rw [Measure.addHaar_preimage_linearMap _ hT0, hTdet, InnerProductSpace.volume_ball, hE,
      ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_lt_ofReal_iff ((by positivity : (0 : ℝ) ≤ _).trans_lt hball)]
    exact hball
  -- The convex body theorem then gives a nonzero lattice vector in the ellipsoid, which is
  -- impossible.
  obtain ⟨y, hy, hyK⟩ := exists_ne_zero_mem_of_two_pow_mul_sqrt_determinant_lt hφ hspan
    (fun v hv ↦ by simpa using hv) ((convex_ball 0 1).linear_preimage T) hvol
  exact (hT y hy).not_gt (by simpa using hyK)

/-- **Minkowski's bound for the minimum, without roots.** A positive definite integral lattice of
rank `n` satisfies `(min L)ⁿ · πⁿ ≤ 4ⁿ · Γ(n/2 + 1)² · det L`. -/
theorem IsPosDef.minimum_pow_mul_pi_pow_le (hL : L.IsPosDef) :
    (L.minimum : ℝ) ^ finrank ℤ L * Real.pi ^ finrank ℤ L ≤
      4 ^ finrank ℤ L * Real.Gamma (finrank ℤ L / 2 + 1) ^ 2 * L.determinant := by
  refine le_trans ?_ hL.prod_successiveMinimum_mul_pi_pow_le
  gcongr
  -- Every successive minimum is at least the first one, which is the minimum.
  rw [← Fin.prod_const]
  refine Finset.prod_le_prod (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  rw [← hL.isPosSemidef.successiveMinimum_zero i.pos]
  exact_mod_cast L.monotone_successiveMinimum (Nat.zero_le i.val)

/-- **Minkowski's bound for the minimum.** A positive definite integral lattice of rank `n`
satisfies `min L ≤ (4 / π) · Γ(n/2 + 1) ^ (2/n) · (det L) ^ (1/n)`. -/
theorem IsPosDef.minimum_le_mul_determinant_rpow (hL : L.IsPosDef) :
    (L.minimum : ℝ) ≤ 4 / Real.pi * Real.Gamma (finrank ℤ L / 2 + 1) ^ (2 / finrank ℤ L : ℝ) *
      (L.determinant : ℝ) ^ (1 / finrank ℤ L : ℝ) := by
  set n := finrank ℤ L
  have hdet : (0 : ℝ) ≤ L.determinant := by exact_mod_cast hL.determinant_pos.le
  have key := hL.minimum_pow_mul_pi_pow_le
  set Γ := Real.Gamma (n / 2 + 1)
  have hΓ : 0 ≤ Γ := (Real.Gamma_pos_of_pos (by positivity)).le
  rcases subsingleton_or_nontrivial L with hL0 | hL0
  · rw [minimum_eq_zero_of_subsingleton, Nat.cast_zero]
    positivity
  have hn : n ≠ 0 := finrank_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  -- The analytic identities: the `n`-th powers of the two real powers.
  have hΓn : (Γ ^ (2 / n : ℝ)) ^ n = Γ ^ 2 := by
    rw [← Real.rpow_mul_natCast hΓ, div_mul_cancel₀ _ hn', Real.rpow_two]
  have hdetn : ((L.determinant : ℝ) ^ (1 / n : ℝ)) ^ n = L.determinant := by
    rw [← Real.rpow_mul_natCast hdet, div_mul_cancel₀ _ hn', Real.rpow_one]
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rw [mul_pow, mul_pow, div_pow, hΓn, hdetn]
  field_simp
  exact key

end TauCeti.IntegralLattice
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.MinkowskiSecond -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/







/-!
# Minkowski's second theorem for a weighted sum of squares

Let `B : Matrix (Fin n) (Fin n) ℤ` have nonzero determinant and let `w : Fin n → ℕ` be positive
weights. The lattice of the vectors `B *ᵥ c` with `c : Fin n → ℤ`, with the norm
`x ↦ ∑ j, w j * x j ^ 2`, is a positive definite integral lattice of determinant
`B.det ^ 2 * ∏ j, w j`. Minkowski's second theorem, in the form proved in the Tau Ceti library,
gives `n` linearly independent vectors of this lattice whose norms have product at most
`2 ^ n * n ! * (B.det ^ 2 * ∏ j, w j)`.

The main result is `exists_linearIndependent_prod_weightedNorm_le`.
-/



namespace ChangFreimanRuzsa

open Matrix Module TauCeti
open scoped Nat

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℕ}

/-- The Gram matrix `Bᵀ * diagonal w * B` of the columns of `B` for the form
`x ↦ ∑ j, w j * x j ^ 2`. -/
private def weightedGram (B : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Bᵀ * diagonal (fun j ↦ (w j : ℤ)) * B

private lemma weightedGram_isSymm (B : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ) :
    (weightedGram B w).IsSymm := by
  simp [Matrix.IsSymm, weightedGram, Matrix.mul_assoc]

private lemma dotProduct_weightedGram_mulVec (c : Fin n → ℤ) :
    c ⬝ᵥ weightedGram B w *ᵥ c = ∑ j, (w j : ℤ) * (B *ᵥ c) j ^ 2 := by
  rw [weightedGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    dotProduct]
  congr with j
  rw [mulVec_diagonal]
  ring

private lemma posDef_weightedGram (hB : B.det ≠ 0) (hw : ∀ j, 0 < w j) :
    ((weightedGram B w).map (Int.castRingHom ℚ)).PosDef := by
  have hmap : (weightedGram B w).map (Int.castRingHom ℚ) = (B.map (Int.castRingHom ℚ))ᴴ *
      diagonal (fun j ↦ (w j : ℚ)) * B.map (Int.castRingHom ℚ) := by
    rw [weightedGram, Matrix.map_mul, Matrix.map_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_map, diagonal_map (map_zero _)]
    simp
  rw [hmap]
  exact (PosDef.diagonal (by simpa using hw)).conjTranspose_mul_mul_same
    (mulVec_injective_of_det_ne_zero (by simpa [← Int.cast_det] using hB))

/-- The lattice `ℤ ^ n` with the form `c ↦ ∑ j, w j * (B *ᵥ c) j ^ 2`. -/
private noncomputable def weightedLattice (B : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ) :
    IntegralLattice (Fin n → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin n)) (weightedGram B w) (weightedGram_isSymm B w)

private lemma determinant_weightedLattice :
    (weightedLattice B w).determinant = B.det ^ 2 * ∏ j, (w j : ℤ) := by
  rw [weightedLattice, IntegralLattice.determinant_ofGramMatrix, weightedGram, det_mul, det_mul,
    det_transpose, det_diagonal]
  ring

/-- The basis of `weightedLattice B w` given by the standard basis of `ℤ ^ n`. -/
private noncomputable def weightedBasis (B : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ) :
    Basis (Fin n) ℤ (weightedLattice B w) :=
  IntegralLattice.ofGramMatrix.basis _ _ _

/-- The vector `B *ᵥ c`, where `c` is the coordinate vector of a point of `weightedLattice B w` in
the basis `weightedBasis B w`. -/
private noncomputable def weightedVec (B : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ) :
    weightedLattice B w →ₗ[ℤ] (Fin n → ℤ) :=
  B.mulVecLin ∘ₗ (weightedBasis B w).equivFun.toLinearMap

private lemma weightedVec_injective (hB : B.det ≠ 0) :
    Function.Injective (weightedVec B w) :=
  (mulVec_injective_of_det_ne_zero hB).comp (weightedBasis B w).equivFun.injective

private lemma integralNorm_weightedLattice (y : weightedLattice B w) :
    (weightedLattice B w).integralNorm y = ∑ j, (w j : ℤ) * weightedVec B w y j ^ 2 := by
  have hform : (weightedLattice B w).integralForm =
      Matrix.toBilin (weightedBasis B w) (weightedGram B w) := by
    rw [← IntegralLattice.gramMatrix_ofGramMatrix (Pi.basisFun ℚ (Fin n)) (weightedGram B w)
      (weightedGram_isSymm B w), IntegralLattice.gramMatrix_eq_toMatrix]
    exact (Matrix.toBilin_toMatrix _ _).symm
  rw [IntegralLattice.integralNorm_apply, hform, Matrix.toBilin_apply]
  refine .trans ?_ (dotProduct_weightedGram_mulVec ((weightedBasis B w).equivFun y))
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- `Gamma (n / 2 + 1) ^ 2 ≤ n !`, by the log-convexity of `Gamma` between `1` and `n + 1`. -/
private lemma gamma_sq_le_factorial (n : ℕ) : Real.Gamma (n / 2 + 1) ^ 2 ≤ n ! := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := n + 1)
    (a := 1 / 2) (b := 1 / 2) one_pos (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [(by ring : (1 : ℝ) / 2 * 1 + 1 / 2 * (n + 1) = n / 2 + 1), Real.Gamma_one, Real.one_rpow,
    one_mul, Real.Gamma_nat_eq_factorial, ← Real.sqrt_eq_rpow] at h
  exact (pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity)).le h 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

/-- The constant `4 ^ n * Gamma (n / 2 + 1) ^ 2 / π ^ n` of Minkowski's second theorem is at most
`2 ^ n * n !`. -/
private lemma le_of_mul_pi_pow_le {P Δ : ℝ} (hP : 0 ≤ P) (hΔ : 0 ≤ Δ)
    (h : P * Real.pi ^ n ≤ 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * Δ) : P ≤ 2 ^ n * n ! * Δ := by
  refine le_of_mul_le_mul_left ?_ (pow_pos zero_lt_two n)
  calc 2 ^ n * P ≤ Real.pi ^ n * P := by gcongr; exact Real.two_le_pi
    _ ≤ 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * Δ := by linarith
    _ ≤ 4 ^ n * n ! * Δ := by gcongr; exact gamma_sq_le_factorial n
    _ = 2 ^ n * (2 ^ n * n ! * Δ) := by rw [(by norm_num : (4 : ℝ) = 2 * 2), mul_pow]; ring

/-- **Minkowski's second theorem** for the lattice of the vectors `B *ᵥ c` with `c : Fin n → ℤ`
and the norm `x ↦ ∑ j, w j * x j ^ 2`. There are `n` linearly independent lattice vectors whose
norms have product at most `2 ^ n * n ! * (B.det ^ 2 * ∏ j, w j)`. -/
lemma exists_linearIndependent_prod_weightedNorm_le (hB : B.det ≠ 0) (hw : ∀ j, 0 < w j) :
    ∃ v : Fin n → Fin n → ℤ, LinearIndependent ℤ v ∧ (∀ i, ∃ c, B *ᵥ c = v i) ∧
      ∏ i, ∑ j, (w j : ℝ) * v i j ^ 2 ≤ 2 ^ n * n ! * ((B.det : ℝ) ^ 2 * ∏ j, (w j : ℝ)) := by
  set L := weightedLattice B w
  have hL : L.IsPosDef :=
    (IntegralLattice.isPosDef_ofGramMatrix_iff _ _ _).mpr (posDef_weightedGram hB hw)
  have hn : finrank ℤ L = n := by simpa using finrank_eq_card_basis (weightedBasis B w)
  obtain ⟨x, hx, hnorm⟩ :=
    hL.isPosSemidef.exists_linearIndependent_integralNorm_eq_successiveMinimum
  refine ⟨fun i ↦ weightedVec B w (x (finCongr hn.symm i)), ?_, fun i ↦ ⟨_, rfl⟩, ?_⟩
  · exact (hx.comp _ (finCongr hn.symm).injective).map' _
      (LinearMap.ker_eq_bot.mpr (weightedVec_injective hB))
  · have hprod : ∏ i, (L.successiveMinimum i : ℝ) =
        ∏ i, ∑ j, (w j : ℝ) * weightedVec B w (x (finCongr hn.symm i)) j ^ 2 := by
      rw [← (finCongr hn.symm).prod_comp]
      congr with i
      exact_mod_cast (hnorm _).symm.trans (integralNorm_weightedLattice _)
    have hmink := hL.prod_successiveMinimum_mul_pi_pow_le
    rw [hprod, determinant_weightedLattice] at hmink
    simp only [hn] at hmink
    exact_mod_cast le_of_mul_pi_pow_le (by positivity) (by positivity) hmink

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.BogolyubovRuzsa.BohrSet -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/










/-!
# A large progression inside a Bohr set

This file shows that the Bohr set `{x | ∀ ψ ∈ Δ, ‖1 - ψ x‖ ≤ ε}` of a finite set `Δ` of characters
of `ZMod q`, as in `ChangFreimanRuzsa.BogolyubovRuzsa.Fourier`, contains a proper progression of
comparable size.

Writing the `j`-th character as `x ↦ exp (2 * π * I * r j * x / q)`, the chord width is controlled
by integer representatives of the products `r j * x`, so the construction is carried out for the
lattice `freqLattice r` of the vectors `v : Fin (k + 1) → ℤ` with `(v j.succ : ZMod q) = r j * v 0`,
inside the box `freqBox q D` of half-width `q` in the first coordinate and `D` in the others.

- `exists_linearIndependent_isShort_freqLattice`: Minkowski's second theorem for the lattice and
  the ellipsoid inscribed in the box gives `k + 1` independent lattice vectors `v i`, with `v i`
  in the `t i`-dilate of the box and `∏ i, t i ≤ q ^ (k - 1) / D ^ k` up to a dimensional factor.
- The progression `freqGAP q v t` is generated by the first coordinates `v i 0`, with the
  coefficient `n i` of `v i` satisfying `|n i| ≤ L i` for `L i = ⌊1 / (4 * (k + 1) * t i)⌋₊`.
  Every combination with `|n i| ≤ 2 * L i` lies in half the box
  (`two_mul_abs_sum_zsmul_le`). This puts the progression in the Bohr set
  (`exists_intCast_eq_mul_of_mem_freqGAP`), and it makes the progression proper because the first
  coordinate cannot wrap around modulo `q` (`proper_freqGAP`).
- The size of the progression follows from the bound on `∏ i, t i`
  (`one_le_prod_coeffBound_mul`).

## Main statements

* `exists_proper_gap_forall_exists_intCast_eq_mul`: the arithmetic formulation.
* `exists_proper_gap_chordSet`: the chord-width formulation.

The modulus `q` need not be prime: the lattice has index `q ^ k` in `ℤ ^ (k + 1)` for every `q`.
-/



namespace ChangFreimanRuzsa

open scoped Pointwise Nat

noncomputable section

section FrequencyLattice

variable {q k : ℕ}

/-- The homomorphism measuring the failure of an integer vector `v` to satisfy the congruences
`(v j.succ : ZMod q) = r j * v 0`. -/
def freqHom (r : Fin k → ZMod q) : (Fin (k + 1) → ℤ) →+ (Fin k → ZMod q) where
  toFun v j := ((v j.succ : ℤ) : ZMod q) - r j * ((v 0 : ℤ) : ZMod q)
  map_zero' := by
    funext j
    simp
  map_add' u v := by
    funext j
    simp only [Pi.add_apply]
    push_cast
    ring

/-- The lattice of integer vectors whose frequency coordinates represent the corresponding
multiples of the first coordinate. -/
def freqLattice (r : Fin k → ZMod q) : AddSubgroup (Fin (k + 1) → ℤ) := (freqHom r).ker

lemma mem_freqLattice {r : Fin k → ZMod q} {v : Fin (k + 1) → ℤ} :
    v ∈ freqLattice r ↔ ∀ j, ((v j.succ : ℤ) : ZMod q) = r j * ((v 0 : ℤ) : ZMod q) := by
  simp [freqLattice, AddMonoidHom.mem_ker, funext_iff, freqHom, sub_eq_zero]

/-- The box measuring the lattice: a whole period in the first coordinate and the allowed
frequency width in the others. -/
def freqBox (q D : ℕ) : Fin (k + 1) → ℕ := Fin.cases q fun _ ↦ D

@[simp] lemma freqBox_zero (q D : ℕ) : freqBox (k := k) q D 0 = q := rfl

@[simp] lemma freqBox_succ (q D : ℕ) (j : Fin k) : freqBox q D j.succ = D := rfl

/-- The matrix whose columns `Fin.cons 1 fun j ↦ (r j).val` and `Pi.single j.succ q` span the
frequency lattice. -/
def freqMatrix (r : Fin k → ZMod q) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦ Fin.cases (motive := fun _ ↦ ℤ) (if j = 0 then 1 else 0)
    (fun i' ↦ if j = 0 then ((r i').val : ℤ) else if j = i'.succ then (q : ℤ) else 0) i

lemma freqMatrix_mulVec_zero (r : Fin k → ZMod q) (c : Fin (k + 1) → ℤ) :
    (freqMatrix r).mulVec c 0 = c 0 := by
  simp [freqMatrix, Matrix.mulVec, dotProduct]

lemma freqMatrix_mulVec_succ (r : Fin k → ZMod q) (c : Fin (k + 1) → ℤ) (j : Fin k) :
    (freqMatrix r).mulVec c j.succ = ((r j).val : ℤ) * c 0 + q * c j.succ := by
  simp [freqMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.succ_ne_zero]

lemma freqMatrix_mulVec_mem [NeZero q] (r : Fin k → ZMod q) (c : Fin (k + 1) → ℤ) :
    (freqMatrix r).mulVec c ∈ freqLattice r := by
  rw [mem_freqLattice]
  intro j
  rw [freqMatrix_mulVec_zero, freqMatrix_mulVec_succ]
  simp

lemma det_freqMatrix (r : Fin k → ZMod q) : (freqMatrix r).det = (q : ℤ) ^ k := by
  rw [Matrix.det_of_isLowerTriangular, Fin.prod_univ_succ]
  · simp [freqMatrix]
  · intro i j hij
    have hj : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
    have hji : j ≠ i := fun h ↦ lt_irrefl _ (h ▸ hij)
    induction i using Fin.cases with
    | zero => simp [freqMatrix, hj]
    | succ i => simp [freqMatrix, hj, hji]

/-- The weights of the ellipsoid inscribed in the frequency box: `D ^ 2` in the first coordinate
and `q ^ 2` in the others. -/
def freqWeight (q D : ℕ) : Fin (k + 1) → ℕ := Fin.cases (D ^ 2) fun _ ↦ q ^ 2

lemma freqWeight_pos {D : ℕ} (hq : 0 < q) (hD : 0 < D) (i : Fin (k + 1)) :
    0 < freqWeight q D i :=
  Fin.cases (pow_pos hD 2) (fun _ ↦ pow_pos hq 2) i

lemma freqWeight_mul_sq (q D : ℕ) (i : Fin (k + 1)) :
    freqWeight q D i * freqBox q D i ^ 2 = (q * D) ^ 2 := by
  induction i using Fin.cases with
  | zero => simp [freqWeight, freqBox, mul_pow, mul_comm]
  | succ i => simp [freqWeight, freqBox, mul_pow]

lemma prod_freqWeight (q D : ℕ) : ∏ i, freqWeight (k := k) q D i = D ^ 2 * (q ^ 2) ^ k := by
  simp [Fin.prod_univ_succ, freqWeight]

/-- The dilation `√(∑ j, freqWeight q D j * v j ^ 2) / (q * D)` of the frequency box that the
ellipsoid norm of `v` certifies. -/
def freqDilation (q D : ℕ) (v : Fin (k + 1) → ℤ) : ℝ :=
  √(∑ j, (freqWeight q D j : ℝ) * (v j : ℝ) ^ 2) / (q * D)

lemma freqDilation_pos {D : ℕ} (hq : 0 < q) (hD : 0 < D) {v : Fin (k + 1) → ℤ} (hv : v ≠ 0) :
    0 < freqDilation q D v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  refine div_pos (Real.sqrt_pos.mpr ?_) (by positivity)
  refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨j, Finset.mem_univ j, ?_⟩
  exact mul_pos (by exact_mod_cast freqWeight_pos hq hD j)
    (sq_pos_of_ne_zero (by exact_mod_cast hj))

lemma isShort_freqDilation {D : ℕ} (hq : 0 < q) (hD : 0 < D) (v : Fin (k + 1) → ℤ) :
    IsShort (freqBox q D) (freqDilation q D v) v := by
  intro j
  have hqD : (0 : ℝ) < q * D := by positivity
  rw [freqDilation, div_mul_eq_mul_div, le_div_iff₀ hqD, ← abs_of_pos hqD, ← abs_mul,
    ← Real.sqrt_sq (Nat.cast_nonneg (freqBox q D j)), ← Real.sqrt_mul' _ (sq_nonneg _)]
  apply Real.abs_le_sqrt
  rw [mul_pow, ← (by exact_mod_cast freqWeight_mul_sq q D j :
      (freqWeight q D j : ℝ) * (freqBox q D j : ℝ) ^ 2 = ((q : ℝ) * D) ^ 2), ← mul_assoc,
    mul_comm ((v j : ℝ) ^ 2)]
  gcongr
  exact Finset.single_le_sum (f := fun i ↦ (freqWeight q D i : ℝ) * (v i : ℝ) ^ 2)
    (fun i _ ↦ by positivity) (Finset.mem_univ j)

/-- The dimensional factor of Minkowski's second theorem is absorbed by
`(4 * (k + 1)) ^ (2 * (k + 1))`. -/
lemma two_pow_mul_factorial_le (k : ℕ) :
    2 ^ (k + 1) * (k + 1)! * (2 ^ k) ^ 2 ≤ ((4 * (k + 1)) ^ (k + 1)) ^ 2 := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _))
    (?_ : (2 ^ k) ^ 2 ≤ 4 ^ (k + 1))).trans ?_
  · rw [← pow_mul, (by norm_num : 4 = 2 ^ 2), ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by grind)
  · rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm (k + 1), pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _

/-- Minkowski's bound for the frequency lattice, in terms of the dilations of its vectors. -/
lemma mul_prod_freqDilation_le {D : ℕ} (hq : 0 < q) (hD : 0 < D)
    {v : Fin (k + 1) → Fin (k + 1) → ℤ}
    (h : ∏ i, ∑ j, (freqWeight q D j : ℝ) * v i j ^ 2 ≤
      2 ^ (k + 1) * (k + 1)! * (((q : ℝ) ^ k) ^ 2 * ∏ j, (freqWeight (k := k) q D j : ℝ))) :
    q * (D + 1 : ℝ) ^ k * ∏ i, freqDilation q D (v i) ≤
      (4 * (k + 1 : ℝ)) ^ (k + 1) * (q : ℝ) ^ k := by
  have hD1 : (D + 1 : ℝ) ^ k ≤ 2 ^ k * D ^ k := by
    rw [← mul_pow]
    gcongr
    linarith [(Nat.one_le_cast (α := ℝ)).mpr hD]
  rw [(by exact_mod_cast prod_freqWeight q D : ∏ j, (freqWeight (k := k) q D j : ℝ) =
    D ^ 2 * (q ^ 2) ^ k)] at h
  simp only [freqDilation]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [Finset.prod_div_distrib, ← Real.sqrt_prod _ (fun i _ ↦ by positivity), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← mul_div_assoc, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  calc ((q : ℝ) * (D + 1 : ℝ) ^ k) ^ 2 * ∏ i, ∑ j, (freqWeight q D j : ℝ) * v i j ^ 2
      ≤ ((q : ℝ) * (2 ^ k * D ^ k)) ^ 2 *
          (2 ^ (k + 1) * (k + 1)! * (((q : ℝ) ^ k) ^ 2 * (D ^ 2 * (q ^ 2) ^ k))) := by gcongr
    _ = 2 ^ (k + 1) * (k + 1)! * (2 ^ k) ^ 2 * ((q : ℝ) ^ (4 * k + 2) * (D : ℝ) ^ (2 * k + 2)) := by
        ring
    _ ≤ ((4 * (k + 1 : ℝ)) ^ (k + 1)) ^ 2 * ((q : ℝ) ^ (4 * k + 2) * (D : ℝ) ^ (2 * k + 2)) := by
        gcongr
        exact_mod_cast two_pow_mul_factorial_le k
    _ = _ := by ring

/-- Minkowski's second theorem for the frequency lattice: there are `k + 1` independent lattice
vectors `v i`, each in the `t i`-dilate of the box, with
`q * (D + 1) ^ k * ∏ i, t i ≤ (4 * (k + 1)) ^ (k + 1) * q ^ k`. -/
lemma exists_linearIndependent_isShort_freqLattice [NeZero q] (r : Fin k → ZMod q) {D : ℕ}
    (hD : 0 < D) :
    ∃ (v : Fin (k + 1) → Fin (k + 1) → ℤ) (t : Fin (k + 1) → ℝ), LinearIndependent ℤ v ∧
      (∀ i, v i ∈ freqLattice r) ∧ (∀ i, 0 < t i) ∧ (∀ i, IsShort (freqBox q D) (t i) (v i)) ∧
      q * (D + 1 : ℝ) ^ k * ∏ i, t i ≤ (4 * (k + 1 : ℝ)) ^ (k + 1) * (q : ℝ) ^ k := by
  have hq := q.pos_of_neZero
  obtain ⟨v, hv, hmem, hprod⟩ := exists_linearIndependent_prod_weightedNorm_le
    (by simp [det_freqMatrix, NeZero.ne q] : (freqMatrix r).det ≠ 0) (freqWeight_pos hq hD)
  refine ⟨v, fun i ↦ freqDilation q D (v i), hv, ?_, fun i ↦ freqDilation_pos hq hD (hv.ne_zero i),
    fun i ↦ isShort_freqDilation hq hD (v i), mul_prod_freqDilation_le hq hD ?_⟩
  · intro i
    obtain ⟨c, hc⟩ := hmem i
    exact hc ▸ freqMatrix_mulVec_mem r c
  · rw [det_freqMatrix] at hprod
    exact_mod_cast hprod

end FrequencyLattice

/-! ## Combinations of short vectors -/

section ShortCombination

variable {d : ℕ}

/-- A combination `∑ i, n i • v i` of vectors `v i` in the `t i`-dilates of a box lies in the
`c`-dilate of the box when `∑ i, |n i| * t i ≤ c`. -/
lemma isShort_sum_zsmul {ι : Type*} [Fintype ι] {L : Fin d → ℕ} {t : ι → ℝ} {v : ι → Fin d → ℤ}
    (hv : ∀ i, IsShort L (t i) (v i)) {n : ι → ℤ} {c : ℝ} (hn : ∑ i, |(n i : ℝ)| * t i ≤ c) :
    IsShort L c (∑ i, n i • v i) := by
  intro j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun i ↦ |(n i : ℝ)| * t i * L j) ?_).trans ?_
  · intro i _
    rw [abs_mul, mul_assoc]
    gcongr
    exact hv i j
  · rw [← Finset.sum_mul]
    gcongr

/-- The coefficient bounds `⌊1 / (4 * d * t i)⌋₊` attached to dilations `t : Fin d → ℝ`. -/
def coeffBound (t : Fin d → ℝ) (i : Fin d) : ℕ := ⌊1 / (4 * d * t i)⌋₊

/-- Coefficients with `|n i| ≤ 2 * coeffBound t i` satisfy `∑ i, |n i| * t i ≤ 1 / 2`. -/
lemma sum_abs_mul_le_half {t : Fin d → ℝ} (ht : ∀ i, 0 < t i) {n : Fin d → ℤ}
    (hn : ∀ i, |n i| ≤ 2 * coeffBound t i) : ∑ i, |(n i : ℝ)| * t i ≤ 1 / 2 := by
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 / (2 * d) : ℝ)) ?_).trans ?_
  · intro i _
    have hti := ht i
    have hd : 0 < d := i.pos
    have hL : (coeffBound t i : ℝ) * (4 * d * t i) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right
      (by exact_mod_cast hn i : |(n i : ℝ)| ≤ 2 * coeffBound t i)
      (by positivity : (0 : ℝ) ≤ t i * (2 * d))]
  · rcases d.eq_zero_or_pos with rfl | hd
    · simp
    · simp [field]

/-- If `v i` lies in the `t i`-dilate of a box of half-widths `L` and
`|n i| ≤ 2 * coeffBound t i`, then `∑ i, n i • v i` lies in half the box. -/
lemma two_mul_abs_sum_zsmul_le {L : Fin d → ℕ} {t : Fin d → ℝ} {v : Fin d → Fin d → ℤ}
    (hv : ∀ i, IsShort L (t i) (v i)) (ht : ∀ i, 0 < t i) {n : Fin d → ℤ}
    (hn : ∀ i, |n i| ≤ 2 * coeffBound t i) (j : Fin d) : 2 * |(∑ i, n i • v i) j| ≤ L j := by
  exact_mod_cast (by linarith [isShort_sum_zsmul hv (sum_abs_mul_le_half ht hn) j] :
    2 * |(((∑ i, n i • v i) j : ℤ) : ℝ)| ≤ L j)

/-- A real number `z` is at most `2 * ⌊z⌋₊ + 1`, so there are at least `z` integers `n` with
`|n| ≤ ⌊z⌋₊`, also when `z < 1`. -/
lemma le_two_mul_floor_add_one (z : ℝ) : z ≤ 2 * ⌊z⌋₊ + 1 := by
  rcases le_or_gt z 1 with hle | hlt
  · linarith [Nat.cast_nonneg (α := ℝ) ⌊z⌋₊]
  · linarith [Nat.lt_floor_add_one z]

/-- The coefficient bounds of `t` satisfy `1 ≤ ∏ i, (2 * coeffBound t i + 1) * (4 * d * t i)`. -/
lemma one_le_prod_coeffBound_mul {t : Fin d → ℝ} (ht : ∀ i, 0 < t i) :
    1 ≤ ∏ i, (2 * coeffBound t i + 1 : ℝ) * (4 * d * t i) := by
  apply Finset.one_le_prod
  intro i _
  have hti := ht i
  have hd : 0 < d := i.pos
  rw [← div_le_iff₀ (by positivity)]
  exact le_two_mul_floor_add_one _

end ShortCombination

/-! ## The progression -/

section FrequencyGAP

variable {q k : ℕ} {r : Fin k → ZMod q} {D : ℕ} {v : Fin (k + 1) → Fin (k + 1) → ℤ}
  {t : Fin (k + 1) → ℝ}

/-- The symmetric progression in `ZMod q` whose steps are the first coordinates `v i 0` and whose
coefficient bounds are `coeffBound t`. -/
def freqGAP (q : ℕ) (v : Fin (k + 1) → Fin (k + 1) → ℤ) (t : Fin (k + 1) → ℝ) :
    GAP (ZMod q) :=
  symmetricGAP (fun i ↦ ((v i 0 : ℤ) : ZMod q)) (coeffBound t)

lemma stepsHom_intCast_apply_zero (q : ℕ) (v : Fin (k + 1) → Fin (k + 1) → ℤ)
    (n : Fin (k + 1) → ℤ) :
    stepsHom (fun i ↦ ((v i 0 : ℤ) : ZMod q)) n = (((∑ i, n i • v i) 0 : ℤ) : ZMod q) := by
  simp [stepsHom_apply, Finset.sum_apply]

/-- A vector of the frequency lattice in half the frequency box whose first coordinate is
divisible by `q` is zero when `D ≤ q`. -/
lemma eq_zero_of_mem_freqLattice [NeZero q] (hDq : D ≤ q) {y : Fin (k + 1) → ℤ}
    (hy : y ∈ freqLattice r) (hbox : ∀ j, 2 * |y j| ≤ freqBox q D j)
    (h0 : ((y 0 : ℤ) : ZMod q) = 0) : y = 0 := by
  have hq : (0 : ℤ) < q := by exact_mod_cast q.pos_of_neZero
  have hy0 : y 0 = 0 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    (by grind [hbox 0, freqBox_zero])
  funext j
  induction j using Fin.cases with
  | zero => exact hy0
  | succ j =>
    refine Int.eq_zero_of_abs_lt_dvd (m := q) ?_ (by grind [hbox j.succ, freqBox_succ])
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, mem_freqLattice.mp hy j, hy0]
    simp

/-- The steps of `freqGAP q v t` admit no nonzero relation with coefficients in the doubled
range. -/
lemma apply_eq_zero_of_stepsHom_eq_zero [NeZero q] (hDq : D ≤ q) (hv : LinearIndependent ℤ v)
    (hmem : ∀ i, v i ∈ freqLattice r) (ht : ∀ i, 0 < t i)
    (hshort : ∀ i, IsShort (freqBox q D) (t i) (v i)) (n : Fin (k + 1) → ℤ)
    (hn : ∀ i, |n i| ≤ 2 * coeffBound t i)
    (hzero : stepsHom (fun i ↦ ((v i 0 : ℤ) : ZMod q)) n = 0) (i : Fin (k + 1)) : n i = 0 := by
  apply Fintype.linearIndependent_iff.mp hv n _ i
  refine eq_zero_of_mem_freqLattice hDq
    (AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (hmem i) _)
    (two_mul_abs_sum_zsmul_le hshort ht hn) ?_
  rwa [← stepsHom_intCast_apply_zero]

/-- The progression `freqGAP q v t` is proper. -/
lemma proper_freqGAP [NeZero q] (hDq : D ≤ q) (hv : LinearIndependent ℤ v)
    (hmem : ∀ i, v i ∈ freqLattice r) (ht : ∀ i, 0 < t i)
    (hshort : ∀ i, IsShort (freqBox q D) (t i) (v i)) : (freqGAP q v t).Proper :=
  proper_symmetricGAP (apply_eq_zero_of_stepsHom_eq_zero hDq hv hmem ht hshort)

/-- Every element `y` of `freqGAP q v t` satisfies `(a : ZMod q) = r j * y` for an integer `a`
with `|a| ≤ D`. -/
lemma exists_intCast_eq_mul_of_mem_freqGAP [NeZero q] (hmem : ∀ i, v i ∈ freqLattice r)
    (ht : ∀ i, 0 < t i) (hshort : ∀ i, IsShort (freqBox q D) (t i) (v i)) {y : ZMod q}
    (hy : y ∈ (freqGAP q v t).toFinset) (j : Fin k) :
    ∃ a : ℤ, (a : ZMod q) = r j * y ∧ |a| ≤ D := by
  obtain ⟨n, hn, rfl⟩ := exists_coeff_of_mem_symmetricGAP hy
  refine ⟨(∑ i, n i • v i) j.succ, ?_, ?_⟩
  · rw [mem_freqLattice.mp (AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _ (hmem i) _) j]
    exact congr_arg _ (stepsHom_intCast_apply_zero q v n).symm
  · grind [two_mul_abs_sum_zsmul_le hshort ht (fun i ↦ (hn i).trans (by grind)) j.succ,
      freqBox_succ]

end FrequencyGAP

/-- For frequencies `r : Fin k → ZMod q` and a width `D` with `0 < D ≤ q`, there is a proper
progression of dimension at most `k + 1` all of whose elements `y` satisfy `(a : ZMod q) = r j * y`
for integers `a` with `|a| ≤ D`, and whose size is at least `q * ((D + 1) / q) ^ k` up to the
factor `(4 * (k + 1)) ^ (2 * (k + 1))`. -/
lemma exists_proper_gap_forall_exists_intCast_eq_mul {q k : ℕ} [NeZero q] (r : Fin k → ZMod q)
    {D : ℕ} (hD : 0 < D) (hDq : D ≤ q) :
    ∃ Q : GAP (ZMod q), Q.Proper ∧ Q.dim ≤ k + 1 ∧
      (∀ y ∈ Q.toFinset, ∀ j, ∃ a : ℤ, (a : ZMod q) = r j * y ∧ |a| ≤ D) ∧
      q * (D + 1 : ℝ) ^ k ≤ (4 * (k + 1 : ℝ)) ^ (2 * (k + 1)) * q ^ k * Q.toFinset.card := by
  obtain ⟨v, t, hv, hmem, ht, hshort, hprod⟩ := exists_linearIndependent_isShort_freqLattice r hD
  refine ⟨freqGAP q v t, proper_freqGAP hDq hv hmem ht hshort, dim_symmetricGAP_le,
    fun y hy j ↦ exists_intCast_eq_mul_of_mem_freqGAP hmem ht hshort hy j, ?_⟩
  rw [freqGAP, card_symmetricGAP (apply_eq_zero_of_stepsHom_eq_zero hDq hv hmem ht hshort)]
  push_cast
  calc (q : ℝ) * (D + 1 : ℝ) ^ k
      ≤ q * (D + 1 : ℝ) ^ k * ∏ i, (2 * coeffBound t i + 1 : ℝ) * (4 * (k + 1 : ℕ) * t i) :=
        le_mul_of_one_le_right (by positivity) (one_le_prod_coeffBound_mul ht)
    _ = q * (D + 1 : ℝ) ^ k * (∏ i, t i) *
          ((4 * (k + 1 : ℝ)) ^ (k + 1) * ∏ i, (2 * coeffBound t i + 1 : ℝ)) := by
        simp [Finset.prod_mul_distrib]
        ring
    _ ≤ (4 * (k + 1 : ℝ)) ^ (k + 1) * (q : ℝ) ^ k *
          ((4 * (k + 1 : ℝ)) ^ (k + 1) * ∏ i, (2 * coeffBound t i + 1 : ℝ)) := by gcongr
    _ = _ := by ring

/-- The Bohr set of chord width `ε` of a finite set `Δ` of characters of `ZMod q` contains a proper
progression of dimension at most `Δ.card + 1` and density at least `(ε / (2 * π)) ^ Δ.card`, up to
the factor `(4 * (Δ.card + 1)) ^ (2 * (Δ.card + 1))`.

The hypothesis `2 * π ≤ ε * q` makes the Bohr set wider than one step of `ZMod q`. Without it the
Bohr set can be `{0}`. -/
lemma exists_proper_gap_chordSet {q : ℕ} [NeZero q] (Δ : Finset (AddChar (ZMod q) ℂ)) {ε : ℝ}
    (hεq : 2 * Real.pi ≤ ε * q) (hε : ε ≤ 1) :
    ∃ Q : GAP (ZMod q), Q.Proper ∧ Q.dim ≤ Δ.card + 1 ∧
      (Q.toFinset : Set (ZMod q)) ⊆ {x | ∀ ψ ∈ Δ, ‖1 - ψ x‖ ≤ ε} ∧
      (q : ℝ) * (ε / (2 * Real.pi)) ^ Δ.card ≤
        (4 * ((Δ.card : ℝ) + 1)) ^ (2 * (Δ.card + 1)) * Q.toFinset.card := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q.pos_of_neZero
  have hε0 : 0 < ε := by nlinarith [Real.pi_pos]
  choose r hr using fun i : Fin Δ.card ↦
    exists_frequency_chord_le ((Δ.equivFin.symm i : Δ) : AddChar (ZMod q) ℂ)
  obtain ⟨Q, hproper, hdim, hchord, hsize⟩ := exists_proper_gap_forall_exists_intCast_eq_mul r
    (Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hεq))
    (Nat.floor_le_of_le (div_le_of_le_mul₀ (by positivity) hq.le (by nlinarith [Real.pi_gt_three])))
  refine ⟨Q, hproper, hdim, ?_, ?_⟩
  · intro y hy ψ hψ
    obtain ⟨a, ha, habs⟩ := hchord y hy (Δ.equivFin ⟨ψ, hψ⟩)
    refine (by simpa using hr _ y a ha : ‖1 - ψ y‖ ≤ 2 * Real.pi * |(a : ℝ)| / q).trans ?_
    rw [div_le_iff₀ hq, ← le_div_iff₀' (by positivity)]
    exact (by exact_mod_cast habs : |(a : ℝ)| ≤ ⌊ε * q / (2 * Real.pi)⌋₊).trans
      (Nat.floor_le (by positivity))
  · refine le_of_mul_le_mul_right ?_ (pow_pos hq Δ.card)
    calc (q : ℝ) * (ε / (2 * Real.pi)) ^ Δ.card * q ^ Δ.card
        = q * (ε * q / (2 * Real.pi)) ^ Δ.card := by ring
      _ ≤ q * (⌊ε * q / (2 * Real.pi)⌋₊ + 1 : ℝ) ^ Δ.card := by
          gcongr
          exact (Nat.lt_floor_add_one _).le
      _ ≤ (4 * (Δ.card + 1 : ℝ)) ^ (2 * (Δ.card + 1)) * q ^ Δ.card * Q.toFinset.card := hsize
      _ = _ := by ring

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.BogolyubovRuzsa.RuzsaModel -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/












/-!
# Ruzsa's model lemma

A subset `X` of `ZMod q` with small doubling has a subset `X₁` of density `1 / s` in `X` that is
Freiman `s`-isomorphic to a subset of `ZMod m`, for any `m` with `#(s • X - s • X) ≤ m`. When
`#(X + X) ≤ κ * #X`, the Plünnecke–Ruzsa inequality allows `m ≤ κ ^ (2 * s) * #X`, so the density
of the image of `X₁` in `ZMod m` is bounded below in terms of `κ` and `s` alone.

The construction is Ruzsa's. Fix an invertible dilation `l` of `ZMod q`, which uses that `q` is
prime, and consider the integer representative `(l * x).val < q`. Splitting `Set.Ico 0 q` into `s`
intervals `Set.Ico (j * L) ((j + 1) * L)` of length `L = (q + s - 1) / s` and keeping the
interval `j` that contains the most dilated points produces `X₁` and the integer coordinate
`modelInt L j l x = (l * x).val - j * L`, which lies in `Set.Ico 0 L` and whose `s`-fold sums do
not wrap around modulo `q`. Reducing that coordinate modulo `m` is a Freiman `s`-isomorphism when
the dilation is good (`IsGoodDilation`): no nonzero element of `s • X - s • X` is dilated onto a
residue divisible by `m`. A good dilation exists by counting, because there are only
`#(s • X - s • X) ≤ m` elements to avoid and each of them rules out at most `(q - 1) / m`
dilations.

## Main statements

* `exists_subset_card_le_mul_card_isAddFreimanIso`: Ruzsa's model lemma over an arbitrary modulus
  `m` with `#(s • X - s • X) ≤ m`.
* `exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le`: the same statement with the
  Plünnecke–Ruzsa bound `m ≤ κ ^ (2 * s) * #X` for the modulus.
-/



namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

namespace RuzsaModel

variable {q m s L j : ℕ}

/-! ### Good dilations -/

/-- A dilation `l` of `ZMod q` is `m`-good for `D` when no nonzero element of `D` is dilated onto a
residue whose representative is divisible by `m`. -/
def IsGoodDilation (m : ℕ) (D : Finset (ZMod q)) (l : ZMod q) : Prop :=
  ∀ d ∈ D, d ≠ 0 → ¬ m ∣ (l * d).val

lemma IsGoodDilation.subset {D D' : Finset (ZMod q)} {l : ZMod q} (h : IsGoodDilation m D l)
    (hsub : D' ⊆ D) : IsGoodDilation m D' l := fun d hd ↦ h d (hsub hd)

/-- The nonzero residues of `ZMod q` whose canonical representative is divisible by `m`. Each
nonzero element of `D` forbids the dilations landing in this set. -/
def dvdResidues (q m : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun y ↦ y ≠ 0 ∧ m ∣ y.val

lemma mem_dvdResidues [NeZero q] {y : ZMod q} : y ∈ dvdResidues q m ↔ y ≠ 0 ∧ m ∣ y.val := by
  simp [dvdResidues]

/-- There are at most `(q - 1) / m` nonzero residues with representative divisible by `m`. -/
lemma card_dvdResidues_le (q m : ℕ) [NeZero q] : #(dvdResidues q m) ≤ (q - 1) / m := by
  suffices h : #(dvdResidues q m) ≤ #(Icc 1 ((q - 1) / m)) by simpa using h
  apply card_le_card_of_injOn (fun y ↦ y.val / m)
  · intro y hy
    obtain ⟨hy0, hdvd⟩ := mem_dvdResidues.1 hy
    have hval : 0 < y.val := ZMod.val_pos.2 hy0
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨(Nat.one_le_div_iff (Nat.pos_of_dvd_of_pos hdvd hval)).2 (Nat.le_of_dvd hval hdvd),
      Nat.div_le_div_right (by grind [ZMod.val_lt y])⟩
  · intro y hy z hz hyz
    obtain ⟨-, hy⟩ := mem_dvdResidues.1 hy
    obtain ⟨-, hz⟩ := mem_dvdResidues.1 hz
    apply ZMod.val_injective q
    rw [← Nat.div_mul_cancel hy, ← Nat.div_mul_cancel hz]
    exact congrArg (· * m) hyz

/-- The dilations `l` that send some nonzero `d ∈ D` into `dvdResidues q m`. -/
def forbiddenDilations [NeZero q] (m : ℕ) (D : Finset (ZMod q)) : Finset (ZMod q) :=
  (D.erase 0).biUnion fun d ↦ (dvdResidues q m).image (· * d⁻¹)

lemma card_forbiddenDilations_le [NeZero q] (m : ℕ) (D : Finset (ZMod q)) :
    #(forbiddenDilations m D) ≤ #(D.erase 0) * #(dvdResidues q m) := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul _ _ _ fun d _ ↦ card_image_le

/-- If `0 ∈ D` and `#D ≤ m`, fewer than `q - 1` dilations are forbidden. -/
lemma card_forbiddenDilations_lt [NeZero q] (hq : 2 ≤ q) {D : Finset (ZMod q)} (h0 : 0 ∈ D)
    (hD : #D ≤ m) : #(forbiddenDilations m D) < q - 1 := by
  have h := card_forbiddenDilations_le m D
  rw [card_erase_of_mem h0] at h
  rcases Nat.eq_zero_or_pos #(dvdResidues q m) with hK | hK
  · grind
  · have hKm : #(dvdResidues q m) * m ≤ q - 1 :=
      (Nat.mul_le_mul_right m (card_dvdResidues_le q m)).trans (Nat.div_mul_le_self _ _)
    grind [Nat.mul_le_mul_right #(dvdResidues q m) (Nat.sub_le_sub_right hD 1),
      Nat.sub_one_mul m #(dvdResidues q m)]

/-- A nonzero dilation outside `forbiddenDilations m D` is good. -/
lemma isGoodDilation_of_notMem_forbiddenDilations [Fact q.Prime] {D : Finset (ZMod q)}
    {l : ZMod q} (hl : l ≠ 0) (hlD : l ∉ forbiddenDilations m D) : IsGoodDilation m D l := by
  intro d hd hd0 hdvd
  apply hlD
  rw [forbiddenDilations, mem_biUnion]
  refine ⟨d, mem_erase.2 ⟨hd0, hd⟩, mem_image.2 ⟨l * d, ?_, mul_inv_cancel_right₀ hd0 l⟩⟩
  exact mem_dvdResidues.2 ⟨mul_ne_zero hl hd0, hdvd⟩

/-- A set `D` of at most `m` residues, containing `0`, admits a nonzero dilation that maps no
nonzero element of `D` onto a multiple of `m`.

A nonzero `d ∈ D` forbids only the dilations `l` with `l * d ∈ dvdResidues q m`, of which there
are at most `(q - 1) / m`, so at most `(#D - 1) * ((q - 1) / m) < q - 1` dilations are forbidden
altogether. -/
lemma exists_isGoodDilation (hq : q.Prime) {D : Finset (ZMod q)} (h0 : 0 ∈ D) (hD : #D ≤ m) :
    ∃ l : ZMod q, l ≠ 0 ∧ IsGoodDilation m D l := by
  have := Fact.mk hq
  obtain ⟨l, hl, hlD⟩ := exists_mem_notMem_of_card_lt_card
    (s := forbiddenDilations m D) (t := univ.erase 0)
    (by simpa using card_forbiddenDilations_lt hq.two_le h0 hD)
  exact ⟨l, ne_of_mem_erase hl,
    isGoodDilation_of_notMem_forbiddenDilations (ne_of_mem_erase hl) hlD⟩

/-! ### The model map -/

/-- The integer coordinate of the Ruzsa model: the representative of the dilated point, translated
so that the selected interval `Set.Ico (j * L) ((j + 1) * L)` starts at `0`. -/
def modelInt (L j : ℕ) (l x : ZMod q) : ℤ := ((l * x).val : ℤ) - j * L

/-- The Ruzsa model map: the integer coordinate `modelInt`, read in `ZMod m`. -/
def modelMap (m L j : ℕ) (l x : ZMod q) : ZMod m := (modelInt L j l x : ZMod m)

/-- The model coordinate of a point of the interval `j` is nonnegative. -/
lemma modelInt_nonneg {l x : ZMod q} (hx : (l * x).val / L = j) : 0 ≤ modelInt L j l x := by
  subst hx
  grind [modelInt, Nat.div_mul_le_self (l * x).val L]

/-- The model coordinate of a point of the interval `j` is smaller than the length `L`. -/
lemma modelInt_le (hL : 0 < L) {l x : ZMod q} (hx : (l * x).val / L = j) :
    modelInt L j l x ≤ L - 1 := by
  subst hx
  grind [modelInt, Nat.lt_div_mul_add (a := (l * x).val) hL]

/-- Read back in `ZMod q`, the model coordinate is the dilated point translated by `-(j * L)`. -/
lemma intCast_modelInt [NeZero q] (L j : ℕ) (l x : ZMod q) :
    (modelInt L j l x : ZMod q) = l * x - j * L := by
  simp [modelInt]

/-- The sum of the model coordinates of a multiset `σ`, read back in `ZMod q`, is
`l * σ.sum - card σ * (j * L)`. -/
lemma intCast_modelInt_sum [NeZero q] (L j : ℕ) (l : ZMod q) (σ : Multiset (ZMod q)) :
    ((σ.map (modelInt L j l)).sum : ZMod q) = l * σ.sum - Multiset.card σ * (j * L) := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, Int.cast_add,
      intCast_modelInt, ih]
    push_cast
    ring

/-- For two multisets of the same size, the difference of the sums of their model coordinates is
congruent to the dilated difference of their sums modulo `q`. -/
lemma intCast_modelInt_sum_sub [NeZero q] (L j : ℕ) (l : ZMod q) {σ τ : Multiset (ZMod q)}
    (h : Multiset.card σ = Multiset.card τ) :
    (((σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum : ℤ) : ZMod q) =
      l * (σ.sum - τ.sum) := by
  rw [Int.cast_sub, intCast_modelInt_sum, intCast_modelInt_sum, h]
  ring

/-- The model map is the integer coordinate read modulo `m`, so its multiset sums agree. -/
lemma intCast_modelInt_sum_eq_modelMap_sum (m L j : ℕ) (l : ZMod q) (σ : Multiset (ZMod q)) :
    ((σ.map (modelInt L j l)).sum : ZMod m) = (σ.map (modelMap m L j l)).sum := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [modelMap, ih]

/-- The sum of `n` elements of `A` lies in the `n`-fold sumset of `A`. -/
lemma multiset_sum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] {A : Finset G}
    {σ : Multiset G} (hσ : ∀ x ∈ σ, x ∈ A) : σ.sum ∈ Multiset.card σ • A := by
  induction σ using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    exact add_mem_add (hσ a (Multiset.mem_cons_self a t))
      (ih fun x hx ↦ hσ x (Multiset.mem_cons_of_mem hx))

/-- A good dilation forbids divisibility by `m` of the representative of a dilated nonzero
element, in the form used at the two signs of a difference of model sums. -/
lemma not_dvd_of_isGoodDilation [NeZero q] {D : Finset (ZMod q)} {l d : ZMod q}
    (hgood : IsGoodDilation m D l) (hd : d ∈ D) (hd0 : d ≠ 0) {u : ℤ} (hu0 : 0 < u)
    (huq : u < q) (hcong : (u : ZMod q) = l * d) : ¬ (m : ℤ) ∣ u := by
  intro hdvd
  refine hgood d hd hd0 (Int.natCast_dvd_natCast.1 ?_)
  rw [← hcong, ZMod.val_intCast, Int.emod_eq_of_lt hu0.le huq]
  exact hdvd

/-- The sum of the model coordinates of a multiset of elements of a single interval is
nonnegative. -/
lemma modelInt_sum_nonneg {A : Finset (ZMod q)} {l : ZMod q}
    (hA : ∀ x ∈ A, (l * x).val / L = j) {ρ : Multiset (ZMod q)} (hρ : ∀ x ∈ ρ, x ∈ A) :
    0 ≤ (ρ.map (modelInt L j l)).sum := by
  apply Multiset.sum_nonneg
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact modelInt_nonneg (hA x (hρ x hx))

/-- The sum of the model coordinates of a multiset `ρ` of elements of a single interval is at most
`card ρ * (L - 1)`. -/
lemma modelInt_sum_le {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hA : ∀ x ∈ A, (l * x).val / L = j) {ρ : Multiset (ZMod q)} (hρ : ∀ x ∈ ρ, x ∈ A) :
    (ρ.map (modelInt L j l)).sum ≤ Multiset.card ρ * (L - 1 : ℤ) := by
  refine (Multiset.sum_le_card_nsmul _ (L - 1 : ℤ) ?_).trans_eq (by simp)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact modelInt_le hL (hA x (hρ x hx))

/-- For multisets of `s` elements of a single interval, with `s * L < q + s`, the difference of the
sums of model coordinates has absolute value less than `q`. -/
lemma abs_modelInt_sum_sub_lt {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    {σ τ : Multiset (ZMod q)} (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A)
    (hcσ : Multiset.card σ = s) (hcτ : Multiset.card τ = s) :
    |(σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum| < q := by
  rw [abs_lt]
  constructor <;> grind [modelInt_sum_le hL hA hσ, modelInt_sum_le hL hA hτ,
    modelInt_sum_nonneg hA hσ, modelInt_sum_nonneg hA hτ]

/-- For multisets `σ`, `τ` of `s` elements of a single interval with distinct sums, a positive
difference of the sums of model coordinates is not divisible by `m` when the dilation is good. -/
lemma not_dvd_modelInt_sum_sub_of_pos [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hL : 0 < L)
    (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) (hne : σ.sum ≠ τ.sum)
    (hpos : 0 < (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum) :
    ¬ (m : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum := by
  refine not_dvd_of_isGoodDilation hgood (sub_mem_sub (hcσ ▸ multiset_sum_mem_nsmul hσ)
    (hcτ ▸ multiset_sum_mem_nsmul hτ)) (sub_ne_zero.2 hne) hpos ?_
    (intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm))
  exact (le_abs_self _).trans_lt (abs_modelInt_sum_sub_lt hL hLwrap hA hσ hτ hcσ hcτ)

/-- For multisets `σ`, `τ` of `s` elements of `A`, the difference of the two sums of model
coordinates is divisible by `m` if and only if the two multiset sums agree in `ZMod q`.

Both implications use that the difference of the two integer sums has absolute value less than
`q`. It is congruent to `l * (σ.sum - τ.sum)` modulo `q`, hence vanishes when the sums agree.
Conversely, a nonzero difference divisible by `m` would exhibit a nonzero element of
`s • A - s • A` dilated onto a multiple of `m`, which a good dilation forbids. -/
lemma dvd_modelInt_sum_sub_iff [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) :
    (m : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum ↔ σ.sum = τ.sum := by
  constructor
  · intro hdvd
    by_contra hne
    rcases lt_trichotomy ((σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum) 0 with
      hneg | hzero | hpos
    · exact not_dvd_modelInt_sum_sub_of_pos hL hLwrap hA hgood hτ hσ hcτ hcσ (Ne.symm hne)
        (by grind) (dvd_sub_comm.1 hdvd)
    · apply hne
      rw [← sub_eq_zero, ← hl.mul_right_eq_zero,
        ← intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm), hzero, Int.cast_zero]
    · exact not_dvd_modelInt_sum_sub_of_pos hL hLwrap hA hgood hσ hτ hcσ hcτ hne hpos hdvd
  · intro heq
    have hq : (q : ℤ) ∣ (σ.map (modelInt L j l)).sum - (τ.map (modelInt L j l)).sum := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_modelInt_sum_sub L j l (hcσ.trans hcτ.symm),
        heq, sub_self, mul_zero]
    simp [Int.eq_zero_of_abs_lt_dvd hq (abs_modelInt_sum_sub_lt hL hLwrap hA hσ hτ hcσ hcτ)]

/-- For multisets `σ`, `τ` of `s` elements of `A`, the sums of their images under the model map
agree if and only if their sums agree. -/
lemma modelMap_sum_eq_iff [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) {σ τ : Multiset (ZMod q)}
    (hσ : ∀ x ∈ σ, x ∈ A) (hτ : ∀ x ∈ τ, x ∈ A) (hcσ : Multiset.card σ = s)
    (hcτ : Multiset.card τ = s) :
    (σ.map (modelMap m L j l)).sum = (τ.map (modelMap m L j l)).sum ↔ σ.sum = τ.sum := by
  rw [← intCast_modelInt_sum_eq_modelMap_sum, ← intCast_modelInt_sum_eq_modelMap_sum,
    ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact dvd_modelInt_sum_sub_iff hl hL hLwrap hA hgood hσ hτ hcσ hcτ

/-- For `0 < s`, the model map is injective on `A`. -/
lemma injOn_modelMap [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l) (hs : 0 < s)
    (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) : Set.InjOn (modelMap m L j l) A := by
  rintro x (hx : x ∈ A) y (hy : y ∈ A) hxy
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simpa using (modelMap_sum_eq_iff hl hL hLwrap hA hgood
    (σ := x ::ₘ Multiset.replicate n y) (τ := y ::ₘ Multiset.replicate n y)
    (by simp [Multiset.mem_replicate, hx, hy]) (by simp [Multiset.mem_replicate, hy])
    (by simp) (by simp)).1 (by simp [hxy])

/-- On a set `A` all of whose dilates land in the same interval of length `L`, and for a good
dilation, reduction of the model coordinate modulo `m` is a Freiman `s`-isomorphism onto its
image. -/
lemma isAddFreimanIso_modelMap [NeZero q] {A : Finset (ZMod q)} {l : ZMod q} (hl : IsUnit l)
    (hs : 0 < s) (hL : 0 < L) (hLwrap : s * L < q + s) (hA : ∀ x ∈ A, (l * x).val / L = j)
    (hgood : IsGoodDilation m (s • A - s • A) l) :
    IsAddFreimanIso s (A : Set (ZMod q)) (A.image (modelMap m L j l) : Set (ZMod m))
      (modelMap m L j l) := by
  refine ⟨?_, fun σ τ hσ hτ hcσ hcτ ↦ modelMap_sum_eq_iff hl hL hLwrap hA hgood hσ hτ hcσ hcτ⟩
  rw [coe_image]
  exact (injOn_modelMap hl hs hL hLwrap hA hgood).bijOn_image

/-- For `0 < s` and `2 ≤ q`, there is an interval length `0 < L` with `q ≤ s * L < q + s`. -/
lemma exists_pos_le_mul_lt_add (hs : 0 < s) (hq : 2 ≤ q) : ∃ L, 0 < L ∧ q ≤ s * L ∧ s * L < q + s :=
  ⟨(q + s - 1) / s, (Nat.one_le_div_iff hs).2 (by grind), by
    grind [Nat.div_add_mod (q + s - 1) s, Nat.mod_lt (q + s - 1) hs], by
    grind [Nat.div_add_mod (q + s - 1) s]⟩

/-- If `s` intervals of length `L` cover `Set.Ico 0 q`, one of them contains at least a proportion
`1 / s` of the dilates of `X`. -/
lemma exists_card_le_mul_card_filter [NeZero q] (hs : 0 < s) (hL : 0 < L) (hcover : q ≤ s * L)
    (X : Finset (ZMod q)) (l : ZMod q) : ∃ j, #X ≤ s * #{x ∈ X | (l * x).val / L = j} := by
  obtain ⟨j, -, hj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun x ↦ (l * x).val / L) (t := range s) (b := (#X : ℚ) / s)
    (fun x _ ↦ mem_range.2 ((Nat.div_lt_iff_lt_mul hL).2 ((ZMod.val_lt _).trans_le hcover)))
    ⟨0, mem_range.2 hs⟩ (by simp [field])
  refine ⟨j, ?_⟩
  rw [mul_comm]
  exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℚ) < s)).1 hj

end RuzsaModel

open RuzsaModel

/-- **Ruzsa's model lemma.** A nonempty `X : Finset (ZMod q)`, `q` prime, has a subset `X₁` of
density at least `1 / s` which is Freiman `s`-isomorphic to a subset of `ZMod m`, for any modulus
`m` with `#(s • X - s • X) ≤ m`.

Only the invertibility of the dilation uses that `q` is prime. -/
lemma exists_subset_card_le_mul_card_isAddFreimanIso {q s m : ℕ} (hq : q.Prime) (hs : 0 < s)
    {X : Finset (ZMod q)} (hX : X.Nonempty) (hm : #(s • X - s • X) ≤ m) :
    ∃ X₁ ⊆ X, #X ≤ s * #X₁ ∧ ∃ φ : ZMod q → ZMod m,
      IsAddFreimanIso s (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ := by
  have := Fact.mk hq
  obtain ⟨l, hl0, hgood⟩ := exists_isGoodDilation hq hX.nsmul.zero_mem_sub hm
  obtain ⟨L, hL, hcover, hwrap⟩ := exists_pos_le_mul_lt_add hs hq.two_le
  obtain ⟨j, hj⟩ := exists_card_le_mul_card_filter hs hL hcover X l
  refine ⟨_, filter_subset _ _, hj, modelMap m L j l,
    isAddFreimanIso_modelMap (isUnit_iff_ne_zero.2 hl0) hs hL hwrap (by simp) (hgood.subset ?_)⟩
  gcongr
  all_goals exact filter_subset _ _

/-- Ruzsa's model lemma with the Plünnecke–Ruzsa bound on the modulus. If `#(X + X) ≤ κ * #X`,
the model group can be taken of size at most `κ ^ (2 * s) * #X`. The image of `X₁` then has
density at least `(s * κ ^ (2 * s))⁻¹` in `ZMod m`, a bound independent of `q`. -/
lemma exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le {q s : ℕ} {κ : ℝ}
    (hq : q.Prime) (hs : 0 < s) {X : Finset (ZMod q)} (hX : X.Nonempty)
    (hXX : #(X + X) ≤ κ * #X) :
    ∃ (m : ℕ) (X₁ : Finset (ZMod q)) (φ : ZMod q → ZMod m),
      0 < m ∧ m ≤ κ ^ (2 * s) * #X ∧ X₁ ⊆ X ∧ #X ≤ s * #X₁ ∧
      IsAddFreimanIso s (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ := by
  obtain ⟨X₁, hX₁, hcard, φ, hφ⟩ :=
    exists_subset_card_le_mul_card_isAddFreimanIso hq hs hX le_rfl
  refine ⟨#(s • X - s • X), X₁, φ, card_pos.2 ⟨0, hX.nsmul.zero_mem_sub⟩, ?_, hX₁, hcard, hφ⟩
  have h := (NNRat.cast_le (K := ℝ)).2 (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X s s)
  push_cast at h
  refine h.trans ?_
  rw [two_mul]
  gcongr
  exact (div_le_iff₀ (Nat.cast_pos.2 hX.card_pos)).2 hXX

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GAP.FreimanHom -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/







/-!
# Transport of a progression across a Freiman isomorphism

In the proof of Chang's theorem for `X : Finset (ZMod q)`,
`ChangFreimanRuzsa.BogolyubovRuzsa.RuzsaModel` gives a Freiman `8`-isomorphism from a subset
`X₁ ⊆ X` onto a set `Y : Finset (ZMod m)`, and `ChangFreimanRuzsa.BogolyubovRuzsa.Fourier` and
`ChangFreimanRuzsa.BogolyubovRuzsa.BohrSet` give a proper progression inside `Y + Y - (Y + Y)`. This
file transports that progression back to `X₁ + X₁ - (X₁ + X₁)`. The statements hold in arbitrary
abelian groups.

## Main statements

* `GAP.apply_origin_add_linearCombination`: on the points of a GAP `Q`, a Freiman
  `2`-homomorphism `f` is affine. It sends `Q.origin + ∑ i, w i • Q.step i` to
  `f Q.origin + ∑ i, w i • (f (Q.origin + Q.step i) - f Q.origin)`.
* `GAP.exists_proper_toFinset_eq_image_of_isAddFreimanIso`: a Freiman `2`-isomorphism defined on
  the points of a proper GAP maps it onto a proper GAP of at most the same dimension.
* `card_add_le_of_isAddFreimanIso`: a Freiman `2`-isomorphism from `B` onto `A` satisfies
  `#(B + B) ≤ #(A + A)`.
* `exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso`: a Freiman `8`-isomorphism from `A`
  onto `B` transports a proper GAP contained in `B + B - (B + B)` to a proper GAP of at most the
  same dimension and of the same cardinality contained in `A + A - (A + A)`.

The order `8` is needed because a relation `z₁ + z₂ = z₃ + z₄` between elements of
`B + B - (B + B)` unfolds into a relation between eight elements of `B` on each side.
-/



namespace ChangFreimanRuzsa

open Finset Function
open scoped Pointwise

noncomputable section

/-- A function `w` with `w i ≠ 0` is the sum of a function and the indicator of `i`. -/
private lemma exists_eq_add_single {ι : Type*} [DecidableEq ι] {w : ι → ℕ} {i : ι}
    (hi : w i ≠ 0) : ∃ u, w = u + Pi.single (M := fun _ ↦ ℕ) i 1 := by
  refine ⟨update w i (w i - 1), ?_⟩
  ext j
  rcases eq_or_ne j i with rfl | hj <;> simp [*]
  grind

namespace GAP

variable {G H : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq H] [AddCommGroup H]

/-! ### Rigidity of a progression under a Freiman 2-homomorphism -/

lemma origin_add_linearCombination_mem (Q : GAP H) {w : Fin Q.dim → ℕ}
    (hw : ∀ i, w i < Q.length i) :
    Q.origin + Fintype.linearCombination ℕ Q.step w ∈ Q.toFinset := by
  rw [Q.toFinset_eq, mem_image]
  exact ⟨fun i ↦ ⟨w i, hw i⟩, mem_univ _, rfl⟩

omit [DecidableEq G] in
/-- Adding the `i`-th step inside the points of a GAP `Q` changes the image under a Freiman
`2`-homomorphism `f` by `f (Q.origin + Q.step i) - f Q.origin`. -/
lemma apply_add_step (Q : GAP H) {B : Set G} {f : H → G}
    (hf : IsAddFreimanHom 2 (Q.toFinset : Set H) B f) {i : Fin Q.dim} {x : H}
    (hx : x ∈ Q.toFinset) (hxi : x + Q.step i ∈ Q.toFinset)
    (hi : Q.origin + Q.step i ∈ Q.toFinset) :
    f (x + Q.step i) = f x + (f (Q.origin + Q.step i) - f Q.origin) := by
  rw [← add_sub_assoc, eq_sub_iff_add_eq]
  exact hf.add_eq_add hxi Q.origin_mem hx hi (by abel)

omit [DecidableEq G] in
/-- On the points of a GAP `Q`, a Freiman `2`-homomorphism `f` is affine: it sends
`Q.origin + ∑ i, w i • Q.step i` to
`f Q.origin + ∑ i, w i • (f (Q.origin + Q.step i) - f Q.origin)`. -/
lemma apply_origin_add_linearCombination (Q : GAP H) {B : Set G} {f : H → G}
    (hf : IsAddFreimanHom 2 (Q.toFinset : Set H) B f) {w : Fin Q.dim → ℕ}
    (hw : ∀ i, w i < Q.length i) :
    f (Q.origin + Fintype.linearCombination ℕ Q.step w) =
      f Q.origin +
        Fintype.linearCombination ℕ (fun i ↦ f (Q.origin + Q.step i) - f Q.origin) w := by
  induction w using WellFoundedLT.induction with
  | _ w ih =>
  obtain rfl | ⟨i, hi : w i ≠ 0⟩ := (eq_or_ne w 0).imp_right Function.ne_iff.1
  · simp
  obtain ⟨u, rfl⟩ := exists_eq_add_single hi
  have hu : ∀ j, u j < Q.length j := fun j ↦ (Nat.le_add_right _ _).trans_lt (hw j)
  have hw' := Q.origin_add_linearCombination_mem hw
  simp only [map_add, Fintype.linearCombination_apply_single, one_smul, ← add_assoc] at hw' ⊢
  rw [Q.apply_add_step hf (Q.origin_add_linearCombination_mem hu) hw' (by
    simpa using Q.origin_add_linearCombination_mem fun j ↦ (Nat.le_add_left _ _).trans_lt (hw j)),
    ih u (Pi.lt_def.2 ⟨fun j ↦ Nat.le_add_right _ _, i, by simp⟩) hu]

/-- The image of a GAP `Q` under a Freiman `2`-homomorphism `f` is the progression with origin
`f Q.origin`, steps `f (Q.origin + Q.step i) - f Q.origin` and the same lengths. -/
lemma image_gapMap_eq_image (Q : GAP H) {B : Set G} {f : H → G}
    (hf : IsAddFreimanHom 2 (Q.toFinset : Set H) B f) :
    univ.image (gapMap (f Q.origin) (fun i ↦ f (Q.origin + Q.step i) - f Q.origin) Q.length) =
      Q.toFinset.image f := by
  rw [Q.toFinset_eq, image_image]
  congr with w
  exact (Q.apply_origin_add_linearCombination hf fun i ↦ (w i).isLt).symm

/-- A Freiman `2`-isomorphism defined on the points of a proper GAP maps it onto a proper GAP of
at most the same dimension, with the same lengths.

The image is proper because it has `∏ i, Q.length i` elements, so its coefficient map is
injective. -/
lemma exists_proper_toFinset_eq_image_of_isAddFreimanIso {Q : GAP H} (hQ : Q.Proper) {B : Set G}
    {f : H → G} (hf : IsAddFreimanIso 2 (Q.toFinset : Set H) B f) :
    ∃ R : GAP G, R.Proper ∧ R.dim ≤ Q.dim ∧ R.toFinset = Q.toFinset.image f := by
  have himage := Q.image_gapMap_eq_image hf.isAddFreimanHom
  refine ⟨ofSteps (f Q.origin) (fun i ↦ f (Q.origin + Q.step i) - f Q.origin) Q.length,
    proper_ofSteps Q.length_pos ?_, dim_ofSteps_le, (toFinset_ofSteps Q.length_pos).trans himage⟩
  rw [← Set.injOn_univ, ← coe_univ]
  apply injOn_of_card_image_eq
  rw [himage, card_image_of_injOn hf.bijOn.injOn, Q.card_eq_prod_length hQ, card_univ,
    Fintype.card_pi]
  simp

end GAP

/-! ### Transport along a Freiman 8-isomorphism -/

variable {G H : Type*} [DecidableEq G] [AddCommGroup G] [DecidableEq H] [AddCommGroup H]

/-- A Freiman `2`-isomorphism `ψ` from `B` onto `A` satisfies `#(B + B) ≤ #(A + A)`: the map
`a + b ↦ ψ a + ψ b` is well defined and injective on `B + B`. -/
lemma card_add_le_of_isAddFreimanIso {A : Finset G} {B : Finset H} {ψ : H → G}
    (hψ : IsAddFreimanIso 2 (B : Set H) (A : Set G) ψ) : #(B + B) ≤ #(A + A) := by
  have hB {z : H} (hz : z ∈ B + B) :
      z ∈ (fun (a, b) ↦ a + b) '' ((B : Set H) ×ˢ (B : Set H)) := by
    rw [Set.add_image_prod]
    exact_mod_cast hz
  apply card_le_card_of_injOn
    ((fun (a, b) ↦ ψ a + ψ b) ∘ invFunOn (fun (a, b) ↦ a + b) ((B : Set H) ×ˢ (B : Set H)))
  · intro z hz
    obtain ⟨ha, hb⟩ := invFunOn_mem (hB hz)
    exact add_mem_add (hψ.bijOn.mapsTo ha) (hψ.bijOn.mapsTo hb)
  · intro z hz z' hz' hzz
    obtain ⟨ha, hb⟩ := invFunOn_mem (hB hz)
    obtain ⟨ha', hb'⟩ := invFunOn_mem (hB hz')
    rw [← invFunOn_eq (hB hz), ← invFunOn_eq (hB hz')]
    exact (hψ.add_eq_add ha hb ha' hb').1 hzz

/-- The map induced on `B + B - (B + B)` by a map `ψ` defined on `B`. It sends `a + b - c - d` to
`ψ a + ψ b - ψ c - ψ d` for a chosen representation. -/
private def signedTransport (B : Finset H) (ψ : H → G) : H → G :=
  (fun (a, b, c, d) ↦ ψ a + ψ b - ψ c - ψ d) ∘
    invFunOn (fun (a, b, c, d) ↦ a + b - c - d)
      ((B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H))

omit [DecidableEq G] in
private lemma signedTransport_spec {B : Finset H} (ψ : H → G) {z : H}
    (hz : z ∈ (B + B) - (B + B)) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      z = a + b - c - d ∧ signedTransport B ψ z = ψ a + ψ b - ψ c - ψ d := by
  have hB : z ∈ (fun (a, b, c, d) ↦ a + b - c - d) ''
      ((B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H) ×ˢ (B : Set H)) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.1 hv
    exact ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, sub_sub _ _ _⟩
  obtain ⟨ha, hb, hc, hd⟩ := invFunOn_mem hB
  exact ⟨_, ha, _, hb, _, hc, _, hd, (invFunOn_eq hB).symm, rfl⟩

private lemma signedTransport_mem {A : Finset G} {B : Finset H} {ψ : H → G}
    (hψ : Set.MapsTo ψ B A) {z : H} (hz : z ∈ (B + B) - (B + B)) :
    signedTransport B ψ z ∈ (A + A) - (A + A) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, -, hz⟩ := signedTransport_spec ψ hz
  rw [hz, sub_sub]
  exact sub_mem_sub (add_mem_add (hψ ha) (hψ hb)) (add_mem_add (hψ hc) (hψ hd))

omit [DecidableEq G] in
/-- If `ψ` is a Freiman `8`-isomorphism on `B`, then the induced map on a subset `S` of
`B + B - (B + B)` is a Freiman `2`-isomorphism: a relation `z₁ + z₂ = z₃ + z₄` has eight terms of
`B` on each side. -/
private lemma isAddFreimanIso_signedTransport {A : Finset G} {B : Finset H} {ψ : H → G}
    (hψ : IsAddFreimanIso 8 (B : Set H) (A : Set G) ψ) {S : Set H}
    (hS : S ⊆ (((B + B) - (B + B) : Finset H) : Set H)) :
    IsAddFreimanIso 2 S (signedTransport B ψ '' S) (signedTransport B ψ) := by
  have h : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ z₃ ∈ S, ∀ z₄ ∈ S,
      signedTransport B ψ z₁ + signedTransport B ψ z₂ =
        signedTransport B ψ z₃ + signedTransport B ψ z₄ ↔ z₁ + z₂ = z₃ + z₄ := by
    intro z₁ h₁ z₂ h₂ z₃ h₃ z₄ h₄
    obtain ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, d₁, hd₁, rfl, hg₁⟩ := signedTransport_spec ψ (hS h₁)
    obtain ⟨a₂, ha₂, b₂, hb₂, c₂, hc₂, d₂, hd₂, rfl, hg₂⟩ := signedTransport_spec ψ (hS h₂)
    obtain ⟨a₃, ha₃, b₃, hb₃, c₃, hc₃, d₃, hd₃, rfl, hg₃⟩ := signedTransport_spec ψ (hS h₃)
    obtain ⟨a₄, ha₄, b₄, hb₄, c₄, hc₄, d₄, hd₄, rfl, hg₄⟩ := signedTransport_spec ψ (hS h₄)
    have h := hψ.map_sum_eq_map_sum
      (s := a₁ ::ₘ b₁ ::ₘ a₂ ::ₘ b₂ ::ₘ c₃ ::ₘ d₃ ::ₘ c₄ ::ₘ {d₄})
      (t := a₃ ::ₘ b₃ ::ₘ a₄ ::ₘ b₄ ::ₘ c₁ ::ₘ d₁ ::ₘ c₂ ::ₘ {d₂})
      (by simp [*]) (by simp [*]) (by simp) (by simp)
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, ← sub_eq_zero (b := _ + _)] at h
    rw [hg₁, hg₂, hg₃, hg₄, ← sub_eq_zero, ← sub_eq_zero (a := _ + _)]
    convert h using 2 <;> abel
  refine isAddFreimanIso_two.2 ⟨Set.InjOn.bijOn_image ?_, h⟩
  intro x hx y hy hxy
  exact add_right_cancel ((h x hx y hy y hy y hy).1 (by rw [hxy]))

/-- A Freiman `8`-isomorphism from `A` onto `B` transports a proper progression contained in
`B + B - (B + B)` to a proper progression of at most the same dimension and of the same
cardinality contained in `A + A - (A + A)`. -/
lemma exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso {A : Finset G} {B : Finset H}
    {φ : G → H} (hφ : IsAddFreimanIso 8 (A : Set G) (B : Set H) φ) {Q : GAP H} (hQ : Q.Proper)
    (hQB : Q.toFinset ⊆ (B + B) - (B + B)) :
    ∃ R : GAP G, R.Proper ∧ R.dim ≤ Q.dim ∧ R.toFinset.card = Q.toFinset.card ∧
      R.toFinset ⊆ (A + A) - (A + A) := by
  have hf := isAddFreimanIso_signedTransport hφ.invFunOn (coe_subset.2 hQB)
  obtain ⟨R, hR, hRdim, hRQ⟩ := GAP.exists_proper_toFinset_eq_image_of_isAddFreimanIso hQ hf
  refine ⟨R, hR, hRdim, ?_, ?_⟩ <;> rw [hRQ]
  · exact card_image_of_injOn hf.bijOn.injOn
  · rw [image_subset_iff]
    intro z hz
    exact signedTransport_mem hφ.invFunOn.bijOn.mapsTo (hQB hz)

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.BogolyubovRuzsa.ZMod -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/











/-!
# The Bogolyubov–Ruzsa lemma in `ZMod q`

Let `q` be prime and let `X : Finset (ZMod q)` satisfy `#(X + X) ≤ κ * #X`. If `#X` is large in
terms of `κ`, then `X + X - (X + X)` contains a proper GAP whose dimension, and whose size relative
to `#X`, are bounded in terms of `κ` alone. The proof follows Chang's argument.

1. (`exists_subset_isAddFreimanIso_eight_card_le`) Ruzsa's model lemma gives a subset `X₁ ⊆ X`
   with `#X ≤ 8 * #X₁` and a Freiman `8`-isomorphic copy `Y : Finset (ZMod m)` of `X₁` with
   `m ≤ 8 * κ ^ 16 * #Y` and `#(Y + Y) ≤ 8 * κ * #Y`.
2. (`exists_card_le_deltaBound_chordSet_subset`) Chang's lemma in `ZMod m` gives a set `Δ` of
   characters whose size is bounded in terms of `κ` and whose Bohr set lies in
   `Y + Y - (Y + Y)`.
3. (`exists_proper_gap_chordSet_card_le`) The Bohr set of `Δ` contains a proper progression `Q`
   of dimension `d = #Δ + 1` with `m ≤ (8 * d) ^ (3 * d) * #Q.toFinset` (`bohrLoss`).
4. (`exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso`) The Freiman isomorphism carries
   `Q` to a proper progression `Q₁` of `ZMod q` in `X₁ + X₁ - (X₁ + X₁)` with the same dimension
   and cardinality.

The set `X` only has to have `256 * d` elements, where `d` is `bohrGAPDim κ`, for `ZMod m` to
contain a Bohr progression.

## Main definitions

* `deltaBound κ`, `bohrGAPDim κ` and `bohrLoss d`: the bounds on the size of `Δ`, on the dimension
  of `Q` and on the loss `m / #Q.toFinset`.

## Main statements

* `exists_proper_gap_zmod_subset_add_sub_add_card_le`: steps 1 to 4.
-/



namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

/-! ## The bounds

Each definition is an explicit function of `κ` bounding one quantity of the argument. None of
them is optimal.
-/

/-- The bound on the size of the dissociated set `Δ` given by Chang's lemma in `ZMod m`. It is the
bound of `exists_card_le_largeSpec_subset_addSpan` at the threshold `η ^ 2 = (64 * κ)⁻¹` and the
density `(8 * κ ^ 16)⁻¹ ≤ #Y / m`. -/
def deltaBound (κ : ℝ) : ℕ :=
  ⌈changConst * Real.exp 1 * (⌈1 + Real.log (8 * κ ^ 16)⌉₊ : ℝ) * (8 * (8 * κ))⌉₊

/-- The bound on the dimension `#Δ + 1` of the Bohr progression `Q` and of its image `Q₁` in
`ZMod q`. -/
def bohrGAPDim (κ : ℝ) : ℕ := deltaBound κ + 1

/-- The factor `(8 * d) ^ (3 * d)` lost when passing from `ZMod m` to a Bohr progression of
dimension at most `d`: the progression `Q` satisfies `m ≤ (8 * d) ^ (3 * d) * #Q.toFinset`. -/
def bohrLoss (d : ℕ) : ℝ := (8 * d) ^ (3 * d)

lemma bohrLoss_pos {d : ℕ} (hd : 1 ≤ d) : 0 < bohrLoss d :=
  pow_pos (by linarith [(Nat.one_le_cast.2 hd : (1 : ℝ) ≤ d)]) _

lemma log_bohrLoss (d : ℕ) : Real.log (bohrLoss d) = 3 * d * Real.log (8 * d) := by
  rw [bohrLoss, Real.log_pow]
  push_cast
  ring

lemma one_le_bohrGAPDim (κ : ℝ) : 1 ≤ bohrGAPDim κ := Nat.le_add_left 1 _

lemma log_eight_mul_bohrGAPDim_nonneg (κ : ℝ) : 0 ≤ Real.log (8 * bohrGAPDim κ) :=
  Real.log_nonneg (by linarith [(Nat.one_le_cast.2 (one_le_bohrGAPDim κ) : (1 : ℝ) ≤ bohrGAPDim κ)])

/-- A set with at least `256 * bohrGAPDim κ` elements is nonempty. -/
lemma nonempty_of_mul_bohrGAPDim_le {G : Type*} {X : Finset G} {κ : ℝ}
    (hX : 256 * (bohrGAPDim κ : ℝ) ≤ X.card) : X.Nonempty := by
  have hd : (1 : ℝ) ≤ bohrGAPDim κ := by exact_mod_cast one_le_bohrGAPDim κ
  exact card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < X.card))

/-! ## A proper progression in a set of small doubling -/

/-- Ruzsa's model lemma with the bounds used in Chang's argument. If `X : Finset (ZMod q)`
satisfies `#(X + X) ≤ κ * #X`, then there are a subset `X₁ ⊆ X` with `#X ≤ 8 * #X₁` and a Freiman
`8`-isomorphism `φ` from `X₁` onto `Y = X₁.image φ` in `ZMod m` with `#X ≤ 8 * m`,
`m ≤ 8 * κ ^ 16 * #Y` and `#(Y + Y) ≤ 8 * κ * #Y`. -/
lemma exists_subset_isAddFreimanIso_eight_card_le {q : ℕ} {κ : ℝ} (hq : q.Prime) (hκ : 0 ≤ κ)
    {X : Finset (ZMod q)} (hX : X.Nonempty) (hXX : #(X + X) ≤ κ * #X) :
    ∃ (m : ℕ) (X₁ : Finset (ZMod q)) (φ : ZMod q → ZMod m), 0 < m ∧ X₁ ⊆ X ∧ #X ≤ 8 * #X₁ ∧
      IsAddFreimanIso 8 (X₁ : Set (ZMod q)) (X₁.image φ : Set (ZMod m)) φ ∧ (#X : ℝ) ≤ 8 * m ∧
      m ≤ 8 * κ ^ 16 * #(X₁.image φ) ∧ #(X₁.image φ + X₁.image φ) ≤ 8 * κ * #(X₁.image φ) := by
  obtain ⟨m, X₁, φ, hm, hmX, hX₁X, hX₁, hφ⟩ :=
    exists_subset_card_le_mul_card_isAddFreimanIso_of_card_add_le (s := 8) hq (by norm_num) hX hXX
  have : NeZero m := ⟨hm.ne'⟩
  have hY : #(X₁.image φ) = #X₁ := card_image_of_injOn hφ.bijOn.injOn
  have hX₁R : (#X : ℝ) ≤ 8 * #X₁ := by exact_mod_cast hX₁
  refine ⟨m, X₁, φ, hm, hX₁X, hX₁, hφ, ?_, ?_, ?_⟩
  · have hYm : (#X₁ : ℝ) ≤ m := by
      exact_mod_cast hY ▸ (card_le_univ (X₁.image φ)).trans_eq (ZMod.card m)
    linarith
  · norm_num at hmX
    rw [hY]
    nlinarith [pow_nonneg hκ 16]
  · have h : (#(X₁.image φ + X₁.image φ) : ℝ) ≤ #(X + X) := by
      exact_mod_cast (card_add_le_of_isAddFreimanIso
        (IsAddFreimanIso.mono (hmn := by norm_num) hφ.invFunOn)).trans
          (card_le_card (add_subset_add hX₁X hX₁X))
    rw [hY]
    nlinarith

/-- Chang's lemma in the model. If `Y : Finset (ZMod m)` satisfies `m ≤ 8 * κ ^ 16 * #Y` and
`#(Y + Y) ≤ 8 * κ * #Y`, then there is a set `Δ` of at most `deltaBound κ` characters such that
every `x` with `‖1 - ψ x‖ ≤ (4 * (#Δ + 1))⁻¹` for all `ψ ∈ Δ` lies in `Y + Y - (Y + Y)`. -/
lemma exists_card_le_deltaBound_chordSet_subset {m : ℕ} [NeZero m] {κ : ℝ} (hκ : 2 ≤ κ)
    {Y : Finset (ZMod m)} (hY : Y.Nonempty) (hYm : m ≤ 8 * κ ^ 16 * #Y)
    (hYY : #(Y + Y) ≤ 8 * κ * #Y) :
    ∃ Δ : Finset (AddChar (ZMod m) ℂ), #Δ ≤ deltaBound κ ∧
      {x | ∀ ψ ∈ Δ, ‖1 - ψ x‖ ≤ ((4 : ℝ) * (#Δ + 1))⁻¹} ⊆
        ((Y + Y) - (Y + Y) : Finset (ZMod m)) := by
  obtain ⟨Δ, -, hΔ, hspan⟩ := exists_card_le_largeSpec_subset_addSpan hY
    (η := Real.sqrt ((8 * (8 * κ))⁻¹)) (Real.sqrt_pos.2 (by positivity))
  refine ⟨Δ, hΔ.trans (Nat.ceil_le_ceil ?_),
    fun _ hx ↦ mem_add_sub_add_of_largeSpec_subset_addSpan (by linarith) hY hYY hspan hx⟩
  rw [Real.sq_sqrt (by positivity), div_inv_eq_mul]
  have hY₀ : (0 : ℝ) < #Y := by exact_mod_cast hY.card_pos
  gcongr
  · exact inv_pos.2 (div_pos hY₀ (Nat.cast_pos.2 (NeZero.pos m)))
  · rw [inv_div, div_le_iff₀ hY₀]
    exact hYm

/-- The dimensional factor of `exists_proper_gap_chordSet`, together with the reciprocal of the
chord width, is at most `(8 * (k + 1)) ^ (3 * (k + 1))`, where `k = #Δ`. -/
private lemma pow_mul_pow_le (k : ℕ) :
    (4 * ((k : ℝ) + 1)) ^ (2 * (k + 1)) * (8 * Real.pi * ((k : ℝ) + 1)) ^ k ≤
      (8 * ((k : ℝ) + 1)) ^ (3 * (k + 1)) := by
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
    (?_ : 8 * Real.pi * ((k : ℝ) + 1) ≤ 32 * (k + 1)) k).trans
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) k.le_succ))
        (by positivity)).trans_eq ?_
  · nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : (0 : ℝ) ≤ k + 1)]
  · rw [pow_mul, pow_mul, ← mul_pow]
    ring

/-- The Bohr set `{x | ∀ ψ ∈ Δ, ‖1 - ψ x‖ ≤ (4 * (#Δ + 1))⁻¹}` in `ZMod m` contains a proper
progression `Q` of dimension at most `d` with `m ≤ bohrLoss d * #Q.toFinset`, provided `#Δ < d` and
`32 * d ≤ m`. -/
lemma exists_proper_gap_chordSet_card_le {m d : ℕ} [NeZero m] (Δ : Finset (AddChar (ZMod m) ℂ))
    (hΔ : #Δ + 1 ≤ d) (hm : 32 * (d : ℝ) ≤ m) :
    ∃ Q : GAP (ZMod m), Q.Proper ∧ Q.dim ≤ d ∧
      (Q.toFinset : Set (ZMod m)) ⊆ {x | ∀ ψ ∈ Δ, ‖1 - ψ x‖ ≤ ((4 : ℝ) * (#Δ + 1))⁻¹} ∧
      m ≤ bohrLoss d * #Q.toFinset := by
  have hΔR : (#Δ : ℝ) + 1 ≤ d := by exact_mod_cast hΔ
  have hε : 2 * Real.pi ≤ ((4 : ℝ) * (#Δ + 1))⁻¹ * m := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four]
  have hε' : ((4 : ℝ) * (#Δ + 1))⁻¹ / (2 * Real.pi) = (8 * Real.pi * (#Δ + 1))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    ring
  obtain ⟨Q, hQ, hdim, hsub, hcard⟩ :=
    exists_proper_gap_chordSet Δ hε (inv_le_one_of_one_le₀ (by linarith))
  refine ⟨Q, hQ, hdim.trans hΔ, hsub, ?_⟩
  rw [hε', inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hcard
  refine hcard.trans ?_
  rw [mul_right_comm, bohrLoss]
  gcongr
  exact (pow_mul_pow_le #Δ).trans ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith) (by grind)))

/-- Let `q` be prime and let `X : Finset (ZMod q)` satisfy `#(X + X) ≤ κ * #X` and
`256 * d ≤ #X`, where `d` is `bohrGAPDim κ`. Then `X` has a subset `X₁` with `#X ≤ 8 * #X₁`, and
`X + X - (X + X)` contains a proper progression `Q₁` of dimension at most `d` with
`#X ≤ 8 * bohrLoss d * #Q₁.toFinset`. -/
lemma exists_proper_gap_zmod_subset_add_sub_add_card_le {q : ℕ} {κ : ℝ} (X : Finset (ZMod q))
    (hq : Nat.Prime q) (hκ : 2 ≤ κ)
    (hXX : (X + X).card ≤ κ * X.card)
    (hXlower : 256 * (bohrGAPDim κ : ℝ) ≤ X.card) :
    ∃ (X₁ : Finset (ZMod q)) (Q₁ : GAP (ZMod q)),
      X₁ ⊆ X ∧ X.card ≤ 8 * X₁.card ∧ Q₁.Proper ∧
        (Q₁.dim : ℝ) ≤ bohrGAPDim κ ∧
        Q₁.toFinset ⊆ (X + X) - (X + X) ∧
        X.card ≤ 8 * bohrLoss (bohrGAPDim κ) * Q₁.toFinset.card := by
  have hX : X.Nonempty := nonempty_of_mul_bohrGAPDim_le hXlower
  obtain ⟨m, X₁, φ, hm, hX₁X, hX₁, hφ, hXm, hmY, hYY⟩ :=
    exists_subset_isAddFreimanIso_eight_card_le hq (by linarith) hX hXX
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨Δ, hΔ, hchord⟩ := exists_card_le_deltaBound_chordSet_subset hκ
    ((card_pos.1 (by grind [hX.card_pos])).image φ) hmY hYY
  obtain ⟨Q, hQ, hQdim, hQsub, hQcard⟩ := exists_proper_gap_chordSet_card_le Δ
    (d := bohrGAPDim κ) (Nat.add_le_add_right hΔ 1)
    (by linarith)
  obtain ⟨Q₁, hQ₁, hQ₁dim, hQ₁card, hQ₁sub⟩ :=
    exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso hφ hQ
      (coe_subset.1 (hQsub.trans hchord))
  refine ⟨X₁, Q₁, hX₁X, hX₁, hQ₁, by exact_mod_cast hQ₁dim.trans hQdim,
    hQ₁sub.trans (by gcongr), ?_⟩
  rw [hQ₁card]
  linarith

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GAP.Constructions -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/





/-!
# Progressions containing subset sums and differences

This file defines the subset sums of a list and progressions containing them, as well as a
progression containing the differences of a progression. Chang's covering argument uses them to
put a set covered by translates in a progression.

## Main definitions

* `listSubsetSum l`: the subset sums of a list `l`, that is, the sum of the sets `{0, a}` for the
  entries `a` of `l`.
* `GAP.consBinary P a`: the progression `P + {0, a}`.
* `GAP.consBinaryList P l`: the progression `P` with one step of length `2` added for each entry
  of `l`.
* `GAP.difference P`: a progression containing `P - P`, the sum of `P` and its reflection
  `GAP.neg P`.

## Main statements

* `GAP.add_listSubsetSum_subset_consBinaryList` and `GAP.size_consBinaryList_le`: the progression
  `P.consBinaryList l` contains `P` plus the subset sums of `l`, and has at most `2 ^ l.length`
  times as many coefficient vectors as `P`.
* `GAP.sub_subset_difference` and `GAP.size_difference_le`: the progression `P.difference`
  contains `P - P` and has at most `2 ^ P.dim` times as many coefficient vectors as `P`.
-/



namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

/-! ## Subset sums of a list -/

section ListSubsetSum

variable {G : Type*} [DecidableEq G] [AddCommMonoid G]

/-- The subset sums of a list `l`, over all sets of positions. It is the sum of the sets `{0, a}`
for the entries `a` of `l`. -/
def listSubsetSum (l : List G) : Finset G :=
  (l.map fun a ↦ ({0, a} : Finset G)).sum

@[simp] lemma listSubsetSum_nil : listSubsetSum ([] : List G) = 0 := rfl

lemma listSubsetSum_cons (a : G) (l : List G) :
    listSubsetSum (a :: l) = {0, a} + listSubsetSum l := by
  simp [listSubsetSum]

lemma listSubsetSum_append (l₁ l₂ : List G) :
    listSubsetSum (l₁ ++ l₂) = listSubsetSum l₁ + listSubsetSum l₂ := by
  simp [listSubsetSum]

lemma zero_mem_listSubsetSum (l : List G) : 0 ∈ listSubsetSum l := by
  induction l with
  | nil => simp [listSubsetSum]
  | cons a l ih =>
    rw [listSubsetSum_cons]
    simpa using add_mem_add (mem_insert_self 0 {a}) ih

lemma mem_listSubsetSum_of_mem {l : List G} {x : G} (hx : x ∈ l) : x ∈ listSubsetSum l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [listSubsetSum_cons]
    obtain rfl | hx := List.mem_cons.1 hx
    · simpa using add_mem_add (by simp : x ∈ ({0, x} : Finset G)) (zero_mem_listSubsetSum l)
    · simpa using add_mem_add (by simp : 0 ∈ ({0, a} : Finset G)) (ih hx)

omit [DecidableEq G] [AddCommMonoid G] in
/-- Listing the elements of `k` sets of `m` elements each gives a list of length `m * k`. -/
lemma length_flatMap_toList {l : List (Finset G)} {m : ℕ} (hl : ∀ S ∈ l, #S = m) :
    (l.flatMap Finset.toList).length = m * l.length := by
  rw [List.length_flatMap, List.map_congr_left (g := fun _ ↦ m) (by simpa using hl),
    List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

/-- A sum of one element from each set of a list of sets is a subset sum of the list of all their
elements. -/
lemma sum_subset_listSubsetSum_flatMap_toList (l : List (Finset G)) :
    l.sum ⊆ listSubsetSum (l.flatMap Finset.toList) := by
  induction l with
  | nil => simp
  | cons S l ih =>
    rw [List.sum_cons, List.flatMap_cons, listSubsetSum_append]
    refine add_subset_add ?_ ih
    intro x hx
    exact mem_listSubsetSum_of_mem (mem_toList.2 hx)

end ListSubsetSum

/-! ## Progressions containing sums and differences -/

namespace GAP

variable {G : Type*} [AddCommGroup G]

/-- The progression `{0, a}`, with the step `a` of length `2`. -/
def pair (a : G) : GAP G := ⟨0, Finsupp.single a 1⟩

lemma pair_subset_toFinset_pair [DecidableEq G] (a : G) : {0, a} ⊆ (pair a).toFinset := by
  rw [insert_subset_iff, singleton_subset_iff]
  constructor
  · simpa [pair] using (pair a).origin_mem
  · simpa [pair, eval] using (pair a).eval_mem_toFinset le_rfl

lemma size_pair (a : G) : (pair a).size = 2 := by
  simp [pair, size]

lemma dim_pair_le (a : G) : (pair a).dim ≤ 1 := by
  classical
  exact (card_le_card Finsupp.support_single_subset).trans_eq (card_singleton a)

/-- The progression `P + {0, a}`: the step `a` of length `2` is added to `P`. -/
def consBinary (P : GAP G) (a : G) : GAP G := P + pair a

lemma add_pair_subset_consBinary [DecidableEq G] (P : GAP G) (a : G) :
    P.toFinset + {0, a} ⊆ (P.consBinary a).toFinset := by
  rw [consBinary, toFinset_add]
  exact add_subset_add_left (pair_subset_toFinset_pair a)

lemma dim_consBinary_le (P : GAP G) (a : G) : (P.consBinary a).dim ≤ P.dim + 1 :=
  (P.dim_add_le _).trans (Nat.add_le_add_left (dim_pair_le a) _)

lemma size_consBinary_le (P : GAP G) (a : G) : (P.consBinary a).size ≤ 2 * P.size := by
  rw [mul_comm, ← size_pair a]
  exact P.size_add_le _

/-- The progression `P` with one step of length `2` added for each entry of the list `l`. -/
def consBinaryList (P : GAP G) : List G → GAP G
  | [] => P
  | a :: l => (P.consBinaryList l).consBinary a

lemma add_listSubsetSum_subset_consBinaryList [DecidableEq G] (P : GAP G) (l : List G) :
    P.toFinset + listSubsetSum l ⊆ (P.consBinaryList l).toFinset := by
  induction l with
  | nil => simp [consBinaryList]
  | cons a l ih =>
    rw [listSubsetSum_cons, add_left_comm, add_comm {0, a}]
    exact (add_subset_add_right ih).trans ((P.consBinaryList l).add_pair_subset_consBinary a)

lemma add_subset_consBinaryList_toList [DecidableEq G] {P : GAP G} {S : Finset G}
    (hS : S ⊆ P.toFinset) (W : Finset G) : S + W ⊆ (P.consBinaryList W.toList).toFinset :=
  (add_subset_add hS fun _ hw ↦ mem_listSubsetSum_of_mem (mem_toList.2 hw)).trans
    (P.add_listSubsetSum_subset_consBinaryList W.toList)

lemma dim_consBinaryList_le (P : GAP G) (l : List G) :
    (P.consBinaryList l).dim ≤ P.dim + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [consBinaryList, List.length_cons, ← add_assoc]
    exact ((P.consBinaryList l).dim_consBinary_le a).trans (Nat.add_le_add_right ih 1)

lemma size_consBinaryList_le (P : GAP G) (l : List G) :
    (P.consBinaryList l).size ≤ 2 ^ l.length * P.size := by
  induction l with
  | nil => simp [consBinaryList]
  | cons a l ih =>
    rw [consBinaryList, List.length_cons, pow_succ, mul_comm _ 2, mul_assoc]
    exact ((P.consBinaryList l).size_consBinary_le a).trans (Nat.mul_le_mul_left 2 ih)

/-- The reflection `-P` of a progression `P`, with origin `-P.eval P.bound` and the bound of
`P`. -/
def neg (P : GAP G) : GAP G := ⟨-P.eval P.bound, P.bound⟩

lemma neg_toFinset_subset_toFinset_neg [DecidableEq G] (P : GAP G) :
    -P.toFinset ⊆ P.neg.toFinset := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_neg.1 hz
  obtain ⟨c, hc, rfl⟩ := mem_toFinset.1 hx
  obtain ⟨e, he⟩ := exists_add_of_le hc
  refine mem_toFinset.2 ⟨e, le_add_self.trans_eq he.symm, ?_⟩
  simp only [neg, eval_eq_linearCombination, he, map_add]
  abel

/-- A progression containing `P - P`: the sum of `P` and its reflection. It has the steps of `P`
and the bound `2 • P.bound`. -/
def difference (P : GAP G) : GAP G := P + P.neg

lemma sub_subset_difference [DecidableEq G] (P : GAP G) :
    P.toFinset - P.toFinset ⊆ P.difference.toFinset := by
  rw [difference, toFinset_add, sub_eq_add_neg]
  exact add_subset_add_left P.neg_toFinset_subset_toFinset_neg

lemma sub_subset_difference_of_subset [DecidableEq G] {P : GAP G} {S : Finset G}
    (hS : S ⊆ P.toFinset) : S - S ⊆ P.difference.toFinset :=
  (sub_subset_sub hS hS).trans P.sub_subset_difference

lemma dim_difference_le (P : GAP G) : P.difference.dim ≤ P.dim := by
  classical
  rw [difference, dim, bound_add, Finsupp.support_add_eq_union, neg, union_self]
  rfl

lemma size_difference_le (P : GAP G) : P.difference.size ≤ 2 ^ P.dim * P.size :=
  size_add_le_of_bound_eq rfl

end GAP

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Covering.Packing -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/











/-!
# The packing argument of Chang's proof

This file contains the combinatorial packing argument of Chang's proof. Starting from a finite set
`Q`, one repeatedly adds a set `S ⊆ A` of `m` elements whose translates of the current set are
pairwise disjoint, so that each step multiplies the size of the current set by `m`. When no such
set exists, a maximal family of disjoint translates gives `F ⊆ A` with `#F < m` and
`A ⊆ F + (Q' - Q')`, where `Q'` is the current set.

`ChangFreimanRuzsa.GAP.Constructions` defines progressions containing the sets built in this way.

## Main statements

* `exists_pairwiseDisjoint_vadd_subset_add_sub`: a maximal family of disjoint translates of `Q` by
  elements of `A` covers `A` by `F + (Q - Q)`.
* `exists_card_add_sum_eq_card_mul_pow_and_subset_add_sub`: the packing process stops when at most
  `B` steps are possible.
-/



namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- If `F ⊆ A` is maximal such that the translates `f +ᵥ Q` with `f ∈ F` are pairwise disjoint,
then `A ⊆ F + (Q - Q)`. This is Ruzsa's covering argument. -/
lemma exists_pairwiseDisjoint_vadd_subset_add_sub (A : Finset G) {Q : Finset G}
    (hQ : Q.Nonempty) :
    ∃ F ⊆ A, (F : Set G).PairwiseDisjoint (· +ᵥ Q) ∧ A ⊆ F + (Q - Q) := by
  classical
  obtain ⟨F, hFmax⟩ := {F ∈ A.powerset | (SetLike.coe F).PairwiseDisjoint (· +ᵥ Q)}.exists_maximal
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hFmax
  obtain ⟨hFA, hF⟩ := hFmax.prop
  refine ⟨F, hFA, hF, ?_⟩
  intro a ha
  by_cases haF : a ∈ F
  · exact subset_add_left F hQ.zero_mem_sub haF
  by_cases! H : ∀ b ∈ F, Disjoint (a +ᵥ Q) (b +ᵥ Q)
  · refine (hFmax.not_gt ?_ (ssubset_insert haF)).elim
    rw [insert_subset_iff, coe_insert]
    exact ⟨⟨ha, hFA⟩, hF.insert fun _ hb _ ↦ H _ hb⟩
  obtain ⟨b, hb, hab⟩ := H
  obtain ⟨c, hca, hcb⟩ := not_disjoint_iff.1 hab
  obtain ⟨qa, hqa, rfl⟩ := mem_vadd_finset.1 hca
  obtain ⟨qb, hqb, hqbc⟩ := mem_vadd_finset.1 hcb
  refine mem_add.2 ⟨b, hb, qb - qa, sub_mem_sub hqb hqa, ?_⟩
  rw [vadd_eq_add, vadd_eq_add] at hqbc
  rw [add_sub, hqbc, add_sub_cancel_right]

/-- Either a maximal family of disjoint translates of `Q` by elements of `A` has fewer than `m`
elements, or `A` contains a set `S` of `m` elements with `#(Q + S) = #Q * m`. -/
private lemma exists_subset_add_sub_or_card_add_eq (A : Finset G) {Q : Finset G}
    (hQ : Q.Nonempty) (m : ℕ) :
    (∃ F ⊆ A, #F < m ∧ A ⊆ F + (Q - Q)) ∨ ∃ S ⊆ A, #S = m ∧ #(Q + S) = #Q * m := by
  obtain ⟨F, hFA, hF, hcover⟩ := exists_pairwiseDisjoint_vadd_subset_add_sub A hQ
  obtain h | h := lt_or_ge #F m
  · exact Or.inl ⟨F, hFA, h, hcover⟩
  obtain ⟨S, hSF, hS⟩ := exists_subset_card_eq h
  refine Or.inr ⟨S, hSF.trans hFA, hS, ?_⟩
  rw [add_comm, card_add_iff.2 (pairwiseDisjoint_vadd_iff.1 (hF.subset (coe_subset.2 hSF))), hS,
    mul_comm]

private lemma card_add_sum_cons {Q S : Finset G} {m : ℕ} {l : List (Finset G)}
    (hQS : #(Q + S) = #Q * m) (hl : #(Q + S + l.sum) = #(Q + S) * m ^ l.length) :
    #(Q + (S :: l).sum) = #Q * m ^ (S :: l).length := by
  rw [List.sum_cons, ← add_assoc, hl, hQS, List.length_cons, pow_succ]
  ring

/-- The packing argument of Chang's proof. Starting from `Q`, each step adds a set `S ⊆ A` of `m`
elements whose translates of the current set are pairwise disjoint. If at most `B` such steps are
possible, then there are a list `l` of subsets of `A` of size `m` with
`#(Q + l.sum) = #Q * m ^ l.length`, and a set `F ⊆ A` with `#F < m` and `A ⊆ F + (Q' - Q')`,
where `Q' = Q + l.sum`. The group may be infinite. -/
lemma exists_card_add_sum_eq_card_mul_pow_and_subset_add_sub {A Q : Finset G} (hQ : Q.Nonempty)
    {m : ℕ} (hm : 0 < m) {B : ℕ} (hB : ∀ l : List (Finset G), (∀ S ∈ l, S ⊆ A ∧ #S = m) →
      #(Q + l.sum) = #Q * m ^ l.length → l.length ≤ B) :
    ∃ (l : List (Finset G)) (F : Finset G), (∀ S ∈ l, S ⊆ A ∧ #S = m) ∧
      #(Q + l.sum) = #Q * m ^ l.length ∧ F ⊆ A ∧ #F < m ∧
      A ⊆ F + ((Q + l.sum) - (Q + l.sum)) := by
  obtain ⟨F, hFA, hF, hcover⟩ | ⟨S, hSA, hS, hQS⟩ := exists_subset_add_sub_or_card_add_eq A hQ m
  · exact ⟨[], F, by simp, by simp, hFA, hF, by simpa using hcover⟩
  have hSl {l : List (Finset G)} (hl : ∀ T ∈ l, T ⊆ A ∧ #T = m) :
      ∀ T ∈ S :: l, T ⊆ A ∧ #T = m :=
    List.forall_mem_cons.2 ⟨⟨hSA, hS⟩, hl⟩
  cases B with
  | zero => exact absurd (hB [S] (hSl (by simp)) (by simpa using hQS)) (by simp)
  | succ B =>
    obtain ⟨l, F, hl, hcard, hFA, hF, hcover⟩ :=
      exists_card_add_sum_eq_card_mul_pow_and_subset_add_sub (hQ.add (card_pos.1 (hS ▸ hm))) hm
        (B := B) fun l hl hcard ↦
          Nat.le_of_succ_le_succ (hB _ (hSl hl) (card_add_sum_cons hQS hcard))
    exact ⟨S :: l, F, hSl hl, card_add_sum_cons hQS hcard, hFA, hF,
      by simpa [← add_assoc] using hcover⟩

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Covering.Container -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/









/-!
# A progression containing a set of small doubling

Let `X` be a finite set with `#(X + X) ≤ κ * #X` in an abelian group, and let `X₁ ⊆ X` with
`#X ≤ 8 * #X₁`. Given a proper progression `Q₁` in `X₁ + X₁ - (X₁ + X₁)` that is large compared
with `#X`, as `ChangFreimanRuzsa.BogolyubovRuzsa.ZMod` provides, the following steps put `X` in a
(not necessarily proper) GAP whose dimension, and whose size relative to `#X`, are bounded in terms
of `κ` and of the dimension of `Q₁`. The numbering continues that of the Bogolyubov–Ruzsa lemma.

5. (`exists_length_le_iterationBound_subset_add_sub`) The packing argument adds to `Q₁` sets
   `S ⊆ X₁` of `⌈3 * κ⌉₊` elements, collected in a list `l`, until `X₁ ⊆ F + (Q' - Q')` with
   `#F ≤ ⌈3 * κ⌉₊`, where `Q' = Q₁.toFinset + l.sum`.
6. (`exists_card_le_subset_sub_sub_add`) Let `T = Q' + U`, where `U = listSubsetSum F.toList` is
   the set of subset sums of `F`. It contains `0` and `F`, so `X₁ ⊆ T - T`
   (`add_sub_subset_add_sub_add`), and Ruzsa's covering lemma gives `X ⊆ T - T - (T - T) + W`
   for a set `W` of at most `8 * κ` elements.
7. (`GAP.packingContainer`) Adding to `Q₁` one step of length `2` for each element of the sets
   in `l` and of `F`, doubling twice and adding one step of length `2` for each element of `W`
   gives a progression containing `X`.

`ChangFreimanRuzsa.Int` applies these steps to sets of integers.

All bounds are explicit functions of `κ`. They are collected in `containerExponent`, which
bounds the dimension of the progression containing `X` and the logarithm of its size relative to
`#X`.

## Main definitions

* `containerExponent κ`: the exponent of the progression containing `X`.

## Main statements

* `exists_gap_subset_dim_le_card_le_of_subset_add_sub_add`: steps 5 to 7, in an arbitrary abelian
  group.
* `exists_gap_zmod_subset_dim_le_card_le`: the progression containing `X` in `ZMod q`.
-/



namespace ChangFreimanRuzsa

open Finset
open scoped Pointwise

noncomputable section

/-! ## The bounds

Each definition is an explicit function of `κ` bounding one quantity of the argument. None of
them is optimal.
-/

/-- The number `m = ⌈3 * κ⌉₊` of disjoint translates added at each step of the packing argument.
Since `3 * κ ≤ m`, after `k` steps the size `#Q₁.toFinset * m ^ k` of the current set stays below
the Plünnecke–Ruzsa bound `κ ^ (k + 4) * #X` only if `3 ^ k * #Q₁.toFinset ≤ κ ^ 4 * #X`. -/
def translateCount (κ : ℝ) : ℕ := ⌈3 * κ⌉₊

/-- The bound `3 + 4 * κ + 3 * d * log (8 * d)` on the number of steps of the packing argument,
where `d` is `bohrGAPDim κ`. It bounds `logb 3 (8 * κ ^ 4 * bohrLoss d)`. -/
def iterationBound (κ : ℝ) : ℝ := 3 + 4 * κ + 3 * bohrGAPDim κ * Real.log (8 * bohrGAPDim κ)

/-- The exponent of the progression containing `X`. It bounds the dimension of the progression and
the logarithm of its size relative to `#X`, and `exp (containerExponent κ)` is at least the size
`256 * bohrGAPDim κ` that `#X` has to reach for the Ruzsa model of `X` to contain a Bohr
progression. -/
def containerExponent (κ : ℝ) : ℝ :=
  256 + 3 * bohrGAPDim κ + 12 * κ + 3 * translateCount κ * (iterationBound κ + 1)

lemma iterationBound_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ iterationBound κ := by
  rw [iterationBound]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (bohrGAPDim κ))
    (log_eight_mul_bohrGAPDim_nonneg κ)]

lemma containerExponent_pos {κ : ℝ} (hκ : 2 ≤ κ) : 0 < containerExponent κ := by
  rw [containerExponent]
  nlinarith [iterationBound_nonneg (by linarith : 0 ≤ κ), Nat.cast_nonneg (α := ℝ) (bohrGAPDim κ),
    Nat.cast_nonneg (α := ℝ) (translateCount κ)]

/-- The exponent bounds the dimension of the progression containing `X`. -/
lemma mul_add_bohrGAPDim_add_le_containerExponent {κ : ℝ} (hκ : 2 ≤ κ) :
    8 * κ + bohrGAPDim κ + translateCount κ * (iterationBound κ + 1) ≤ containerExponent κ := by
  rw [containerExponent]
  nlinarith [iterationBound_nonneg (by linarith : 0 ≤ κ), Nat.cast_nonneg (α := ℝ) (bohrGAPDim κ),
    Nat.cast_nonneg (α := ℝ) (translateCount κ)]

/-- The exponent bounds the logarithm of the size of the progression containing `X` relative to
`#X`. -/
lemma mul_add_two_mul_bohrGAPDim_add_le_containerExponent (κ : ℝ) :
    8 * κ + 2 * bohrGAPDim κ + 3 * translateCount κ * (iterationBound κ + 1) + 4 * κ ≤
      containerExponent κ := by
  rw [containerExponent]
  linarith [Nat.cast_nonneg (α := ℝ) (bohrGAPDim κ)]

/-- The exponent is at least `256 + bohrGAPDim κ`. -/
lemma add_bohrGAPDim_le_containerExponent {κ : ℝ} (hκ : 2 ≤ κ) :
    256 + bohrGAPDim κ ≤ containerExponent κ := by
  rw [containerExponent]
  nlinarith [iterationBound_nonneg (by linarith : 0 ≤ κ), Nat.cast_nonneg (α := ℝ) (bohrGAPDim κ),
    Nat.cast_nonneg (α := ℝ) (translateCount κ)]

/-- If `exp (containerExponent κ) < x`, then `256 * bohrGAPDim κ ≤ x`. -/
lemma mul_bohrGAPDim_le_of_exp_lt {κ x : ℝ} (hκ : 2 ≤ κ)
    (hx : Real.exp (containerExponent κ) < x) : 256 * bohrGAPDim κ ≤ x := by
  refine le_trans ?_ ((Real.exp_le_exp.2 (add_bohrGAPDim_le_containerExponent hκ)).trans hx.le)
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (256 : ℝ), Real.add_one_le_exp (bohrGAPDim κ : ℝ),
    Real.exp_pos (bohrGAPDim κ : ℝ), Real.exp_pos (256 : ℝ),
    Nat.cast_nonneg (α := ℝ) (bohrGAPDim κ)]

/-! ## The packing argument -/

section Packing

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

/-- If `Q ⊆ X + X - (X + X)` and every set of the list `l` is contained in `X`, then
`Q + l.sum ⊆ (l.length + 2) • X - 2 • X`. -/
lemma add_sum_subset_nsmul_sub_nsmul {X Q : Finset G} {l : List (Finset G)}
    (hQ : Q ⊆ X + X - (X + X)) (hl : ∀ S ∈ l, S ⊆ X) :
    Q + l.sum ⊆ (l.length + 2) • X - 2 • X := by
  rw [add_nsmul, add_comm (l.length • X), ← sub_add_eq_add_sub, two_nsmul]
  have hsum : l.sum ⊆ l.length • X := by
    induction l with
    | nil => simp
    | cons S l ih =>
      rw [List.sum_cons, List.length_cons, succ_nsmul]
      rw [add_comm (l.length • X) X]
      exact add_subset_add (hl S List.mem_cons_self) (ih fun T hT => hl T (List.mem_cons_of_mem _ hT))
  exact add_subset_add hQ hsum

/-- If `Q ⊆ X + X - (X + X)` and `#(Q + l.sum) = #Q * m ^ l.length` for a list `l` of subsets of
`X` and some `m` with `3 * κ ≤ m`, then `3 ^ l.length * #Q ≤ κ ^ 4 * #X` by the Plünnecke–Ruzsa
inequality. -/
lemma three_pow_mul_card_le {X Q : Finset G} {l : List (Finset G)} {κ : ℝ} {m : ℕ}
    (hX : X.Nonempty) (hκ : 0 < κ) (hm : 3 * κ ≤ m) (hXX : #(X + X) ≤ κ * #X)
    (hQ : Q ⊆ X + X - (X + X)) (hl : ∀ S ∈ l, S ⊆ X)
    (hcard : #(Q + l.sum) = #Q * m ^ l.length) :
    (3 : ℝ) ^ l.length * #Q ≤ κ ^ 4 * #X := by
  have hPR : (#((l.length + 2) • X - 2 • X) : ℝ) ≤ κ ^ (l.length + 4) * #X := by
    have h := (NNRat.cast_le (K := ℝ)).2
      (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X (l.length + 2) 2)
    push_cast [NNRat.cast_pow] at h
    refine h.trans ?_
    gcongr
    exact (div_le_iff₀ (by exact_mod_cast hX.card_pos)).2 hXX
  refine le_of_mul_le_mul_right ?_ (pow_pos hκ l.length)
  calc (3 : ℝ) ^ l.length * #Q * κ ^ l.length = #Q * (3 * κ) ^ l.length := by ring
    _ ≤ #Q * m ^ l.length := by gcongr
    _ = #(Q + l.sum) := by exact_mod_cast hcard.symm
    _ ≤ #((l.length + 2) • X - 2 • X) := by
      exact_mod_cast card_le_card (add_sum_subset_nsmul_sub_nsmul hQ hl)
    _ ≤ κ ^ (l.length + 4) * #X := hPR
    _ = κ ^ 4 * #X * κ ^ l.length := by ring

/-- If `3 ^ k ≤ 8 * κ ^ 4 * bohrLoss (bohrGAPDim κ)`, then `k ≤ iterationBound κ`. -/
lemma le_iterationBound_of_three_pow_le {κ : ℝ} (hκ : 0 < κ) {k : ℕ}
    (h : (3 : ℝ) ^ k ≤ 8 * κ ^ 4 * bohrLoss (bohrGAPDim κ)) : k ≤ iterationBound κ := by
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (bohrLoss_pos (one_le_bohrGAPDim κ)).ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, log_bohrLoss] at hlog
  have hl3 : (1 : ℝ) ≤ Real.log 3 := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
  have hl8 : Real.log 8 ≤ 3 := by
    rw [(by norm_num : (8 : ℝ) = 2 ^ 3), Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  push_cast at hlog
  rw [iterationBound]
  linarith [mul_le_mul_of_nonneg_left hl3 (Nat.cast_nonneg (α := ℝ) k), Real.log_le_self hκ.le]

/-- The packing step of Chang's argument. Let `X₁ ⊆ X` with `#(X + X) ≤ κ * #X`, and let
`Q ⊆ X + X - (X + X)` be nonempty with `#X ≤ 8 * bohrLoss d * #Q`, where `d` is `bohrGAPDim κ`.
Then `#Q ≤ κ ^ 4 * #X`, and there are a list `l` of subsets of `X₁` of size `translateCount κ`,
with `l.length ≤ iterationBound κ`, and a set `F` of at most `translateCount κ` elements with
`X₁ ⊆ F + (Q' - Q')`, where `Q' = Q + l.sum`. -/
lemma exists_length_le_iterationBound_subset_add_sub {X X₁ Q : Finset G} {κ : ℝ}
    (hX : X.Nonempty) (hκ : 0 < κ) (hXX : #(X + X) ≤ κ * #X) (hX₁X : X₁ ⊆ X)
    (hQ : Q.Nonempty) (hQX : Q ⊆ X + X - (X + X))
    (hXQ : #X ≤ 8 * bohrLoss (bohrGAPDim κ) * #Q) :
    ∃ (l : List (Finset G)) (F : Finset G), (∀ S ∈ l, S ⊆ X₁ ∧ #S = translateCount κ) ∧
      l.length ≤ iterationBound κ ∧ #Q ≤ κ ^ 4 * #X ∧
      #F ≤ translateCount κ ∧ X₁ ⊆ F + (Q + l.sum - (Q + l.sum)) := by
  have hgrow {l : List (Finset G)} (hl : ∀ S ∈ l, S ⊆ X₁ ∧ #S = translateCount κ)
      (hcard : #(Q + l.sum) = #Q * translateCount κ ^ l.length) :
      (3 : ℝ) ^ l.length * #Q ≤ κ ^ 4 * #X := by
    obtain ⟨hlX₁, -⟩ := forall₂_and.1 hl
    exact three_pow_mul_card_le hX hκ (Nat.le_ceil _) hXX hQX
      (fun S hS ↦ (hlX₁ S hS).trans hX₁X) hcard
  have hQ₁ : (1 : ℝ) ≤ #Q := by exact_mod_cast hQ.card_pos
  have hB (l : List (Finset G)) (hl : ∀ S ∈ l, S ⊆ X₁ ∧ #S = translateCount κ)
      (hcard : #(Q + l.sum) = #Q * translateCount κ ^ l.length) :
      l.length ≤ ⌈κ ^ 4 * #X⌉₊ := by
    exact_mod_cast (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le :
      (l.length : ℝ) ≤ 3 ^ l.length).trans ((le_mul_of_one_le_right (by positivity) hQ₁).trans
        ((hgrow hl hcard).trans (Nat.le_ceil _)))
  obtain ⟨l, F, hl, hcard, -, hF, hcover⟩ :=
    exists_card_add_sum_eq_card_mul_pow_and_subset_add_sub hQ (Nat.ceil_pos.2 (by linarith)) hB
  refine ⟨l, F, hl, le_iterationBound_of_three_pow_le hκ ?_, ?_, hF.le, hcover⟩
  · refine le_of_mul_le_mul_right ((hgrow hl hcard).trans ?_) (by linarith)
    exact (mul_le_mul_of_nonneg_left hXQ (pow_pos hκ 4).le).trans_eq (by ring)
  · nlinarith [hgrow hl hcard, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := l.length)]

/-- If `F ⊆ U` and `0 ∈ U`, then `F + (S - S) ⊆ S + U - (S + U)`. -/
lemma add_sub_subset_add_sub_add {F S U : Finset G} (hFU : F ⊆ U) (hU : 0 ∈ U) :
    F + (S - S) ⊆ S + U - (S + U) := by
  rw [← add_sub_assoc, add_comm F]
  exact sub_subset_sub (add_subset_add_left hFU) (subset_add_left S hU)

/-- Ruzsa's covering step. If `X₁ ⊆ T - T`, `X₁ ⊆ X`, `#X ≤ 8 * #X₁` and `#(X + X) ≤ κ * #X`,
then `X ⊆ T - T - (T - T) + W` for a set `W` of at most `8 * κ` elements. -/
lemma exists_card_le_subset_sub_sub_add {X X₁ T : Finset G} {κ : ℝ}
    (hκ : 0 ≤ κ) (hXX : #(X + X) ≤ κ * #X) (hX₁ : X₁.Nonempty) (hX₁X : X₁ ⊆ X)
    (hXX₁ : #X ≤ 8 * #X₁) (hcover : X₁ ⊆ T - T) :
    ∃ W : Finset G, #W ≤ 8 * κ ∧ X ⊆ T - T - (T - T) + W := by
  obtain ⟨W, -, hW, hXW⟩ := ruzsa_covering_add (A := X) (K := 8 * κ) hX₁ (by
    linarith [(Nat.cast_le (α := ℝ)).2 (card_le_card (add_subset_add_left (s := X) hX₁X)),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hXX₁ : (#X : ℝ) ≤ 8 * #X₁) hκ])
  exact ⟨W, hW, hXW.trans ((add_subset_add_left (sub_subset_sub hcover hcover)).trans_eq
    (add_comm _ _))⟩

namespace GAP

/-- The progression of the packing argument. Starting from `Q`, it adds one step of length `2` for
each entry of `l`, applies `GAP.difference` twice and adds one step of length `2` for each element
of `W`. If `S ⊆ Q.toFinset + listSubsetSum l`, then it contains `S - S - (S - S) + W`. -/
def packingContainer (Q : GAP G) (l : List G) (W : Finset G) : GAP G :=
  (Q.consBinaryList l).difference.difference.consBinaryList W.toList

lemma sub_sub_add_subset_packingContainer {Q : GAP G} {l : List G} {S : Finset G}
    (hS : S ⊆ Q.toFinset + listSubsetSum l) (W : Finset G) :
    S - S - (S - S) + W ⊆ (Q.packingContainer l W).toFinset :=
  add_subset_consBinaryList_toList (sub_subset_difference_of_subset
    (sub_subset_difference_of_subset (hS.trans (Q.add_listSubsetSum_subset_consBinaryList l)))) W

omit [DecidableEq G] in
lemma dim_packingContainer_le (Q : GAP G) (l : List G) (W : Finset G) :
    (Q.packingContainer l W).dim ≤ Q.dim + l.length + #W := by
  refine (dim_consBinaryList_le _ _).trans ?_
  rw [length_toList]
  exact Nat.add_le_add_right ((dim_difference_le _).trans
    ((dim_difference_le _).trans (dim_consBinaryList_le _ _))) _

omit [DecidableEq G] in
lemma size_packingContainer_le (Q : GAP G) (l : List G) (W : Finset G) :
    (Q.packingContainer l W).size ≤
      2 ^ (#W + 2 * (Q.dim + l.length) + l.length) * Q.size := by
  rw [(by ring : 2 ^ (#W + 2 * (Q.dim + l.length) + l.length) * Q.size =
    2 ^ #W * (2 ^ (Q.dim + l.length) * (2 ^ (Q.dim + l.length) * (2 ^ l.length * Q.size))))]
  refine (size_consBinaryList_le _ _).trans ?_
  rw [length_toList]
  apply Nat.mul_le_mul_left
  refine (size_difference_le _).trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.pow_le_pow_right (by decide) ((dim_difference_le _).trans (dim_consBinaryList_le _ _))
  · refine (size_difference_le _).trans (Nat.mul_le_mul ?_ (size_consBinaryList_le _ _))
    exact Nat.pow_le_pow_right (by decide) (dim_consBinaryList_le _ _)

end GAP

/-- The size bound of the progression containing `X`. If `a ≤ 8 * κ`, `b ≤ bohrGAPDim κ`,
`n ≤ translateCount κ * (iterationBound κ + 1)` and `0 ≤ y ≤ κ ^ 4 * x`, then
`2 ^ (a + 2 * (b + n) + n) * y ≤ exp (containerExponent κ) * x`. -/
private lemma two_pow_mul_le_exp_containerExponent_mul {κ x y : ℝ} {a b n : ℕ} (hκ : 2 ≤ κ)
    (ha : a ≤ 8 * κ) (hb : (b : ℝ) ≤ bohrGAPDim κ)
    (hn : n ≤ translateCount κ * (iterationBound κ + 1)) (hy₀ : 0 ≤ y)
    (hy : y ≤ κ ^ 4 * x) :
    2 ^ (a + 2 * (b + n) + n) * y ≤ Real.exp (containerExponent κ) * x := by
  have h₂ (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le n
  have hκ₄ : κ ^ 4 ≤ Real.exp (4 * κ) := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp κ] : κ ≤ Real.exp κ) 4
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (hy₀.trans hy) (by positivity)
  refine (mul_le_mul (h₂ _) (hy.trans (mul_le_mul_of_nonneg_right hκ₄ hx)) hy₀
    (Real.exp_nonneg _)).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hx
  push_cast
  linarith [mul_add_two_mul_bohrGAPDim_add_le_containerExponent κ]

/-- Let `X` be a nonempty finite subset of an abelian group with `#(X + X) ≤ κ * #X`. Given a
subset `X₁ ⊆ X` with `#X ≤ 8 * #X₁` and a proper progression `Q₁` in `X + X - (X + X)` with the
bounds of `exists_proper_gap_zmod_subset_add_sub_add_card_le`, the set `X` lies in a progression
of dimension at most `E` and of size at most `exp E * #X`, where `E` is `containerExponent κ`. The
group may be infinite. -/
lemma exists_gap_subset_dim_le_card_le_of_subset_add_sub_add
    {κ : ℝ} {X X₁ : Finset G} {Q₁ : GAP G} (hXne : X.Nonempty) (hκ : 2 ≤ κ)
    (hXX : (X + X).card ≤ κ * X.card) (hX₁X : X₁ ⊆ X) (hX₁card : X.card ≤ 8 * X₁.card)
    (hQ₁proper : Q₁.Proper) (hQ₁dimle : (Q₁.dim : ℝ) ≤ bohrGAPDim κ)
    (hQ₁subX : Q₁.toFinset ⊆ (X + X) - (X + X))
    (hQlow : X.card ≤ 8 * bohrLoss (bohrGAPDim κ) * Q₁.toFinset.card) :
    ∃ P : GAP G,
      X ⊆ P.toFinset ∧ P.dim ≤ containerExponent κ ∧
        P.toFinset.card ≤ Real.exp (containerExponent κ) * X.card := by
  obtain ⟨l, F, hl, hlen, hQ₁X, hF, hcover⟩ := exists_length_le_iterationBound_subset_add_sub
    hXne (by linarith) hXX hX₁X Q₁.nonempty hQ₁subX hQlow
  obtain ⟨W, hW, hXW⟩ := exists_card_le_subset_sub_sub_add (by linarith) hXX
    (card_pos.1 (by grind [hXne.card_pos])) hX₁X hX₁card (hcover.trans
      (add_sub_subset_add_sub_add (fun _ hx ↦ mem_listSubsetSum_of_mem (mem_toList.2 hx))
        (zero_mem_listSubsetSum F.toList)))
  obtain ⟨-, hlcard⟩ := forall₂_and.1 hl
  have hlength : ((l.flatMap Finset.toList ++ F.toList).length : ℝ) ≤
      translateCount κ * (iterationBound κ + 1) := by
    rw [List.length_append, length_flatMap_toList hlcard, length_toList]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlen (Nat.cast_nonneg (α := ℝ) (translateCount κ)),
      (by exact_mod_cast hF : (#F : ℝ) ≤ translateCount κ)]
  refine ⟨Q₁.packingContainer (l.flatMap Finset.toList ++ F.toList) W,
    hXW.trans (GAP.sub_sub_add_subset_packingContainer ?_ W), ?_, ?_⟩
  · rw [listSubsetSum_append, ← add_assoc]
    exact add_subset_add_right (add_subset_add_left (sum_subset_listSubsetSum_flatMap_toList l))
  · refine (Nat.cast_le.2 (GAP.dim_packingContainer_le _ _ _)).trans ?_
    push_cast
    linarith [mul_add_bohrGAPDim_add_le_containerExponent hκ]
  · refine (Nat.cast_le.2 ((GAP.card_le_size _).trans (Q₁.size_packingContainer_le _ W))).trans ?_
    rw [← GAP.card_eq_size hQ₁proper]
    push_cast
    exact two_pow_mul_le_exp_containerExponent_mul hκ hW hQ₁dimle hlength (by positivity) hQ₁X

end Packing

/-- Let `q` be prime and let `X : Finset (ZMod q)` satisfy `#(X + X) ≤ κ * #X` and
`256 * d ≤ #X`, where `d` is `bohrGAPDim κ`. Then `X` lies in a GAP of dimension at most `E` and
of size at most `exp E * #X`, where `E` is `containerExponent κ`.

No upper bound on `#X` in terms of `q` is needed, because the Fourier-analytic steps take place in
`ZMod m` with `m ≤ κ ^ 16 * #X`. The lemma `exists_twoProperGAP_dim_le_freimanDim` then bounds the
dimension by the Freiman dimension of `X`. -/
lemma exists_gap_zmod_subset_dim_le_card_le {q : ℕ} {κ : ℝ} (X : Finset (ZMod q))
    (hq : Nat.Prime q) (hκ : 2 ≤ κ)
    (hXX : (X + X).card ≤ κ * X.card)
    (hXlower : 256 * (bohrGAPDim κ : ℝ) ≤ X.card) :
    ∃ P : GAP (ZMod q),
      X ⊆ P.toFinset ∧ P.dim ≤ containerExponent κ ∧
        P.toFinset.card ≤ Real.exp (containerExponent κ) * X.card := by
  obtain ⟨X₁, Q₁, hX₁X, hX₁card, hQ₁proper, hQ₁dimle, hQ₁subX, hQlow⟩ :=
    exists_proper_gap_zmod_subset_add_sub_add_card_le X hq hκ hXX hXlower
  exact exists_gap_subset_dim_le_card_le_of_subset_add_sub_add
    (nonempty_of_mul_bohrGAPDim_le hXlower) hκ hXX hX₁X hX₁card
    hQ₁proper hQ₁dimle hQ₁subX hQlow

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.IntegerLattice -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/





/-!
# Integer lattices in coordinate subspaces

This file defines the coordinatewise inclusion `intVectorToReal` of `ℤ ^ d` into `ℝ ^ d`, the
additive map `Int.castAddHom` applied in each coordinate. For a real subspace `H` of `ℝ ^ d`, it
defines the lattice `H ∩ ℤ ^ d` as `subspaceIntegerLattice H`, a submodule of `H`. When `H` is
spanned by a finite set `S` of integer vectors, `integerGeneratedSubspace_isZLattice` shows that
`H ∩ ℤ ^ d` is a full lattice in `H`, so that its rank is the dimension of `H`. This is the lattice
of Appendix A of Campos, Dahia and Marciano, *On the independence number of sparser random Cayley
graphs*. The file also shows that every point of `ℤ ^ d ⊆ ℝ ^ d` is the image of an integer vector
under `intVectorToReal`, and defines `saturatedSpan S`, the subgroup of integer vectors in the real
span of `S`.
-/



namespace ChangFreimanRuzsa

noncomputable section

/-- The coordinatewise inclusion of integer vectors into real vectors, as an additive map. -/
def intVectorToReal {d : ℕ} : (Fin d → ℤ) →+ (Fin d → ℝ) := (Int.castAddHom ℝ).compLeft (Fin d)

@[simp] lemma intVectorToReal_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    intVectorToReal v i = v i := rfl

lemma intVectorToReal_injective {d : ℕ} :
    Function.Injective (intVectorToReal (d := d)) :=
  Int.cast_injective.comp_left

/-- The standard integer lattice `ℤ ^ d` in `ℝ ^ d`. -/
def standardIntegerLattice (d : ℕ) : Submodule ℤ (Fin d → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))

instance standardIntegerLattice_discrete (d : ℕ) :
    DiscreteTopology (standardIntegerLattice d) :=
  ZSpan.discreteTopology_pi_basisFun

lemma intVectorToReal_mem_standardIntegerLattice {d : ℕ} (v : Fin d → ℤ) :
    intVectorToReal v ∈ standardIntegerLattice d := by
  rw [standardIntegerLattice, (Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ]
  intro i
  exact ⟨v i, by simp⟩

/-- The integer lattice `H ∩ ℤ ^ d` in a real subspace `H` of `ℝ ^ d`, represented as a submodule
of `H`. -/
def subspaceIntegerLattice {d : ℕ} (H : Submodule ℝ (Fin d → ℝ)) : Submodule ℤ H :=
  ZLattice.comap ℝ (standardIntegerLattice d) H.subtype

/-- The real subspace generated by a finite set of integer vectors. -/
def integerGeneratedSubspace {d : ℕ} (S : Finset (Fin d → ℤ)) :
    Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (intVectorToReal '' (S : Set (Fin d → ℤ)))

/-- The real span of the image of a family `v` of integer vectors is the real span of the
family. -/
lemma integerGeneratedSubspace_image_univ {d r : ℕ} (v : Fin r → Fin d → ℤ) :
    integerGeneratedSubspace (Finset.univ.image v) =
      Submodule.span ℝ (Set.range fun j ↦ intVectorToReal (v j)) := by
  simp [integerGeneratedSubspace, ← Set.range_comp, Function.comp_def]

/-- A family of integer vectors is independent over `ℝ` if and only if it is independent over
`ℤ`. -/
@[simp] lemma linearIndependent_intVectorToReal_iff {ι : Type*} {d : ℕ}
    {v : ι → Fin d → ℤ} :
    LinearIndependent ℝ (fun i ↦ intVectorToReal (v i)) ↔ LinearIndependent ℤ v := by
  convert linearIndependent_algebraMap_comp_iff (S := ℝ) (v := v) using 3
  all_goals first | rfl | (funext i j; simp)

/-- The saturation in `ℤ ^ d` of the subgroup generated by `S`: the integer vectors lying in the
real span of `S`. -/
def saturatedSpan {d : ℕ} (S : Finset (Fin d → ℤ)) : Submodule ℤ (Fin d → ℤ) :=
  ((integerGeneratedSubspace S).restrictScalars ℤ).comap intVectorToReal.toIntLinearMap

lemma mem_saturatedSpan {d : ℕ} {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} :
    v ∈ saturatedSpan S ↔ intVectorToReal v ∈ integerGeneratedSubspace S :=
  Iff.rfl

lemma subset_saturatedSpan {d : ℕ} (S : Finset (Fin d → ℤ)) :
    (S : Set (Fin d → ℤ)) ⊆ saturatedSpan S :=
  fun v hv ↦ Submodule.subset_span ⟨v, hv, rfl⟩

lemma span_range_le_saturatedSpan {d r : ℕ} (v : Fin r → Fin d → ℤ) :
    Submodule.span ℤ (Set.range v) ≤ saturatedSpan (Finset.univ.image v) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  apply subset_saturatedSpan
  simp

instance subspaceIntegerLattice_discrete {d : ℕ} (H : Submodule ℝ (Fin d → ℝ)) :
    DiscreteTopology (subspaceIntegerLattice H) :=
  ZLattice.comap_discreteTopology ℝ (standardIntegerLattice d)
    H.subtype.continuous_of_finiteDimensional H.subtype_injective

/-- The integer points of the real span `H` of a finite set `S` of integer vectors span `H`. -/
lemma span_subspaceIntegerLattice_integerGeneratedSubspace {d : ℕ} (S : Finset (Fin d → ℤ)) :
    Submodule.span ℝ
      (subspaceIntegerLattice (integerGeneratedSubspace S) :
        Set (integerGeneratedSubspace S)) = ⊤ := by
  apply Submodule.map_injective_of_injective (integerGeneratedSubspace S).subtype_injective
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hvS, rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨intVectorToReal v, Submodule.subset_span ⟨v, hvS, rfl⟩⟩,
      intVectorToReal_mem_standardIntegerLattice v, rfl⟩

instance integerGeneratedSubspace_isZLattice {d : ℕ} (S : Finset (Fin d → ℤ)) :
    IsZLattice ℝ (subspaceIntegerLattice (integerGeneratedSubspace S)) :=
  ⟨span_subspaceIntegerLattice_integerGeneratedSubspace S⟩

lemma finrank_subspaceIntegerLattice_integerGeneratedSubspace {d : ℕ} (S : Finset (Fin d → ℤ)) :
    Module.finrank ℤ (subspaceIntegerLattice (integerGeneratedSubspace S)) =
      Module.finrank ℝ (integerGeneratedSubspace S) :=
  ZLattice.rank ℝ _

/-! ## Integral representatives of lattice points -/

lemma exists_intVectorToReal_of_mem_standardIntegerLattice {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ standardIntegerLattice d) : ∃ v : Fin d → ℤ, intVectorToReal v = x := by
  rw [standardIntegerLattice, (Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ] at hx
  choose v hv using hx
  refine ⟨v, ?_⟩
  ext i
  simpa using hv i

lemma mem_standardIntegerLattice_of_mem_subspaceIntegerLattice {d : ℕ}
    {H : Submodule ℝ (Fin d → ℝ)} {x : H} (hx : x ∈ subspaceIntegerLattice H) :
    (x : Fin d → ℝ) ∈ standardIntegerLattice d := hx

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.ConvexDilate -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/




/-!
# Cardinality control for dilates of convex lattice sets

Let `K ⊆ ℝ ^ s` be a symmetric convex set containing `0`, and let `E` be the set of integer points
of `K`. Then every finite set of integer points of `n • K` has at most `(2 * n + 1) ^ s * #E`
elements.

The proof reduces coordinates modulo `2 * n + 1`. If two integer points `x, y ∈ n • K` are
congruent modulo `2 * n + 1`, then `(2 * n + 1)⁻¹ • (x - y)` is an integer point of `K`.

## Main statements

* `card_le_pow_mul_card_of_mem_convex_dilate`: the bound `(2 * n + 1) ^ s * #E`.
-/



namespace ChangFreimanRuzsa

open scoped Pointwise

noncomputable section

variable {s : ℕ}

/-- The coordinatewise reduction of an integer vector modulo `N`. -/
def residueVector (N : ℕ) (x : Fin s → ℤ) : Fin s → ZMod N :=
  fun i ↦ x i

/-- The vector of the integer quotients `(x i - y i) / N`. -/
def quotientDifference (N : ℕ) (x y : Fin s → ℤ) : Fin s → ℤ :=
  fun i ↦ (x i - y i).ediv N

/-- If `K` is a symmetric convex set containing `0` and `x, y ∈ n • K`, then
`(2 * n + 1)⁻¹ • (x - y) ∈ K`. -/
lemma inv_smul_sub_mem_of_mem_smul {K : Set (Fin s → ℝ)}
    (hconv : Convex ℝ K) (h0 : (0 : Fin s → ℝ) ∈ K)
    (hsymm : ∀ x ∈ K, -x ∈ K) {n : ℕ} {x y : Fin s → ℝ}
    (hx : x ∈ (n : ℝ) • K) (hy : y ∈ (n : ℝ) • K) :
    ((2 * n + 1 : ℕ) : ℝ)⁻¹ • (x - y) ∈ K := by
  obtain ⟨x₀, hx₀, rfl⟩ := Set.mem_smul_set.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Set.mem_smul_set.mp hy
  have hmid : (2 : ℝ)⁻¹ • (x₀ - y₀) ∈ K := by
    convert hconv hx₀ (hsymm y₀ hy₀)
        (by positivity : 0 ≤ (2 : ℝ)⁻¹) (by positivity : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1) using 1
    module
  convert hconv.smul_mem_of_zero_mem h0 hmid (t := 2 * n / (2 * n + 1))
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩ using 1
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  field_simp
  ring

lemma dvd_sub_of_residueVector_eq {N : ℕ} {x y : Fin s → ℤ}
    (hxy : residueVector N x = residueVector N y) (i : Fin s) :
    (N : ℤ) ∣ x i - y i :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) N).mp (congr_fun hxy i).symm

lemma natCast_mul_quotientDifference {N : ℕ} {x y : Fin s → ℤ}
    (hxy : residueVector N x = residueVector N y) :
    (fun i ↦ (N : ℤ) * quotientDifference N x y i) = x - y := by
  funext i
  exact Int.mul_ediv_cancel' (dvd_sub_of_residueVector_eq hxy i)

lemma intVectorToReal_quotientDifference {N : ℕ} (hN : N ≠ 0) {x y : Fin s → ℤ}
    (hxy : residueVector N x = residueVector N y) :
    intVectorToReal (quotientDifference N x y) =
      (N : ℝ)⁻¹ • (intVectorToReal x - intVectorToReal y) := by
  ext i
  simp only [intVectorToReal_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [inv_mul_eq_div, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast congr_fun (natCast_mul_quotientDifference hxy) i

/-- Let `K ⊆ ℝ ^ s` be a symmetric convex set containing `0` and let `E` be the set of integer
points of `K`. A finite set `T` of integer points of `n • K` has at most `(2 * n + 1) ^ s * #E`
elements. -/
lemma card_le_pow_mul_card_of_mem_convex_dilate
    {E T : Finset (Fin s → ℤ)} {K : Set (Fin s → ℝ)}
    (hconv : Convex ℝ K) (h0 : (0 : Fin s → ℝ) ∈ K) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hE : ∀ v : Fin s → ℤ, v ∈ E ↔ intVectorToReal v ∈ K)
    {n : ℕ} (hT : ∀ v ∈ T, intVectorToReal v ∈ (n : ℝ) • K) :
    T.card ≤ (2 * n + 1) ^ s * E.card := by
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := residueVector (2 * n + 1)) (s := T) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      E.card ?_ |>.trans (by simp [mul_comm])
  intro b _
  obtain hfiber | ⟨y, hy⟩ := ({a ∈ T | residueVector (2 * n + 1) a = b}).eq_empty_or_nonempty
  · simp [hfiber]
  obtain ⟨hyT, rfl⟩ := Finset.mem_filter.mp hy
  apply Finset.card_le_card_of_injOn (quotientDifference (2 * n + 1) · y)
  · intro x hx
    obtain ⟨hxT, hres⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_coe, hE, intVectorToReal_quotientDifference (by grind) hres]
    exact inv_smul_sub_mem_of_mem_smul hconv h0 hsymm (hT x hxT) (hT y hyT)
  · intro x hx z hz hxz
    obtain ⟨-, hxres⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hzres⟩ := Finset.mem_filter.mp hz
    refine sub_left_inj.mp (?_ : x - y = z - y)
    rw [← natCast_mul_quotientDifference hxres, ← natCast_mul_quotientDifference hzres]
    simp only at hxz
    rw [hxz]

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.Gauge -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/






/-!
# Shortest lattice vectors with respect to a symmetric convex body

Let `K` be a closed bounded convex neighborhood of the origin in a real normed space `E` and let `L`
be a discrete subgroup of `E`. This file proves the facts about `gauge K` and `L` that the induction
along shortest lattice vectors in `ChangFreimanRuzsa.GeometryOfNumbers.GaugeInduction` uses. They
involve only the body and its gauge, and no measure theory.

## Main statements

- `mem_smul_iff_gauge_le`: for `0 ≤ t`, `x ∈ t • K` if and only if `gauge K x ≤ t`.
- `exists_mem_ne_zero_forall_gauge_le`: a nonzero discrete subgroup has a nonzero vector of least
  gauge.
- `exists_intCast_smul_eq_of_gauge_min`: a nonzero lattice vector of least gauge is primitive.
- `exists_mem_gauge_le_of_mem_map` and `gauge_le_two_mul_of_mem_map`: let `π` be a linear map
  with kernel `ℝ ∙ v` for a shortest lattice vector `v`. A vector of `L.map π` in `t • π '' K`
  lifts to a vector of `L` of gauge at most `t + gauge K v / 2`, and if it is nonzero, then
  `gauge K v ≤ 2 * t`.
- `neg_mem_image` and `exists_pos_forall_le_norm_apply`: the projected body is symmetric, and the
  nonzero projected lattice vectors have norm bounded below.
-/



namespace ChangFreimanRuzsa

namespace ConvexGeometry

open scoped Pointwise Topology

open Metric

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {L : AddSubgroup E}

/-! ## Dilates of a convex body -/

/-- For `0 ≤ t`, a point `x` lies in the dilate `t • K` of a closed bounded convex neighborhood
`K` of the origin if and only if `gauge K x ≤ t`. -/
lemma mem_smul_iff_gauge_le (hconv : Convex ℝ K) (hclosed : IsClosed K) (hK₀ : K ∈ 𝓝 0)
    (hbdd : Bornology.IsVonNBounded ℝ K) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    x ∈ t • K ↔ gauge K x ≤ t := by
  refine ⟨gauge_le_of_mem ht, ?_⟩
  intro hx
  obtain rfl | htpos := ht.eq_or_lt
  · rw [(gauge_eq_zero (absorbent_nhds_zero hK₀) hbdd).mp (hx.antisymm (gauge_nonneg x))]
    exact Set.zero_mem_smul_set (mem_of_mem_nhds hK₀)
  · rwa [Set.mem_smul_set_iff_inv_smul_mem₀ htpos.ne', ← hclosed.closure_eq,
      ← gauge_le_one_iff_mem_closure hconv hK₀, gauge_smul_of_nonneg (inv_nonneg.mpr ht),
      smul_eq_mul, inv_mul_le_one₀ htpos]

/-! ## Shortest lattice vectors -/

/-- A discrete subgroup `L ≠ ⊥` of a proper space has a nonzero vector of least gauge with respect
to a closed bounded convex neighborhood `K` of the origin. For a nonzero `x ∈ L`, the nonzero
vectors of `L` in `gauge K x • K` form a finite set, and a vector of least gauge in it has least
gauge among the nonzero vectors of `L`. -/
lemma exists_mem_ne_zero_forall_gauge_le [ProperSpace E] [DiscreteTopology L] (hconv : Convex ℝ K)
    (hclosed : IsClosed K) (hK₀ : K ∈ 𝓝 0) (hbdd : Bornology.IsBounded K) {x : E} (hxL : x ∈ L)
    (hx : x ≠ 0) : ∃ v ∈ L, v ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y := by
  have hmem := mem_smul_iff_gauge_le hconv hclosed hK₀
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hbdd) (gauge_nonneg (s := K) x)
  have hxS : x ∈ (gauge K x • K ∩ L) \ {0} := ⟨⟨(hmem x).mpr le_rfl, hxL⟩, hx⟩
  obtain ⟨v, ⟨⟨-, hvL⟩, hv⟩, hmin⟩ := Set.exists_min_image _ (gauge K)
    (finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete (hbdd.smul₀ _)
      AddSubgroup.isClosed_of_discrete).sdiff ⟨x, hxS⟩
  refine ⟨v, hvL, hv, ?_⟩
  intro y hyL hy
  by_cases hyK : y ∈ gauge K x • K
  · exact hmin y ⟨⟨hyK, hyL⟩, hy⟩
  · exact (hmin x hxS).trans (not_le.mp (hyK ∘ (hmem y).mpr)).le

/-- Rounding along a lattice direction: a point differing from a point of gauge at most `t` by a
real multiple of `v` can be moved by an integer multiple of `v` to a point of gauge at most
`t + gauge K v / 2`. -/
lemma exists_int_gauge_sub_intCast_smul_le (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0)
    (hsymm : ∀ x ∈ K, -x ∈ K) {s t : ℝ} {y z v : E} (hz : gauge K z ≤ t)
    (hy : y = z + s • v) : ∃ m : ℤ, gauge K (y - (m : ℝ) • v) ≤ t + gauge K v / 2 := by
  use round s
  rw [hy, add_sub_assoc, ← sub_smul]
  refine (gauge_add_le hconv (absorbent_nhds_zero hK₀) _ _).trans (add_le_add hz ?_)
  rw [gauge_smul ((balanced_iff_neg_mem hconv).mpr hsymm), Real.norm_eq_abs, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using abs_sub_round s) (gauge_nonneg v)

/-- A nonzero lattice vector of least gauge is primitive: every lattice point on its line is an
integer multiple of it. -/
lemma exists_intCast_smul_eq_of_gauge_min (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K)
    {v w : E} (hv : v ∈ L) (hvpos : 0 < gauge K v)
    (hmin : ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y) (hw : w ∈ L) {s : ℝ} (hws : w = s • v) :
    ∃ m : ℤ, w = (m : ℝ) • v := by
  use round s
  by_contra hne
  refine (hmin _ (L.sub_mem hw ?_) (sub_ne_zero_of_ne hne)).not_gt ?_
  · rw [Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem hv _
  · rw [hws, ← sub_smul, gauge_smul ((balanced_iff_neg_mem hconv).mpr hsymm), Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round s) hvpos.le]

/-! ## Projecting along a shortest lattice vector -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Let `π` be a linear map with kernel `ℝ ∙ v` for some `v ∈ L`. A vector of `L.map π` in the
dilate `t • π '' K` lifts to a vector of `L` of gauge at most `t + gauge K v / 2`. Any lift differs
from a point of `t • K` by a multiple of `v`, and rounding that multiple adds at most
`gauge K v / 2`. -/
lemma exists_mem_gauge_le_of_mem_map (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0)
    (hsymm : ∀ x ∈ K, -x ∈ K) {π : E →ₗ[ℝ] F} {v : E} (hv : v ∈ L) (hπv : π v = 0)
    (hker : ∀ x, π x = 0 → ∃ s : ℝ, x = s • v) {t : ℝ} (ht : 0 ≤ t) {w : F}
    (hwL : w ∈ L.map (π : E →+ F)) (hwK : w ∈ t • π '' K) :
    ∃ y ∈ L, π y = w ∧ gauge K y ≤ t + gauge K v / 2 := by
  obtain ⟨y, hyL, rfl⟩ := AddSubgroup.mem_map.mp hwL
  obtain ⟨_, ⟨x, hxK, rfl⟩, hxy⟩ := hwK
  obtain ⟨s, hs⟩ := hker (y - t • x) (by simpa [sub_eq_zero] using hxy.symm)
  obtain ⟨m, hm⟩ := exists_int_gauge_sub_intCast_smul_le hconv hK₀ hsymm
    (gauge_le_of_mem ht (Set.smul_mem_smul_set hxK)) (sub_eq_iff_eq_add'.mp hs)
  refine ⟨y - (m : ℝ) • v, L.sub_mem hyL ?_, by simp [hπv], hm⟩
  rw [Int.cast_smul_eq_zsmul]
  exact L.zsmul_mem hv _

/-- Let `π` be a linear map with kernel `ℝ ∙ v` for a nonzero vector `v ∈ L` of least gauge. If a
nonzero vector of `L.map π` lies in `t • π '' K`, then `gauge K v ≤ 2 * t`, since its lift is a
nonzero vector of `L` of gauge at most `t + gauge K v / 2`. -/
lemma gauge_le_two_mul_of_mem_map (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0)
    (hsymm : ∀ x ∈ K, -x ∈ K) {π : E →ₗ[ℝ] F} {v : E} (hv : v ∈ L) (hπv : π v = 0)
    (hker : ∀ x, π x = 0 → ∃ s : ℝ, x = s • v) (hmin : ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y)
    {t : ℝ} (ht : 0 ≤ t) {w : F} (hwL : w ∈ L.map (π : E →+ F)) (hw : w ≠ 0)
    (hwK : w ∈ t • π '' K) : gauge K v ≤ 2 * t := by
  obtain ⟨y, hyL, rfl, hy⟩ := exists_mem_gauge_le_of_mem_map hconv hK₀ hsymm hv hπv hker ht hwL hwK
  linarith [hmin y hyL (ne_of_apply_ne π (by simpa using hw))]

/-- The image of a symmetric set under a linear map is symmetric. -/
lemma neg_mem_image (hsymm : ∀ x ∈ K, -x ∈ K) {π : E →ₗ[ℝ] F} ⦃y : F⦄ (hy : y ∈ π '' K) :
    -y ∈ π '' K := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨-x, hsymm x hx, map_neg π x⟩

/-- Let `p` be a linear map with `p v = 0` for some `v ∈ L` and `y - p y ∈ ℝ ∙ v` for every `y`.
Then the norms of the nonzero vectors of `L.map p` are bounded below by a positive constant.

Subtracting the nearest integer multiple of `v` moves a vector `y ∈ L` with `‖p y‖ ≤ 1` into the
ball of radius `‖v‖ + 1` without changing `p y`, and that ball meets `L` in finitely many points. -/
lemma exists_pos_forall_le_norm_apply [ProperSpace E] [DiscreteTopology L] {p : E →ₗ[ℝ] E}
    {v : E} (hv : v ∈ L) (hpv : p v = 0) (hsplit : ∀ y, ∃ s : ℝ, y - p y = s • v) :
    ∃ r, 0 < r ∧ ∀ y ∈ L, p y ≠ 0 → r ≤ ‖p y‖ := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_eq_singleton_of_mem_discrete
    ((finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (isBounded_closedBall (x := 0) (r := ‖v‖ + 1))
      AddSubgroup.isClosed_of_discrete).image p).isDiscrete
    ⟨0, ⟨mem_closedBall_self (by positivity), L.zero_mem⟩, map_zero p⟩
  refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
  intro y hy hpy
  by_contra! hlt
  obtain ⟨s, hs⟩ := hsplit y
  refine hpy (Set.mem_singleton_iff.mp (hball ▸ ⟨?_, y - (round s : ℝ) • v, ⟨?_, ?_⟩, ?_⟩))
  · exact mem_ball_zero_iff.mpr (hlt.trans_le (min_le_left _ _))
  · rw [mem_closedBall_zero_iff, ← sub_add_sub_cancel y (p y), hs, add_sub_left_comm, ← sub_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg v, abs_sub_round s, hlt.trans_le (min_le_right ε 1)]
  · rw [Int.cast_smul_eq_zsmul]
    exact L.sub_mem hy (L.zsmul_mem hv _)
  · simp [hpv]

end

end ConvexGeometry

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.GaugeBox -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/










/-!
# Gauge bounds for lattice coefficient boxes

Let `L` be a subgroup of a real normed space `E` and let `K ⊆ E` be a symmetric convex
neighborhood of `0`. Consider linearly independent vectors `b : Fin s → E` in `L` and half-widths
`m : Fin s → ℕ` such that every point of `K ∩ L` is `∑ i, c i • b i` with `c ∈ intBox m`, and
`m i * gauge K (b i) ≤ A` for every `i`. Then every combination `∑ i, c i • b i` with
`c ∈ intBox m` has gauge at most `s * A`. For the lattice `ℤ ^ s ⊆ ℝ ^ s` and `A = a : ℕ`, the
coefficient box therefore maps into `(s * a) • K`, and the residue estimate
`card_le_pow_mul_card_of_mem_convex_dilate` bounds the size of the symmetric GAP `symmetricGAP b m`.

The file also defines the gauge bounds `A 0 = 0`, `A (s + 1) = 1 + 4 * s * A s` of the
shortest-vector induction and proves the elementary facts that the induction uses.

## Main definitions

* `latticeBoxGaugeBound`: the gauge bounds `A s`.
* `latticeBoxFactor`: the factor `(2 * (s * A s) + 1) ^ s`.

## Main statements

* `exists_mem_ne_zero_gauge_pos_forall_gauge_le`: a discrete subgroup has a nonzero vector of
  least gauge.
* `exists_proper_gap_card_le_of_gauge_le`: the integer points `D` of `K ⊆ ℝ ^ s` lie in a proper
  GAP of dimension at most `s` with at most `(2 * (s * a) + 1) ^ s * #D` elements.
-/



namespace ChangFreimanRuzsa

open scoped Pointwise Topology

open ConvexGeometry Metric

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {K : Set E}

/-- The gauge bounds `A 0 = 0` and `A (s + 1) = 1 + 4 * s * A s` of the shortest-vector
induction. -/
def latticeBoxGaugeBound : ℕ → ℕ
  | 0 => 0
  | s + 1 => 1 + 4 * s * latticeBoxGaugeBound s

/-- The factor `(2 * (s * latticeBoxGaugeBound s) + 1) ^ s`. -/
def latticeBoxFactor (s : ℕ) : ℕ :=
  (2 * (s * latticeBoxGaugeBound s) + 1) ^ s

lemma latticeBoxGaugeBound_le_pow (s : ℕ) :
    latticeBoxGaugeBound s ≤ (4 * s + 1) ^ s := by
  induction s with
  | zero => simp [latticeBoxGaugeBound]
  | succ s ih =>
      rw [latticeBoxGaugeBound, pow_succ]
      nlinarith [Nat.mul_le_mul_left (4 * s)
        (ih.trans (Nat.pow_le_pow_left (by grind : 4 * s + 1 ≤ 4 * (s + 1) + 1) s)),
        (one_le_pow₀ (by grind) : 1 ≤ (4 * (s + 1) + 1) ^ s)]

lemma latticeBoxFactor_le_pow (s : ℕ) :
    latticeBoxFactor s ≤ (4 * s + 1) ^ ((s + 2) * s) := by
  rw [latticeBoxFactor, pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  nlinarith [Nat.mul_le_mul_left (2 * s) (latticeBoxGaugeBound_le_pow s),
    Nat.mul_le_mul_left ((4 * s + 1) ^ s) (by nlinarith : 2 * s + 1 ≤ (4 * s + 1) ^ 2),
    (one_le_pow₀ (by grind) : 1 ≤ (4 * s + 1) ^ s)]

/-- If `K ∩ L` spans `E` and `π : E →ₗ[ℝ] F` is surjective, then `π '' K ∩ L.map π` spans `F`. -/
lemma span_inter_image_map_eq_top
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : AddSubgroup E} {π : E →ₗ[ℝ] F} (hπ : Function.Surjective π)
    (hspan : Submodule.span ℝ (K ∩ (L : Set E)) = ⊤) :
    Submodule.span ℝ
      ((π '' K) ∩ ((L.map (π : E →+ F)) : Set F)) = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hπ, LinearMap.range_eq_map, ← hspan,
    Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨x, ⟨hxK, hxL⟩, rfl⟩
  exact ⟨⟨x, hxK, rfl⟩, AddSubgroup.mem_map_of_mem _ hxL⟩

/-- If `K` is a compact convex neighborhood of `0` and `K ∩ L` spans the nontrivial space `E`,
then `L` has a nonzero point `v` of positive minimal gauge among the nonzero points of `L`. -/
lemma exists_mem_ne_zero_gauge_pos_forall_gauge_le [FiniteDimensional ℝ E] [Nontrivial E]
    {L : AddSubgroup E} [DiscreteTopology L] (hconv : Convex ℝ K)
    (hcompact : IsCompact K) (hK₀ : K ∈ 𝓝 0)
    (hspan : Submodule.span ℝ (K ∩ (L : Set E)) = ⊤) :
    ∃ v ∈ L, v ≠ 0 ∧ 0 < gauge K v ∧ ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y := by
  obtain ⟨x, ⟨-, hxL⟩, hx₀⟩ : ∃ x ∈ K ∩ (L : Set E), x ≠ 0 := by
    by_contra! h
    exact top_ne_bot (hspan.symm.trans (Submodule.span_eq_bot.mpr h))
  obtain ⟨v, hvL, hv₀, hmin⟩ :=
    exists_mem_ne_zero_forall_gauge_le hconv hcompact.isClosed hK₀ hcompact.isBounded hxL hx₀
  exact ⟨v, hvL, hv₀, (gauge_pos (absorbent_nhds_zero hK₀)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hcompact.isBounded)).mpr hv₀, hmin⟩

/-- If `m i * gauge K (step i) ≤ A` for every `i`, then every combination `∑ i, c i • step i` with
`c ∈ intBox m` has gauge at most `s * A`. -/
lemma gauge_sum_intCast_smul_le_mul
    (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0) (hsymm : ∀ x ∈ K, -x ∈ K)
    {step : Fin s → E} {m : Fin s → ℕ} {A : ℝ}
    (hend : ∀ i, m i * gauge K (step i) ≤ A)
    {c : Fin s → ℤ} (hc : c ∈ intBox m) :
    gauge K (∑ i, (c i : ℝ) • step i) ≤ s * A := by
  refine (gauge_sum_le hconv (absorbent_nhds_zero hK₀) Finset.univ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ A ?_).trans_eq (by simp)
  intro i _
  rw [gauge_smul ((balanced_iff_neg_mem hconv).mpr hsymm), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right ?_ (gauge_nonneg (step i))).trans (hend i)
  exact_mod_cast mem_intBox.mp hc i

lemma intVectorToReal_stepsHom (step : Fin s → (Fin s → ℤ)) (c : Fin s → ℤ) :
    intVectorToReal (stepsHom step c) =
      ∑ i, (c i : ℝ) • intVectorToReal (step i) := by
  rw [stepsHom_apply, map_sum]
  congr with i : 1
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- Integer vectors that are linearly independent over `ℝ` are independent over `ℤ`. -/
lemma injective_stepsHom_of_linearIndependent {step : Fin s → (Fin s → ℤ)}
    (h : LinearIndependent ℝ fun i ↦ intVectorToReal (step i)) :
    Function.Injective (stepsHom step) := by
  intro c c' hcc'
  have hreal := congr_arg intVectorToReal hcc'
  rw [intVectorToReal_stepsHom, intVectorToReal_stepsHom] at hreal
  funext i
  simpa [sub_eq_zero] using Fintype.linearIndependent_iff.mp h (fun j ↦ ((c j - c' j : ℤ) : ℝ))
    (by simpa [sub_smul, sub_eq_zero] using hreal) i

/-- Let `K ⊆ ℝ ^ s` be a compact symmetric convex neighborhood of `0` with integer points `D`.
Let `b : Fin s → ℝ ^ s` be linearly independent integer vectors and `m : Fin s → ℕ` such that
every integer point of `K` is `∑ i, c i • b i` with `c ∈ intBox m`, and `m i * gauge K (b i) ≤ a`
for every `i`. Then `D` lies in a proper GAP of dimension at most `s` with at most
`(2 * (s * a) + 1) ^ s * #D` elements. -/
lemma exists_proper_gap_card_le_of_gauge_le {D : Finset (Fin s → ℤ)} {K : Set (Fin s → ℝ)}
    (hconv : Convex ℝ K) (hcompact : IsCompact K) (hK₀ : K ∈ 𝓝 0) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hD : ∀ v, v ∈ D ↔ intVectorToReal v ∈ K) {a : ℕ} {b : Fin s → Fin s → ℝ}
    {m : Fin s → ℕ}
    (hbL : ∀ i, b i ∈ (⊤ : AddSubgroup (Fin s → ℤ)).map intVectorToReal)
    (hb : LinearIndependent ℝ b)
    (hcover : ∀ x ∈ K, x ∈ (⊤ : AddSubgroup (Fin s → ℤ)).map intVectorToReal →
      ∃ c ∈ intBox m, ∑ i, (c i : ℝ) • b i = x)
    (hgauge : ∀ i, m i * gauge K (b i) ≤ a) :
    ∃ P : GAP (Fin s → ℤ), P.Proper ∧ D ⊆ P.toFinset ∧ P.dim ≤ s ∧
      P.toFinset.card ≤ (2 * (s * a) + 1) ^ s * D.card := by
  choose step _ hstep using fun i ↦ AddSubgroup.mem_map.mp (hbL i)
  obtain rfl : (fun i ↦ intVectorToReal (step i)) = b := funext hstep
  have hinj := injective_stepsHom_of_linearIndependent hb
  refine ⟨symmetricGAP step m, proper_symmetricGAP_of_injective hinj, ?_, dim_symmetricGAP_le,
    card_symmetricGAP_le.trans ?_⟩
  · intro x hx
    obtain ⟨c, hc, hcx⟩ := hcover _ ((hD x).mp hx)
      (AddSubgroup.mem_map_of_mem _ (AddSubgroup.mem_top x))
    obtain rfl := intVectorToReal_injective ((intVectorToReal_stepsHom step c).trans hcx)
    exact stepsHom_mem_symmetricGAP (mem_intBox.mp hc)
  · rw [← card_intBox, ← Finset.card_image_of_injective _ hinj]
    apply card_le_pow_mul_card_of_mem_convex_dilate hconv (mem_of_mem_nhds hK₀) hsymm hD
    intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_smul_iff_gauge_le hconv hcompact.isClosed hK₀
      ((NormedSpace.isVonNBounded_iff ℝ).mpr hcompact.isBounded) (by positivity),
      intVectorToReal_stepsHom]
    exact_mod_cast gauge_sum_intCast_smul_le_mul hconv hK₀ hsymm hgauge hc

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Properization.ExponentialBounds -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/




/-!
# Exponential bounds for properization

Each step of the properization of a GAP of dimension `d` costs a factor
`exp (C * (d + 2) ^ 2 * log (d + 2))` for a constant `C`, and the steps lower the dimension. This
file bounds the factors of one step and shows that they telescope to
`exp (C * (d + 2) ^ 3 * log (d + 2))`. The bounds come from writing each factor as a power of
`d + 2`.

## Main statements

* `latticeBoxFactor_le_add_two_pow`: `latticeBoxFactor k` is at most `(d + 2) ^ (2 * (d + 1) ^ 2)`
  for `k ≤ d`.
* `latticeBoxFactor_mul_pow_le_exp`, `latticeBoxFactor_mul_two_pow_le_exp` and
  `two_mul_two_mul_add_one_pow_le_exp`: the factors of one step are at most
  `exp (2 * (d + 2) ^ 2 * log (d + 2))`.
* `mul_pow_three_mul_log_add_le`: for `e < d`,
  `A * (e + 2) ^ 3 * log (e + 2) + A * (d + 2) ^ 2 * log (d + 2) ≤ A * (d + 2) ^ 3 * log (d + 2)`.
-/



namespace ChangFreimanRuzsa

lemma log_add_two_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.log (x + 2) :=
  Real.log_pos (by linarith)

/-- For `0 ≤ x`, `2 * (x + 2) ^ 2 * log (x + 2) ≤ (x + 2) ^ 3 * log (x + 2)`. -/
lemma two_mul_add_two_sq_mul_log_le {x : ℝ} (hx : 0 ≤ x) :
    2 * (x + 2) ^ 2 * Real.log (x + 2) ≤ (x + 2) ^ 3 * Real.log (x + 2) := by
  nlinarith [mul_nonneg (mul_nonneg hx (sq_nonneg (x + 2))) (log_add_two_pos hx).le]

/-- The map `x ↦ (x + 2) ^ 3 * log (x + 2)` is monotone on `Set.Ici 0`. -/
lemma add_two_pow_three_mul_log_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (x + 2) ^ 3 * Real.log (x + 2) ≤ (y + 2) ^ 3 * Real.log (y + 2) :=
  mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 3)
    (Real.log_le_log (by linarith) (by linarith)) (log_add_two_pos hx).le
    (pow_nonneg (by linarith) 3)

/-- If `n ≤ y`, then `(d + 2) ^ n ≤ exp (y * log (d + 2))`. -/
lemma add_two_pow_le_exp_mul_log {d n : ℕ} {y : ℝ} (hny : (n : ℝ) ≤ y) :
    ((d : ℝ) + 2) ^ n ≤ Real.exp (y * Real.log ((d : ℝ) + 2)) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  exact mul_le_mul_of_nonneg_right hny (log_add_two_pos d.cast_nonneg).le

/-- For `k ≤ d`, `latticeBoxFactor k` is at most `(d + 2) ^ (2 * (d + 1) ^ 2)`. -/
lemma latticeBoxFactor_le_add_two_pow {k d : ℕ} (hkd : k ≤ d) :
    latticeBoxFactor k ≤ (d + 2) ^ (2 * (d + 1) ^ 2) := by
  rw [pow_mul (d + 2)]
  exact (latticeBoxFactor_le_pow k).trans
    ((Nat.pow_le_pow_left (by nlinarith : 4 * k + 1 ≤ (d + 2) ^ 2) _).trans
      (Nat.pow_le_pow_right (by positivity) (by nlinarith : (k + 2) * k ≤ (d + 1) ^ 2)))

/-- For `r ≤ d`, the factor `latticeBoxFactor (d - r) * ((2 * r + 4) * (2 * (2 * r + 1) + 1)) ^ d`
of one quotient step is at most `exp (2 * (d + 2) ^ 2 * log (d + 2))`. -/
lemma latticeBoxFactor_mul_pow_le_exp {r d : ℕ} (hrd : r ≤ d) :
    (latticeBoxFactor (d - r) : ℝ) * ((2 * (r : ℝ) + 4) * (2 * (2 * (r : ℝ) + 1) + 1)) ^ d ≤
      Real.exp (2 * ((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2)) := by
  have hr : (r : ℝ) ≤ d := Nat.cast_le.mpr hrd
  calc (latticeBoxFactor (d - r) : ℝ) * ((2 * (r : ℝ) + 4) * (2 * (2 * (r : ℝ) + 1) + 1)) ^ d
      ≤ ((d : ℝ) + 2) ^ (2 * (d + 1) ^ 2) * (((d : ℝ) + 2) ^ 4) ^ d := by
        gcongr
        · exact_mod_cast latticeBoxFactor_le_add_two_pow (Nat.sub_le d r)
        · nlinarith [mul_le_mul hr hr (Nat.cast_nonneg r) (Nat.cast_nonneg d),
            pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 3, pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 4,
            Nat.cast_nonneg (α := ℝ) r]
    _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact add_two_pow_le_exp_mul_log (by push_cast; nlinarith)

/-- For `k ≤ d`, `latticeBoxFactor k * 2 ^ d ≤ exp (2 * (d + 2) ^ 2 * log (d + 2))`. -/
lemma latticeBoxFactor_mul_two_pow_le_exp {k d : ℕ} (hkd : k ≤ d) :
    (latticeBoxFactor k : ℝ) * 2 ^ d ≤
      Real.exp (2 * ((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2)) := by
  calc (latticeBoxFactor k : ℝ) * 2 ^ d
      ≤ ((d : ℝ) + 2) ^ (2 * (d + 1) ^ 2) * ((d : ℝ) + 2) ^ d := by
        gcongr
        · exact_mod_cast latticeBoxFactor_le_add_two_pow hkd
        · linarith [d.cast_nonneg (α := ℝ)]
    _ ≤ _ := by
        rw [← pow_add]
        exact add_two_pow_le_exp_mul_log (by push_cast; nlinarith)

/-- `(2 * (2 * d) + 1) ^ d ≤ exp ((d + 2) ^ 2 * log (d + 2))`. -/
lemma two_mul_two_mul_add_one_pow_le_exp (d : ℕ) :
    (2 * (2 * (d : ℝ)) + 1) ^ d ≤ Real.exp (((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2)) := by
  refine (pow_le_pow_left₀ (by positivity)
    (by nlinarith : 2 * (2 * (d : ℝ)) + 1 ≤ ((d : ℝ) + 2) ^ 2) d).trans ?_
  rw [← pow_mul]
  exact add_two_pow_le_exp_mul_log (by push_cast; nlinarith)

/-- For `0 ≤ A` and `e < d`,
`A * (e + 2) ^ 3 * log (e + 2) + A * (d + 2) ^ 2 * log (d + 2) ≤ A * (d + 2) ^ 3 * log (d + 2)`.
Indeed `(e + 2) ^ 3 ≤ (d + 1) ^ 3` and `(d + 1) ^ 3 + (d + 2) ^ 2 ≤ (d + 2) ^ 3`. -/
lemma mul_pow_three_mul_log_add_le {A : ℝ} (hA : 0 ≤ A) {e d : ℕ} (hed : e < d) :
    A * ((e : ℝ) + 2) ^ 3 * Real.log ((e : ℝ) + 2) +
        A * ((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2) ≤
      A * ((d : ℝ) + 2) ^ 3 * Real.log ((d : ℝ) + 2) := by
  have hL := (log_add_two_pos (Nat.cast_nonneg (α := ℝ) d)).le
  calc A * ((e : ℝ) + 2) ^ 3 * Real.log ((e : ℝ) + 2) +
        A * ((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2)
      ≤ A * ((d : ℝ) + 1) ^ 3 * Real.log ((d : ℝ) + 2) +
        A * ((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2) := by
        gcongr A * ?_ ^ 3 * ?_ + _
        · exact (log_add_two_pos (Nat.cast_nonneg (α := ℝ) e)).le
        · exact_mod_cast Nat.succ_le_succ hed
        · exact Real.log_le_log (by positivity) (by linarith [(Nat.cast_lt (α := ℝ)).2 hed])
    _ = A * (((d : ℝ) + 1) ^ 3 + ((d : ℝ) + 2) ^ 2) * Real.log ((d : ℝ) + 2) := by ring
    _ ≤ A * ((d : ℝ) + 2) ^ 3 * Real.log ((d : ℝ) + 2) := by
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) d]

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GAP.Relations -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/




/-!
# The lattice of relations of a progression

The relations of a GAP with steps `step : Fin d → G` are the integer vectors `v` with
`∑ i, v i • step i = 0`. They form the kernel of the step homomorphism from `ℤ ^ d` to `G`.

## Main statements

* `injective_gapMap_iff`: a progression is proper if and only if no nonzero relation has
  `|v i| < length i` for all `i`.
* `GAP.proper_add_self_iff`: a progression is `2`-proper if and only if no nonzero relation has
  `|v i| < 2 * P.length i - 1` for all `i`.
* `GAP.mem_toFinset_iff_exists_intCoeffs`: membership in a progression through integer
  coefficients.
-/



namespace ChangFreimanRuzsa

section Steps

variable {G : Type*} [AddCommGroup G]

/-- The element of a GAP with prescribed coefficients, read through the step homomorphism. -/
lemma gapMap_eq_stepsHom {d : ℕ} (origin : G) (step : Fin d → G) (length : Fin d → ℕ)
    (w : (i : Fin d) → Fin (length i)) :
    gapMap origin step length w = origin + stepsHom step fun i ↦ ((w i : ℕ) : ℤ) := by
  rw [stepsHom_natCast]
  rfl

/-- A progression is proper if and only if its steps admit no nonzero relation whose coefficients
are bounded by the lengths. -/
lemma injective_gapMap_iff {d : ℕ} (origin : G) (step : Fin d → G) (length : Fin d → ℕ) :
    Function.Injective (gapMap origin step length) ↔
      ∀ v : Fin d → ℤ, stepsHom step v = 0 → (∀ i, |v i| < length i) → v = 0 := by
  constructor
  · intro hinj v hv hlt
    have heq : gapMap origin step length (fun i ↦ ⟨(v i).toNat, by grind [abs_lt.mp (hlt i)]⟩) =
        gapMap origin step length (fun i ↦ ⟨(-v i).toNat, by grind [abs_lt.mp (hlt i)]⟩) := by
      rw [gapMap_eq_stepsHom, gapMap_eq_stepsHom, add_right_inj, ← sub_eq_zero, ← map_sub, ← hv]
      congr with i
      grind [Pi.sub_apply]
    funext i
    rw [Pi.zero_apply]
    grind [congr_arg (fun w ↦ (w i : ℕ)) (hinj heq)]
  · intro hrel w₁ w₂ hw
    rw [gapMap_eq_stepsHom, gapMap_eq_stepsHom, add_right_inj, ← sub_eq_zero, ← map_sub] at hw
    ext i
    simpa [sub_eq_zero] using congr_fun (hrel _ hw fun j ↦ by grind [Pi.sub_apply, abs_lt]) i

/-- Membership in the image of `gapMap`, in terms of integer coefficients in the coefficient
box. -/
lemma mem_image_gapMap_iff_exists_intCoeffs [DecidableEq G] {d : ℕ} {origin : G}
    {step : Fin d → G} {length : Fin d → ℕ} {x : G} :
    x ∈ Finset.univ.image (gapMap origin step length) ↔
      ∃ c : Fin d → ℤ, (∀ i, 0 ≤ c i ∧ c i < length i) ∧ x = origin + stepsHom step c := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, -, rfl⟩
    exact ⟨fun i ↦ ((w i : ℕ) : ℤ), by simp, gapMap_eq_stepsHom _ _ _ _⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ ⟨(c i).toNat, by grind [hc i]⟩, Finset.mem_univ _, ?_⟩
    rw [gapMap_eq_stepsHom]
    congr with i
    grind [hc i]

end Steps

variable {G : Type*} [AddCommGroup G]

namespace GAP

/-- The lattice of relations among the steps of a GAP. -/
noncomputable def relations (P : GAP G) : AddSubgroup (Fin P.dim → ℤ) := (stepHom P).ker

lemma mem_relations {P : GAP G} {v : Fin P.dim → ℤ} :
    v ∈ P.relations ↔ ∑ i, v i • P.step i = 0 := Iff.rfl

/-- A progression is `2`-proper if and only if no nonzero relation `v` has
`|v i| < 2 * P.length i - 1` for all `i`. -/
lemma proper_add_self_iff (P : GAP G) :
    (P + P).Proper ↔ ∀ v ∈ P.relations, (∀ i, |v i| < 2 * P.length i - 1) → v = 0 := by
  have h (i : Fin P.dim) : ((2 * P.length i - 1 : ℕ) : ℤ) = 2 * P.length i - 1 := by
    grind [P.length_pos i]
  rw [proper_add_self_iff_injective, injective_gapMap_iff]
  simp [relations, stepHom, h]

/-- Membership in a progression, in terms of integer coefficients in the coefficient box. -/
lemma mem_toFinset_iff_exists_intCoeffs [DecidableEq G] (P : GAP G) {x : G} :
    x ∈ P.toFinset ↔ ∃ c : Fin P.dim → ℤ, (∀ i, 0 ≤ c i ∧ c i < P.length i) ∧
      x = P.origin + stepsHom P.step c := by
  rw [P.toFinset_eq]
  exact mem_image_gapMap_iff_exists_intCoeffs

end GAP

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GAP.ScaleLengths -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/






/-!
# Enlarging the lengths of a progression

This file bounds the size of the progression obtained by enlarging all lengths by the same factor.

## Main definitions

* `GAP.scaleLengths`: the GAP whose lengths are those of a given one multiplied by `k`.
* `GAP.boundedStepImage`: the image under the step homomorphism of the `m`-dilate of the symmetric
  coefficient box.

## Main statements

* `GAP.card_scaleLengths_le`: multiplying the lengths of a progression `P` by `k` gives at most
  `k ^ P.dim * #P.toFinset` elements.
* `GAP.card_boundedStepImage_le`: the image of the `m`-dilate of the symmetric coefficient box has
  at most `(2 * m + 1) ^ P.dim * #P.toFinset` elements.
-/



namespace ChangFreimanRuzsa

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

namespace GAP

/-- Multiply every length of a progression by the same integer. -/
noncomputable def scaleLengths (P : GAP G) (k : ℕ) : GAP G :=
  ofSteps P.origin P.step fun i ↦ k * P.length i

lemma toFinset_scaleLengths (P : GAP G) {k : ℕ} (hk : 0 < k) :
    (P.scaleLengths k).toFinset = Finset.univ.image (gapMap P.origin P.step (k * P.length ·)) :=
  toFinset_ofSteps fun i ↦ Nat.mul_pos hk (P.length_pos i)

/-- Multiplying all lengths of a progression `P` by `k` gives a progression covered by
`k ^ P.dim` translates of `P`. -/
lemma card_scaleLengths_le (P : GAP G) {k : ℕ} (hk : 0 < k) :
    (P.scaleLengths k).toFinset.card ≤ k ^ P.dim * P.toFinset.card := by
  have hsub : (P.scaleLengths k).toFinset ⊆ (Finset.univ ×ˢ P.toFinset).image
      fun ((b : Fin P.dim → Fin k), x) ↦ ∑ i, (b i * P.length i) • P.step i + x := by
    intro x hx
    rw [toFinset_scaleLengths P hk] at hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨(fun i ↦ ⟨w i / P.length i,
      Nat.div_lt_of_lt_mul ((w i).isLt.trans_eq (mul_comm _ _))⟩,
      gapMap P.origin P.step P.length fun i ↦ ⟨w i % P.length i, Nat.mod_lt _ (P.length_pos i)⟩),
      by simp [P.toFinset_eq], ?_⟩
    simp [gapMap, add_left_comm _ P.origin, ← Finset.sum_add_distrib, ← add_nsmul,
      Nat.div_add_mod']
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- The step-homomorphism image of the box dilated by `m`. -/
noncomputable def boundedStepImage (P : GAP G) (m : ℕ) : Finset G :=
  (intBox fun i ↦ m * (P.length i - 1)).image (stepHom P)

/-- The image of the `m`-dilate of the symmetric coefficient box of a progression `P` has at most
`(2 * m + 1) ^ P.dim * #P.toFinset` elements: its translate by
`P.origin + ∑ i, (m * (P.length i - 1)) • P.step i` lies in the progression with lengths
`(2 * m + 1) * P.length i`. -/
lemma card_boundedStepImage_le (P : GAP G) (m : ℕ) :
    (P.boundedStepImage m).card ≤ (2 * m + 1) ^ P.dim * P.toFinset.card := by
  refine (Finset.card_le_card_of_injOn (P.origin + stepHom P (fun i ↦ m * (P.length i - 1 : ℤ)) + ·)
    ?_ (add_right_injective _).injOn).trans (P.card_scaleLengths_le (by grind))
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  rw [mem_intBox] at hv
  rw [Finset.mem_coe, toFinset_scaleLengths P (by grind), mem_image_gapMap_iff_exists_intCoeffs]
  refine ⟨fun i ↦ m * (P.length i - 1 : ℤ) + v i, ?_, ?_⟩
  · intro i
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hv i)
    push_cast [Nat.cast_sub (P.length_pos i)] at h₁ h₂ ⊢
    constructor <;> grind [P.length_pos i]
  · beta_reduce
    rw [add_assoc, ← map_add]
    rfl

end GAP

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.RealBox -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/




/-!
# The real box of a box of integer points

The lattice box step of properization uses the shortest lattice vectors of
`ChangFreimanRuzsa.GeometryOfNumbers.Gauge`, which are defined for a discrete subgroup of a real
normed space and a symmetric convex body. This file passes from a subgroup `Λ` of `ℤ ^ d` and the
box of half-widths `L` to these objects, along the coordinatewise inclusion `intVectorToReal` of
`ℤ ^ d` into `ℝ ^ d`.

* `realBox L` is the set of `x ∈ ℝ ^ d` with `|x i| ≤ L i` for all `i`. The lemmas
  `convex_realBox`, `isClosed_realBox`, `isBounded_realBox`, `neg_mem_realBox` and
  `realBox_mem_nhds` show that it is a symmetric convex body.
* `discreteTopology_map` shows that the image of a subgroup of `ℤ ^ d` is a discrete subgroup of
  `ℝ ^ d`.
-/



namespace ChangFreimanRuzsa

namespace BoxLattice

open scoped Pointwise Topology

open Metric Module

noncomputable section

variable {d : ℕ}

/-! ## The real box is a symmetric convex body -/

/-- The real box `{x : Fin d → ℝ | ∀ i, |x i| ≤ L i}` of half-widths `L`. -/
def realBox (L : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (-(L i : ℝ)) (L i)

lemma mem_realBox {L : Fin d → ℕ} {x : Fin d → ℝ} :
    x ∈ realBox L ↔ ∀ i, |x i| ≤ L i := by
  simp [realBox, abs_le, Pi.le_def, forall_and]

lemma convex_realBox (L : Fin d → ℕ) : Convex ℝ (realBox L) :=
  convex_pi fun _ _ ↦ convex_Icc _ _

lemma neg_mem_realBox {L : Fin d → ℕ} {x : Fin d → ℝ} (hx : x ∈ realBox L) :
    -x ∈ realBox L := by
  simpa [mem_realBox] using hx

lemma isClosed_realBox (L : Fin d → ℕ) : IsClosed (realBox L) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

lemma isBounded_realBox (L : Fin d → ℕ) : Bornology.IsBounded (realBox L) :=
  Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Icc _ _

lemma isCompact_realBox (L : Fin d → ℕ) : IsCompact (realBox L) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma realBox_mem_nhds {L : Fin d → ℕ} (hL : ∀ i, 0 < L i) :
    realBox L ∈ 𝓝 (0 : Fin d → ℝ) := by
  apply set_pi_mem_nhds Set.finite_univ
  intro i _
  apply Icc_mem_nhds <;> simpa using hL i

/-! ## The image of a subgroup of `ℤ ^ d` is discrete -/

/-- The image in `ℝ ^ d` of a subgroup of `ℤ ^ d` is discrete, because it lies in the
discrete subgroup `standardIntegerLattice d`. -/
lemma discreteTopology_map (Λ : AddSubgroup (Fin d → ℤ)) :
    DiscreteTopology (Λ.map intVectorToReal) := by
  refine DiscreteTopology.of_subset (standardIntegerLattice_discrete d) ?_
  rintro _ ⟨v, -, rfl⟩
  exact intVectorToReal_mem_standardIntegerLattice v

end

end BoxLattice

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.GaugeInduction -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/






/-!
# Shortest-vector induction for lattice boxes with gauge bounds

Let `E` be a real normed space of dimension `n`, let `L` be a discrete subgroup of `E`, and let
`K ⊆ E` be a compact symmetric convex neighborhood of `0` such that `K ∩ L` spans `E`. Then there
are linearly independent `b : Fin n → E` in `L` and `m : Fin n → ℕ` such that every point of
`K ∩ L` is `∑ i, c i • b i` with `c ∈ intBox m`, and `m i * gauge K (b i) ≤ latticeBoxGaugeBound n`.

The proof is by induction on `n`. Choose a nonzero `v ∈ L` of minimal gauge and project `E` onto a
complement `W` of `ℝ ∙ v`. The induction hypothesis gives vectors and half-widths for the
projections of `L` and `K` in `W`. Each vector lifts to a vector of `L` of at most twice its gauge,
and `v` is added as a new vector whose half-width covers the multiples of `v` that remain.

## Main statements

* `exists_linearIndependent_mem_intBox_gauge_le`: the vectors and half-widths with gauge bound
  `latticeBoxGaugeBound n`.
* `exists_proper_gap_of_convex_body`: the integer points of a compact symmetric convex
  neighborhood of `0` in `ℝ ^ s` whose integer points span `ℝ ^ s` lie in a proper GAP of
  dimension at most `s` with at most `latticeBoxFactor s` times as many elements.
-/



namespace ChangFreimanRuzsa

open scoped Pointwise Topology

open ConvexGeometry Metric Module

noncomputable section

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {L : AddSubgroup E} {K : Set E}

/-- The projection of a discrete subgroup `L` along a line `ℝ ∙ v` with `v ∈ L` is discrete. -/
lemma discreteTopology_map_projectionOnto [FiniteDimensional ℝ E] [DiscreteTopology L] {v : E}
    (hvL : v ∈ L) {W : Submodule ℝ E} (hcompl : IsCompl W (ℝ ∙ v)) :
    DiscreteTopology (L.map (W.projectionOnto (ℝ ∙ v) hcompl : E →+ W)) := by
  obtain ⟨r, hr, h⟩ := exists_pos_forall_le_norm_apply hvL
    (Submodule.projection_apply_of_mem_right hcompl (Submodule.mem_span_singleton_self v))
    fun y ↦ (Submodule.mem_span_singleton.mp (Submodule.sub_projection_mem hcompl y)).imp
      fun _ ↦ Eq.symm
  refine DiscreteTopology.of_forall_le_norm hr ?_
  rintro ⟨_, hx⟩ hne
  obtain ⟨y, hyL, rfl⟩ := AddSubgroup.mem_map.mp hx
  exact h y hyL fun hy ↦ hne (Subtype.ext (Subtype.ext hy))

lemma finrank_eq_of_isCompl_span_singleton [FiniteDimensional ℝ E] {n : ℕ} {v : E} (hv₀ : v ≠ 0)
    {W : Submodule ℝ E} (hcompl : IsCompl W (ℝ ∙ v)) (hrank : finrank ℝ E = n + 1) :
    finrank ℝ W = n := by
  grind [Submodule.finrank_add_eq_of_isCompl hcompl, finrank_span_singleton (K := ℝ) hv₀]

/-- Let `v ∈ L` be a nonzero vector of least gauge and let `π` be a linear map with kernel
`ℝ ∙ v`. A nonzero vector `w` of `L.map π` lifts to a vector of `L` whose gauge is at most twice
`gauge (π '' K) w`. -/
lemma exists_mem_apply_eq_gauge_le_two_mul (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0)
    (hsymm : ∀ x ∈ K, -x ∈ K) {π : E →ₗ[ℝ] F} {v : E} (hvL : v ∈ L) (hπv : π v = 0)
    (hker : ∀ x, π x = 0 → ∃ s : ℝ, x = s • v) (hmin : ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y)
    (hKπ : IsCompact (π '' K)) (hKπ₀ : π '' K ∈ 𝓝 0) {w : F} (hwL : w ∈ L.map (π : E →+ F))
    (hw₀ : w ≠ 0) :
    ∃ y ∈ L, π y = w ∧ gauge K y ≤ 2 * gauge (π '' K) w := by
  have hwK : w ∈ gauge (π '' K) w • (π '' K) :=
    (mem_smul_iff_gauge_le (hconv.linear_image π) hKπ.isClosed hKπ₀
      ((NormedSpace.isVonNBounded_iff ℝ).mpr hKπ.isBounded) (gauge_nonneg w) w).mpr le_rfl
  obtain ⟨y, hyL, hyw, hy⟩ :=
    exists_mem_gauge_le_of_mem_map hconv hK₀ hsymm hvL hπv hker (gauge_nonneg w) hwL hwK
  refine ⟨y, hyL, hyw, ?_⟩
  linarith [gauge_le_two_mul_of_mem_map hconv hK₀ hsymm hvL hπv hker hmin (gauge_nonneg w) hwL hw₀
    hwK]

/-- If `π v = 0`, `v ≠ 0` and the images `π (y i)` are linearly independent, then `Fin.cons v y`
is linearly independent. -/
lemma linearIndependent_finCons_of_apply_eq_zero {n : ℕ} {π : E →ₗ[ℝ] F} {v : E} (hv₀ : v ≠ 0)
    (hπv : π v = 0) {y : Fin n → E} {b : Fin n → F} (hyb : ∀ i, π (y i) = b i)
    (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (Fin.cons v y : Fin (n + 1) → E) := by
  obtain rfl : π ∘ y = b := funext hyb
  refine linearIndependent_finCons.mpr ⟨hb.of_comp, ?_⟩
  intro hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  apply hv₀
  simp [← hc, Fintype.linearIndependent_iff.mp hb c (by simpa [hπv] using congr_arg π hc)]

/-- Let `v ∈ L` be a nonzero vector of least gauge and let `π` be a linear map with kernel
`ℝ ∙ v`. Suppose that every point of `π '' K ∩ L.map π` is `∑ i, c i • b i` with `c ∈ intBox m`,
and that `y i ∈ L` lifts `b i` with `m i * gauge K (y i) ≤ B`. Then every `x ∈ K ∩ L` is
`k • v + ∑ i, c i • y i` with `k : ℤ`, `c ∈ intBox m` and `|k| * gauge K v ≤ 1 + n * B`. -/
lemma exists_intCast_smul_add_sum_eq (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0)
    (hsymm : ∀ x ∈ K, -x ∈ K) {π : E →ₗ[ℝ] F} {v : E} (hvL : v ∈ L) (hvpos : 0 < gauge K v)
    (hmin : ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y) (hker : ∀ x, π x = 0 → ∃ s : ℝ, x = s • v)
    {n : ℕ} {b : Fin n → F} {m : Fin n → ℕ}
    (hcover : ∀ x ∈ π '' K, x ∈ L.map (π : E →+ F) → ∃ c ∈ intBox m, ∑ i, (c i : ℝ) • b i = x)
    {y : Fin n → E} (hyL : ∀ i, y i ∈ L) (hyb : ∀ i, π (y i) = b i) {B : ℝ}
    (hy : ∀ i, m i * gauge K (y i) ≤ B) {x : E} (hxK : x ∈ K) (hxL : x ∈ L) :
    ∃ k : ℤ, ∃ c ∈ intBox m, x = (k : ℝ) • v + ∑ i, (c i : ℝ) • y i ∧
      |(k : ℝ)| * gauge K v ≤ 1 + n * B := by
  obtain ⟨c, hc, hcx⟩ := hcover (π x) ⟨x, hxK, rfl⟩ (AddSubgroup.mem_map_of_mem _ hxL)
  obtain ⟨t, ht⟩ := hker (x - ∑ i, (c i : ℝ) • y i) (by simp [hyb, hcx])
  obtain ⟨k, hk⟩ := exists_intCast_smul_eq_of_gauge_min hconv hsymm hvL hvpos hmin
    (L.sub_mem hxL (AddSubgroup.sum_mem _ fun i _ ↦ by
      simpa [Int.cast_smul_eq_zsmul] using L.zsmul_mem (hyL i) (c i))) ht
  refine ⟨k, c, hc, sub_eq_iff_eq_add.mp hk, ?_⟩
  rw [← Real.norm_eq_abs, ← gauge_smul ((balanced_iff_neg_mem hconv).mpr hsymm), ← hk,
    sub_eq_add_neg]
  refine (gauge_add_le hconv (absorbent_nhds_zero hK₀) _ _).trans
    (add_le_add (gauge_le_one_of_mem hxK) ?_)
  rw [gauge_neg hsymm]
  exact gauge_sum_intCast_smul_le_mul hconv hK₀ hsymm hy hc

/-- The inductive step. Let `v ∈ L` be a nonzero vector of least gauge and let `π : E →ₗ[ℝ] F` be
a linear map with kernel `ℝ ∙ v`. Let `b : Fin n → F` be linearly independent vectors of
`L.map π` and `m : Fin n → ℕ` such that every point of `π '' K ∩ L.map π` is `∑ i, c i • b i`
with `c ∈ intBox m`, and `m i * gauge (π '' K) (b i) ≤ A`. Then `L` and `K` have `n + 1` such
vectors and half-widths with gauge bound `1 + 4 * n * A`. -/
lemma exists_linearIndependent_mem_intBox_gauge_le_of_map (hconv : Convex ℝ K) (hK₀ : K ∈ 𝓝 0)
    (hsymm : ∀ x ∈ K, -x ∈ K) {π : E →ₗ[ℝ] F} {v : E} (hvL : v ∈ L) (hv₀ : v ≠ 0)
    (hvpos : 0 < gauge K v) (hmin : ∀ y ∈ L, y ≠ 0 → gauge K v ≤ gauge K y) (hπv : π v = 0)
    (hker : ∀ x, π x = 0 → ∃ s : ℝ, x = s • v) (hKπ : IsCompact (π '' K))
    (hKπ₀ : π '' K ∈ 𝓝 0) {n : ℕ} {A : ℝ} (hA : 0 ≤ A) {b : Fin n → F} {m : Fin n → ℕ}
    (hbL : ∀ i, b i ∈ L.map (π : E →+ F)) (hb : LinearIndependent ℝ b)
    (hcover : ∀ x ∈ π '' K, x ∈ L.map (π : E →+ F) → ∃ c ∈ intBox m, ∑ i, (c i : ℝ) • b i = x)
    (hgauge : ∀ i, m i * gauge (π '' K) (b i) ≤ A) :
    ∃ (b' : Fin (n + 1) → E) (m' : Fin (n + 1) → ℕ), (∀ i, b' i ∈ L) ∧
      LinearIndependent ℝ b' ∧ (∀ x ∈ K, x ∈ L → ∃ c ∈ intBox m', ∑ i, (c i : ℝ) • b' i = x) ∧
      ∀ i, m' i * gauge K (b' i) ≤ 1 + 4 * n * A := by
  choose y hyL hyb hy using fun i ↦ exists_mem_apply_eq_gauge_le_two_mul hconv hK₀ hsymm hvL
    hπv hker hmin hKπ hKπ₀ (hbL i) (hb.ne_zero i)
  have hym (i : Fin n) : m i * gauge K (y i) ≤ 2 * A := by
    nlinarith [hgauge i, hy i, (m i).cast_nonneg (α := ℝ)]
  refine ⟨Fin.cons v y, Fin.cons ⌊(1 + n * (2 * A)) / gauge K v⌋₊ m, Fin.cases hvL hyL,
    linearIndependent_finCons_of_apply_eq_zero hv₀ hπv hyb hb, ?_, ?_⟩
  · intro x hxK hxL
    obtain ⟨k, c, hc, rfl, hk⟩ := exists_intCast_smul_add_sum_eq hconv hK₀ hsymm hvL hvpos
      hmin hker hcover hyL hyb hym hxK hxL
    refine ⟨Fin.cons k c, ?_, by simp [Fin.sum_univ_succ]⟩
    rw [mem_intBox]
    refine Fin.cases ?_ (mem_intBox.mp hc)
    simp only [Fin.cons_zero, Int.abs_eq_natAbs, Nat.cast_le]
    exact Nat.le_floor ((le_div_iff₀ hvpos).mpr (by simpa [Nat.cast_natAbs] using hk))
  · refine Fin.cases ?_ ?_
    · simp only [Fin.cons_zero]
      nlinarith [(le_div_iff₀ hvpos).mp (Nat.floor_le (by positivity) :
        (⌊(1 + n * (2 * A)) / gauge K v⌋₊ : ℝ) ≤ (1 + n * (2 * A)) / gauge K v),
        mul_nonneg (n.cast_nonneg (α := ℝ)) hA]
    · intro i
      simp only [Fin.cons_succ]
      nlinarith [hym i, (Nat.one_le_cast.mpr i.pos : (1 : ℝ) ≤ n)]

/-- If `E` has dimension `n`, `L` is a discrete subgroup of `E`, and `K` is a compact symmetric
convex neighborhood of `0` such that `K ∩ L` spans `E`, then there are linearly independent
`b : Fin n → E` in `L` and `m : Fin n → ℕ` such that every point of `K ∩ L` is `∑ i, c i • b i`
with `c ∈ intBox m`, and `m i * gauge K (b i) ≤ latticeBoxGaugeBound n`. -/
lemma exists_linearIndependent_mem_intBox_gauge_le {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : AddSubgroup E} [DiscreteTopology L]
    {K : Set E} (hrank : finrank ℝ E = n) (hconv : Convex ℝ K) (hcompact : IsCompact K)
    (hK₀ : K ∈ 𝓝 0) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hspan : Submodule.span ℝ (K ∩ (L : Set E)) = ⊤) :
    ∃ (b : Fin n → E) (m : Fin n → ℕ), (∀ i, b i ∈ L) ∧ LinearIndependent ℝ b ∧
      (∀ x ∈ K, x ∈ L → ∃ c ∈ intBox m, ∑ i, (c i : ℝ) • b i = x) ∧
      ∀ i, m i * gauge K (b i) ≤ latticeBoxGaugeBound n := by
  induction n generalizing E with
  | zero =>
      have := finrank_zero_iff.mp hrank
      refine ⟨Fin.elim0, Fin.elim0, by simp, linearIndependent_empty_type, ?_, by simp⟩
      intro x _ _
      exact ⟨0, zero_mem_intBox _, Subsingleton.elim _ _⟩
  | succ n ih =>
      have := nontrivial_of_finrank_eq_succ hrank
      obtain ⟨v, hvL, hv₀, hvpos, hmin⟩ :=
        exists_mem_ne_zero_gauge_pos_forall_gauge_le hconv hcompact hK₀ hspan
      obtain ⟨W, hcompl⟩ := (ℝ ∙ v).exists_isCompl
      have := discreteTopology_map_projectionOnto hvL hcompl.symm
      set π := W.projectionOnto (ℝ ∙ v) hcompl.symm
      have hK₀' : π '' K ∈ 𝓝 0 := by
        simpa using (LinearMap.isOpenMap_of_finiteDimensional π
          (Submodule.projectionOnto_surjective hcompl.symm)).image_mem_nhds hK₀
      obtain ⟨b, m, hbL, hb, hcover, hgauge⟩ := ih (L := L.map (π : E →+ W)) (K := π '' K)
        (finrank_eq_of_isCompl_span_singleton hv₀ hcompl.symm hrank) (hconv.linear_image π)
        (hcompact.image π.continuous_of_finiteDimensional) hK₀' (neg_mem_image hsymm)
        (span_inter_image_map_eq_top (Submodule.projectionOnto_surjective _) hspan)
      simpa [latticeBoxGaugeBound] using exists_linearIndependent_mem_intBox_gauge_le_of_map hconv
        hK₀ hsymm
        (π := π) hvL hv₀ hvpos hmin (Submodule.projectionOnto_apply_of_mem_right _
          (Submodule.mem_span_singleton_self v))
        (fun x hx ↦ (Submodule.mem_span_singleton.mp
          ((Submodule.projectionOnto_apply_eq_zero_iff _).mp hx)).imp fun _ ↦ Eq.symm)
        (hcompact.image π.continuous_of_finiteDimensional) hK₀' (Nat.cast_nonneg _) hbL hb
        hcover hgauge

/-- Let `K ⊆ ℝ ^ s` be a compact symmetric convex neighborhood of `0` whose integer points span
`ℝ ^ s`, and let `D` be the set of integer points of `K`. Then `D` lies in a proper GAP of
dimension at most `s` with at most `latticeBoxFactor s` times as many elements. -/
lemma exists_proper_gap_of_convex_body {s : ℕ} {K : Set (Fin s → ℝ)} (hconv : Convex ℝ K)
    (hcompact : IsCompact K) (hK₀ : K ∈ 𝓝 0) (hsymm : ∀ x ∈ K, -x ∈ K)
    (hspan : Submodule.span ℝ (K ∩
      ((⊤ : AddSubgroup (Fin s → ℤ)).map intVectorToReal : Set (Fin s → ℝ))) = ⊤)
    {D : Finset (Fin s → ℤ)} (hD : ∀ v, v ∈ D ↔ intVectorToReal v ∈ K) :
    ∃ Q : GAP (Fin s → ℤ), Q.Proper ∧ D ⊆ Q.toFinset ∧ Q.dim ≤ s ∧
      Q.toFinset.card ≤ latticeBoxFactor s * D.card := by
  have := BoxLattice.discreteTopology_map (⊤ : AddSubgroup (Fin s → ℤ))
  obtain ⟨b, m, hbL, hb, hcover, hgauge⟩ :=
    exists_linearIndependent_mem_intBox_gauge_le (finrank_fin_fun ℝ) hconv hcompact hK₀ hsymm hspan
  exact exists_proper_gap_card_le_of_gauge_le hconv hcompact hK₀ hsymm hD hbL hb hcover hgauge

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.GeometryOfNumbers.SaturatedSpan -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/





/-!
# Saturated spans of integer vectors

The saturated span `saturatedSpan S` of a finite set `S` of vectors of `ℤ ^ d` is the set of
integer vectors in the real span of `S`. It is a saturated submodule of `ℤ ^ d`: it contains every
integer vector with a nonzero multiple in it.

## Main statements

* `finrank_saturatedSpan`: the rank of the saturated span is the dimension of the real span.
* `mem_saturatedSpan_of_zsmul_mem`: the saturated span is saturated.
* `exists_congr_close_isShort` and `exists_congr_span_isShort`: if `v : Fin r → ℤ ^ d` satisfies
  `|v j i| ≤ t * L i`, then every integer vector in its real span is congruent modulo
  `Submodule.span ℤ (Set.range v)` to a vector `y` with `|y i| ≤ r * (t * L i)`.
-/



namespace ChangFreimanRuzsa

noncomputable section

variable {d r : ℕ}

/-- The real span of an independent finite family of integer vectors has the expected
dimension. -/
lemma finrank_integerGeneratedSubspace_image {v : Fin r → (Fin d → ℤ)}
    (hv : LinearIndependent ℤ v) :
    Module.finrank ℝ (integerGeneratedSubspace (Finset.univ.image v)) = r := by
  rw [integerGeneratedSubspace_image_univ,
    finrank_span_eq_card (linearIndependent_intVectorToReal_iff.mpr hv), Fintype.card_fin]

/-- The saturated span and the integer lattice in its real span are the same free
`ℤ`-module. -/
def saturatedSpanEquivSubspaceIntegerLattice (S : Finset (Fin d → ℤ)) :
    saturatedSpan S ≃ₗ[ℤ] subspaceIntegerLattice (integerGeneratedSubspace S) := by
  refine LinearEquiv.ofBijective
    { toFun v := ⟨⟨intVectorToReal v, v.prop⟩,
        intVectorToReal_mem_standardIntegerLattice (v : Fin d → ℤ)⟩
      map_add' x y := by
        ext1
        ext1
        exact map_add intVectorToReal (x : Fin d → ℤ) y
      map_smul' c x := by
        ext1
        ext1
        exact map_zsmul intVectorToReal c (x : Fin d → ℤ) } ⟨?_, ?_⟩
  · intro x y hxy
    rw [Subtype.ext_iff, Subtype.ext_iff] at hxy
    exact Subtype.ext (intVectorToReal_injective hxy)
  · rintro ⟨⟨x, hx⟩, hxL⟩
    obtain ⟨v, rfl⟩ := exists_intVectorToReal_of_mem_standardIntegerLattice
      (mem_standardIntegerLattice_of_mem_subspaceIntegerLattice hxL)
    exact ⟨⟨v, hx⟩, rfl⟩

lemma finrank_saturatedSpan (S : Finset (Fin d → ℤ)) :
    Module.finrank ℤ (saturatedSpan S) = Module.finrank ℝ (integerGeneratedSubspace S) := by
  rw [(saturatedSpanEquivSubspaceIntegerLattice S).finrank_eq,
    finrank_subspaceIntegerLattice_integerGeneratedSubspace]

/-- The saturated span is saturated: if a nonzero multiple of `v` lies in it, so does `v`. -/
lemma mem_saturatedSpan_of_zsmul_mem {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} {c : ℤ}
    (hc : c ≠ 0) (hcv : c • v ∈ saturatedSpan S) :
    v ∈ saturatedSpan S := by
  have hmem := (integerGeneratedSubspace S).smul_mem (c : ℝ)⁻¹ (mem_saturatedSpan.mp hcv)
  rwa [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ (by exact_mod_cast hc)] at hmem

/-- If `|v j i| ≤ t * L i` for all `j` and `|a j| ≤ 1`, then
`|∑ j, a j * v j i| ≤ r * (t * L i)`. -/
lemma abs_sum_mul_le_of_isShort {L : Fin d → ℕ} {t : ℝ} {v : Fin r → (Fin d → ℤ)}
    (hshort : ∀ j, IsShort L t (v j)) {a : Fin r → ℝ} (ha : ∀ j, |a j| ≤ 1) (i : Fin d) :
    |∑ j, a j * v j i| ≤ r * (t * L i) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (t * L i) ?_).trans_eq (by simp))
  intro j _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha j)).trans (hshort j i)

/-- Let `v : Fin r → ℤ ^ d` be integer vectors with `|v j i| ≤ t * L i`. If `z - b` lies in the
real span of the `v j` for an integer vector `z` and a real vector `b`, then `z` is congruent
modulo `Submodule.span ℤ (Set.range v)` to an integer vector `y` with
`|y i| ≤ |b i| + r * (t * L i)` for all `i`. -/
lemma exists_congr_close_isShort {L : Fin d → ℕ} {t : ℝ} {v : Fin r → (Fin d → ℤ)}
    (hshort : ∀ j, IsShort L t (v j)) {z : Fin d → ℤ} {b : Fin d → ℝ}
    (hspan : intVectorToReal z - b ∈ Submodule.span ℝ (Set.range fun j ↦ intVectorToReal (v j))) :
    ∃ y : Fin d → ℤ, z - y ∈ Submodule.span ℤ (Set.range v) ∧
      ∀ i, |(y i : ℝ)| ≤ |b i| + r * (t * L i) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  refine ⟨z - ∑ j, round (c j) • v j, ?_, ?_⟩
  · rw [sub_sub_cancel]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro i
    have hy : ((z - ∑ j, round (c j) • v j) i : ℝ) =
        b i + ∑ j, (c j - round (c j)) * v j i := by
      have hci := congr_fun hc i
      simp only [intVectorToReal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply] at hci
      push_cast [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib]
      linarith
    rw [hy]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_sum_mul_le_of_isShort hshort
      (fun j ↦ (abs_sub_round (c j)).trans (by norm_num)) i) _)

/-- Let `v : Fin r → ℤ ^ d` be integer vectors with `|v j i| ≤ t * L i`. Every integer vector `x`
in their real span is congruent modulo `Submodule.span ℤ (Set.range v)` to an integer vector `y`
with `|y i| ≤ r * (t * L i)` for all `i`. -/
lemma exists_congr_span_isShort {L : Fin d → ℕ} {t : ℝ} {v : Fin r → (Fin d → ℤ)}
    (hshort : ∀ j, IsShort L t (v j)) {x : Fin d → ℤ}
    (hx : x ∈ saturatedSpan (Finset.univ.image v)) :
    ∃ y : Fin d → ℤ, x - y ∈ Submodule.span ℤ (Set.range v) ∧
      ∀ i, |(y i : ℝ)| ≤ r * (t * L i) := by
  rw [mem_saturatedSpan, integerGeneratedSubspace_image_univ, ← sub_zero (intVectorToReal x)] at hx
  simpa using exists_congr_close_isShort hshort hx

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Properization.SmithQuotient -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/











/-!
# Quotients of the coefficient lattice by a saturated span

The properization of a GAP divides the coefficient lattice `ℤ ^ d` by the saturated span of its
short relations. Every Smith coefficient of a saturated submodule is nonzero, so a Smith normal
form adapted to it splits a basis of `ℤ ^ d` into a basis of the submodule and free coordinates on
the quotient. The base change of that basis to `ℝ` gives the real-linear projection that extends
these coordinates.

## Main definitions

* `smithQuotientMap`: the integral coordinates on the quotient given by a Smith normal form.
* `smithRealQuotientMap`: the real-linear map that extends them.
* `GAP.smithQuotientStep`: the steps of a GAP on the free coordinates.

## Main statements

* `exists_proper_gap_image_realBox`: the integer points of the image of a box under a
  surjective integral projection lie in a proper GAP of comparable size.
* `smithQuotientMap_eq_zero_iff` and `smithRealQuotientMap_eq_zero_iff`: the kernels of the
  quotient maps are the saturated span and its real span.
* `GAP.stepHom_smithQuotientMap`: if the saturated span consists of relations, the step
  homomorphism factors through the quotient coordinates.
-/



namespace ChangFreimanRuzsa

open scoped Topology

noncomputable section

/-- A surjective real projection of an integral box with positive half-widths is a neighborhood
of the origin. -/
lemma image_realBox_mem_nhds_of_surjective {d s : ℕ} {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i) {π : (Fin d → ℝ) →ₗ[ℝ] (Fin s → ℝ)}
    (hπ : Function.Surjective π) :
    π '' BoxLattice.realBox m ∈ 𝓝 (0 : Fin s → ℝ) := by
  rw [← map_zero π]
  exact (LinearMap.isOpenMap_of_finiteDimensional π hπ).image_mem_nhds
    (BoxLattice.realBox_mem_nhds hm)

/-- The projected standard lattice points of a positive coordinate box span the target of every
surjective integral projection. -/
lemma span_image_realBox_inter_standardLattice_eq_top {d s : ℕ} {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i) {π : (Fin d → ℝ) →ₗ[ℝ] (Fin s → ℝ)} {πz : (Fin d → ℤ) →+ (Fin s → ℤ)}
    (hcast : ∀ v, π (intVectorToReal v) = intVectorToReal (πz v))
    (hπ : Function.Surjective π) :
    Submodule.span ℝ
      ((π '' BoxLattice.realBox m) ∩
        ((⊤ : AddSubgroup (Fin s → ℤ)).map intVectorToReal : Set (Fin s → ℝ))) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hπ y
  rw [← (Pi.basisFun ℝ (Fin d)).sum_repr x, map_sum]
  simp_rw [map_smul]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨⟨(Pi.basisFun ℝ (Fin d)) i, ?_, rfl⟩, ?_⟩
  · rw [BoxLattice.mem_realBox]
    intro j
    by_cases hji : j = i
    · subst j
      simpa [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hm i
    · simp [Pi.basisFun_apply, hji]
  · refine AddSubgroup.mem_map.mpr
      ⟨πz (Pi.single i 1), Set.mem_univ _, ?_⟩
    rw [← hcast]
    congr 1
    ext j
    simp [Pi.basisFun_apply, Pi.single_apply]

/-- The integer points `D` of the image of a positive coordinate box under a surjective integral
projection `π : ℝ ^ d →ₗ[ℝ] ℝ ^ s` lie in a proper GAP of dimension at most `s` with
at most `latticeBoxFactor s * D.card` elements. -/
lemma exists_proper_gap_image_realBox {d s : ℕ} {m : Fin d → ℕ}
    (hm : ∀ i, 0 < m i) {π : (Fin d → ℝ) →ₗ[ℝ] (Fin s → ℝ)} {πz : (Fin d → ℤ) →+ (Fin s → ℤ)}
    (hcast : ∀ v, π (intVectorToReal v) = intVectorToReal (πz v))
    (hπ : Function.Surjective π) {D : Finset (Fin s → ℤ)}
    (hD : ∀ v, v ∈ D ↔ intVectorToReal v ∈ π '' BoxLattice.realBox m) :
    ∃ P : GAP (Fin s → ℤ), P.Proper ∧ D ⊆ P.toFinset ∧ P.dim ≤ s ∧
      P.toFinset.card ≤ latticeBoxFactor s * D.card :=
  exists_proper_gap_of_convex_body ((BoxLattice.convex_realBox m).linear_image π)
    ((BoxLattice.isCompact_realBox m).image (LinearMap.continuous_of_finiteDimensional π))
    (image_realBox_mem_nhds_of_surjective hm hπ)
    (ConvexGeometry.neg_mem_image fun _ ↦ BoxLattice.neg_mem_realBox)
    (span_image_realBox_inter_standardLattice_eq_top hm hcast hπ) hD

/-! ## Real bases from integral bases -/

/-- An integral basis of `ℤ ^ d`, extended to a real basis of `ℝ ^ d`. -/
def basisToReal {d : ℕ} (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) :
    Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
  (b.baseChange ℝ).map (TensorProduct.piScalarRight ℤ ℝ ℝ (Fin d))

lemma basisToReal_apply {d : ℕ} (b : Module.Basis (Fin d) ℤ (Fin d → ℤ)) (i : Fin d) :
    basisToReal b i = intVectorToReal (b i) := by
  ext k
  simp [basisToReal, Algebra.smul_def]

lemma basisToReal_repr_intCast {d : ℕ} (b : Module.Basis (Fin d) ℤ (Fin d → ℤ))
    (v : Fin d → ℤ) (i : Fin d) :
    (basisToReal b).repr (intVectorToReal v) i = b.repr v i := by
  have hv : intVectorToReal v = TensorProduct.piScalarRight ℤ ℝ ℝ (Fin d) (1 ⊗ₜ[ℤ] v) := by
    ext k
    simp [Algebra.smul_def]
  rw [hv, basisToReal, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Module.Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

/-! ## Smith normal forms of a saturated span -/

/-- An enumeration of the indices of the ambient Smith basis outside the range of `f`. -/
def smithComplementEquiv {d n : ℕ} (f : Fin n ↪ Fin d) :
    Fin (d - n) ≃ {i : Fin d // i ∉ Set.range f} :=
  Fintype.equivOfCardEq (by
    simp [Fintype.card_subtype_compl, -Set.mem_range, Set.card_range_of_injective f.injective])

/-- A finitely supported function vanishing at the indices enumerated by `smithComplementEquiv f`
is supported in the range of `f`. -/
lemma support_subset_range_of_apply_smithComplementEquiv_eq_zero {d n : ℕ} {R : Type*} [Zero R]
    {f : Fin n ↪ Fin d} {g : Fin d →₀ R} (hg : ∀ k, g (smithComplementEquiv f k) = 0) :
    ↑g.support ⊆ Set.range f := by
  intro i hi
  by_contra hf
  obtain ⟨k, hk⟩ := (smithComplementEquiv f).surjective ⟨i, hf⟩
  exact Finsupp.mem_support_iff.mp hi (by simpa [hk] using hg k)

variable {d n : ℕ} {S : Finset (Fin d → ℤ)}
  (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin d) n)

/-- The vectors of the ambient Smith basis indexed by the range of `snf.f` lie in the saturated
span. -/
lemma smithBasis_mem_saturatedSpan (i : Fin n) : snf.bM (snf.f i) ∈ saturatedSpan S := by
  refine mem_saturatedSpan_of_zsmul_mem (c := snf.a i) ?_ ?_
  · intro ha
    apply snf.bN.ne_zero i
    ext1
    simp [snf.snf, ha]
  · rw [← snf.snf]
    exact (snf.bN i).prop

/-- The integral coordinates on the quotient by the saturated span given by a Smith normal form. -/
def smithQuotientMap : (Fin d → ℤ) →+ (Fin (d - n) → ℤ) where
  toFun x k := snf.bM.repr x (smithComplementEquiv snf.f k)
  map_zero' := by
    ext k
    simp
  map_add' x y := by
    ext k
    simp

/-- The lift with zero coordinates along the saturated span. -/
def smithQuotientLift (y : Fin (d - n) → ℤ) : Fin d → ℤ :=
  ∑ k, y k • snf.bM (smithComplementEquiv snf.f k)

lemma smithQuotientMap_lift (y : Fin (d - n) → ℤ) :
    smithQuotientMap snf (smithQuotientLift snf y) = y := by
  ext i
  simp only [smithQuotientMap, smithQuotientLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
    map_zsmul, Module.Basis.repr_self]
  simp [Finsupp.single_apply, Subtype.val_inj]

lemma smithQuotientMap_eq_zero_iff (x : Fin d → ℤ) :
    smithQuotientMap snf x = 0 ↔ x ∈ saturatedSpan S := by
  constructor
  · intro hx
    refine Submodule.span_le.mpr ?_ (snf.bM.mem_span_image.mpr
      (support_subset_range_of_apply_smithComplementEquiv_eq_zero (congr_fun hx)))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact smithBasis_mem_saturatedSpan snf i
  · intro hx
    ext k
    exact snf.repr_eq_zero_of_notMem_range ⟨x, hx⟩ (smithComplementEquiv snf.f k).prop

lemma smithQuotientMap_eq_iff (x y : Fin d → ℤ) :
    smithQuotientMap snf x = smithQuotientMap snf y ↔ x - y ∈ saturatedSpan S := by
  rw [← sub_eq_zero, ← map_sub, smithQuotientMap_eq_zero_iff]

/-! ## The real quotient map -/

/-- The real-linear map that extends `smithQuotientMap`. -/
def smithRealQuotientMap : (Fin d → ℝ) →ₗ[ℝ] (Fin (d - n) → ℝ) :=
  LinearMap.pi fun k ↦ (basisToReal snf.bM).coord (smithComplementEquiv snf.f k)

/-- On integer vectors, the real quotient map is the cast of `smithQuotientMap`. -/
lemma smithRealQuotientMap_intCast (v : Fin d → ℤ) :
    smithRealQuotientMap snf (intVectorToReal v) =
      intVectorToReal (smithQuotientMap snf v) := by
  ext k
  simp [smithRealQuotientMap, basisToReal_repr_intCast, smithQuotientMap]

lemma smithRealQuotientMap_surjective : Function.Surjective (smithRealQuotientMap snf) := by
  intro y
  use ∑ k, y k • basisToReal snf.bM (smithComplementEquiv snf.f k)
  ext i
  simp [smithRealQuotientMap, Finsupp.single_apply, Subtype.val_inj]

/-- The kernel of the real quotient map is the real span of `S`. -/
lemma smithRealQuotientMap_eq_zero_iff (x : Fin d → ℝ) :
    smithRealQuotientMap snf x = 0 ↔ x ∈ integerGeneratedSubspace S := by
  constructor
  · intro hx
    refine Submodule.span_le.mpr ?_ ((basisToReal snf.bM).mem_span_image.mpr
      (support_subset_range_of_apply_smithComplementEquiv_eq_zero (congr_fun hx)))
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [basisToReal_apply]
    exact smithBasis_mem_saturatedSpan snf i
  · intro hx
    refine LinearMap.mem_ker.mp ((Submodule.span_le.mpr ?_ :
      integerGeneratedSubspace S ≤ LinearMap.ker (smithRealQuotientMap snf)) hx)
    rintro _ ⟨v, hv, rfl⟩
    change smithRealQuotientMap snf (intVectorToReal v) = 0
    rw [smithRealQuotientMap_intCast, (smithQuotientMap_eq_zero_iff snf v).mpr
      (subset_saturatedSpan S hv), map_zero]

/-! ## Steps on the quotient -/

variable {G : Type*} [AddCommGroup G]

namespace GAP

/-- The steps of a GAP on the free coordinates of a Smith normal form. -/
def smithQuotientStep (P : GAP G) {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    Fin (P.dim - n) → G :=
  fun k ↦ stepHom P (snf.bM (smithComplementEquiv snf.f k))

/-- If the saturated span consists of relations, the step homomorphism factors through the Smith
quotient coordinates. -/
lemma stepHom_smithQuotientMap (P : GAP G) {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n)
    (hrel : (saturatedSpan S).toAddSubgroup ≤ P.relations) (x : Fin P.dim → ℤ) :
    stepsHom (P.smithQuotientStep snf) (smithQuotientMap snf x) = stepHom P x := by
  have hlift : stepHom P (smithQuotientLift snf (smithQuotientMap snf x)) = stepHom P x := by
    rw [← sub_eq_zero, ← map_sub]
    exact hrel ((smithQuotientMap_eq_iff snf _ _).mp (smithQuotientMap_lift snf _))
  rw [← hlift, stepsHom_apply, smithQuotientLift, map_sum]
  simp_rw [smithQuotientStep, map_zsmul]

end GAP

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Properization.ShortRelations -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/








/-!
# Short relations of a progression

Let `P` be a GAP of dimension `d` in an abelian group in which the multiples `n • a` with `n < N` of
every nonzero `a` are distinct, with `N` large compared with `#P.toFinset`. The short relations of
`P` are a maximal family of independent relations among its steps in the `2`-dilate of its
coefficient box. Their saturated span consists of relations. Dividing the coefficient lattice by it
and covering the image of the coefficient box by a proper progression gives a GAP of smaller
dimension containing `P`, unless `P` has no short relation, in which case `P` is `2`-proper. This
step costs a factor `exp (2 * (d + 2) ^ 2 * log (d + 2))`.
`ChangFreimanRuzsa.Properization.Iteration` iterates it.

## Main definitions

* `GAP.shortRelationRank`: the largest number of independent relations in a dilate of the
  coefficient box.
* `GAP.shortRelations` and `GAP.shortRelationSpan`: a maximal family of such relations and its
  saturated span.

## Main statements

* `GAP.mem_shortRelationSpan`: every relation in the dilate lies in the saturated span.
* `GAP.shortRelationSpan_le_relations`: the saturated span consists of relations.
* `GAP.proper_add_self_or_exists_gap_dim_lt`: one step of properization.
-/



namespace ChangFreimanRuzsa

noncomputable section

/-- An integer vector whose real coordinates satisfy `|v i| ≤ m i` lies in the integer box of
half-widths `m`. -/
lemma mem_intBox_of_abs_le {d : ℕ} {m : Fin d → ℕ} {v : Fin d → ℤ}
    (h : ∀ i, |(v i : ℝ)| ≤ m i) : v ∈ intBox m :=
  mem_intBox.mpr fun i ↦ by exact_mod_cast h i

variable {G : Type*} [AddCommGroup G]

namespace GAP

/-- The half-widths of the coefficient box of `P`. The relations of `P` inside its coefficient box
are exactly the points of `GAP.relations P` in the integer box of these half-widths. -/
def halfWidth (P : GAP G) (i : Fin P.dim) : ℕ := P.length i - 1

lemma halfWidth_pos (P : GAP G) (i : Fin P.dim) : 0 < P.halfWidth i := by
  grind [halfWidth, P.one_lt_length i]

lemma cast_halfWidth (P : GAP G) (i : Fin P.dim) :
    ((P.halfWidth i : ℕ) : ℝ) = (P.length i : ℝ) - 1 := by
  rw [halfWidth, Nat.cast_sub (P.length_pos i), Nat.cast_one]

/-- The image under the step map of an integer vector in the `m`-dilate of the coefficient box lies
in `P.boundedStepImage m`. -/
lemma stepHom_mem_boundedStepImage [DecidableEq G] {P : GAP G} {m : ℕ} {v : Fin P.dim → ℤ}
    (hv : v ∈ intBox fun i ↦ m * P.halfWidth i) : stepHom P v ∈ P.boundedStepImage m :=
  Finset.mem_image_of_mem _ hv

/-! ### The rank of the short relations

The relation lattice of a progression in `ZMod q` has full rank, since it contains `q • ℤ ^ d`,
but that of a progression in `ℤ` does not. The rank reduction therefore does not use the
successive minima of the relation lattice. It uses the largest number of linearly independent
relations in a fixed dilate of the coefficient box, which is defined in every group. -/

open Classical in
/-- The largest `k ≤ dim` such that the `t`-dilate of the coefficient box of `P` contains `k`
linearly independent relations of `P`. -/
def shortRelationRank (P : GAP G) (t : ℝ) : ℕ :=
  Nat.findGreatest (fun k ↦ HasIndependentShort P.relations P.halfWidth k t) P.dim

open Classical in
lemma shortRelationRank_le_dim (P : GAP G) (t : ℝ) : P.shortRelationRank t ≤ P.dim :=
  Nat.findGreatest_le _

open Classical in
/-- A family of `k ≤ dim` independent relations in the `t`-dilate of the coefficient box bounds the
short rank from below. -/
lemma le_shortRelationRank {P : GAP G} {k : ℕ} {t : ℝ} (hk : k ≤ P.dim)
    (h : HasIndependentShort P.relations P.halfWidth k t) : k ≤ P.shortRelationRank t :=
  Nat.le_findGreatest hk h

open Classical in
/-- The short rank is attained by that many independent relations in the `t`-dilate of the
coefficient box. -/
lemma hasIndependentShort_shortRelationRank (P : GAP G) (t : ℝ) :
    HasIndependentShort P.relations P.halfWidth (P.shortRelationRank t) t :=
  Nat.findGreatest_spec (P := fun k ↦ HasIndependentShort P.relations P.halfWidth k t)
    (Nat.zero_le _) ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩

/-- A progression with no nonzero relation in the `2`-dilate of its coefficient box is `2`-proper.
Indeed a relation `v` in the coefficient box of `P + P` has `|v i| ≤ 2 * (P.length i - 1)`. -/
lemma proper_add_self_of_shortRelationRank_eq_zero {P : GAP G}
    (hrank : P.shortRelationRank 2 = 0) : (P + P).Proper := by
  rw [proper_add_self_iff]
  intro v hv hlt
  by_contra hne
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 hne
  have hshort : IsShort P.halfWidth 2 v := by
    intro i
    rw [← Int.cast_abs, P.cast_halfWidth]
    exact_mod_cast (by grind [P.length_pos i, hlt i] : |v i| ≤ 2 * ((P.length i : ℤ) - 1))
  grind [le_shortRelationRank (Nat.succ_le_of_lt i₀.pos)
    ⟨fun _ ↦ v, linearIndependent_unique_iff.mpr hne, fun _ ↦ ⟨hv, hshort⟩⟩]

/-! ### The short relations and their saturated span -/

/-- A family of `P.shortRelationRank t` linearly independent relations of `P` in the `t`-dilate of
its coefficient box. -/
def shortRelations (P : GAP G) (t : ℝ) : Fin (P.shortRelationRank t) → Fin P.dim → ℤ :=
  (P.hasIndependentShort_shortRelationRank t).choose

lemma linearIndependent_shortRelations (P : GAP G) (t : ℝ) :
    LinearIndependent ℤ (P.shortRelations t) := by
  obtain ⟨h, -⟩ := (P.hasIndependentShort_shortRelationRank t).choose_spec
  exact h

lemma shortRelations_mem_relations (P : GAP G) (t : ℝ) (j : Fin (P.shortRelationRank t)) :
    P.shortRelations t j ∈ P.relations := by
  obtain ⟨-, h⟩ := (P.hasIndependentShort_shortRelationRank t).choose_spec
  obtain ⟨hj, -⟩ := h j
  exact hj

lemma isShort_shortRelations (P : GAP G) (t : ℝ) (j : Fin (P.shortRelationRank t)) :
    IsShort P.halfWidth t (P.shortRelations t j) := by
  obtain ⟨-, h⟩ := (P.hasIndependentShort_shortRelationRank t).choose_spec
  obtain ⟨-, hj⟩ := h j
  exact hj

lemma span_shortRelations_le_relations (P : GAP G) (t : ℝ) :
    Submodule.span ℤ (Set.range (P.shortRelations t)) ≤ AddSubgroup.toIntSubmodule P.relations := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact P.shortRelations_mem_relations t j

/-- The saturated span of the short relations: the integer vectors in their real span. -/
abbrev shortRelationSpan (P : GAP G) (t : ℝ) : Submodule ℤ (Fin P.dim → ℤ) :=
  saturatedSpan (Finset.univ.image (P.shortRelations t))

lemma finrank_shortRelationSpan (P : GAP G) (t : ℝ) :
    Module.finrank ℤ (P.shortRelationSpan t) = P.shortRelationRank t := by
  rw [shortRelationSpan, finrank_saturatedSpan,
    finrank_integerGeneratedSubspace_image (P.linearIndependent_shortRelations t)]

/-- The saturated span of the short relations has a Smith normal form of rank
`P.shortRelationRank t`. -/
lemma nonempty_smithNormalForm_shortRelationSpan (P : GAP G) (t : ℝ) :
    Nonempty (Module.Basis.SmithNormalForm (P.shortRelationSpan t) (Fin P.dim)
      (P.shortRelationRank t)) := by
  obtain ⟨n, snf⟩ := (P.shortRelationSpan t).smithNormalForm (Pi.basisFun ℤ (Fin P.dim))
  obtain rfl : n = P.shortRelationRank t := by
    rw [← P.finrank_shortRelationSpan t, Module.finrank_eq_card_basis snf.bN, Fintype.card_fin]
  exact ⟨snf⟩

/-- Every relation in the `t`-dilate of the coefficient box lies in the saturated span of the short
relations. Otherwise adding it to the short relations would give `P.shortRelationRank t + 1`
independent relations in the dilate. -/
lemma mem_shortRelationSpan {P : GAP G} {t : ℝ} {w : Fin P.dim → ℤ} (hw : w ∈ P.relations)
    (hshort : IsShort P.halfWidth t w) : w ∈ P.shortRelationSpan t := by
  by_contra hspan
  have hindep : LinearIndependent ℤ (Fin.cons w (P.shortRelations t)) := by
    refine .finCons' w _ (P.linearIndependent_shortRelations t) ?_
    intro c y hy hcy
    by_contra hc
    have hcw : c • w ∈ P.shortRelationSpan t := by
      rw [eq_neg_of_add_eq_zero_left hcy]
      exact neg_mem (span_range_le_saturatedSpan _ hy)
    exact hspan (mem_saturatedSpan_of_zsmul_mem hc hcw)
  grind [le_shortRelationRank (by simpa using hindep.fintype_card_le_finrank)
    ⟨_, hindep, Fin.cases ⟨hw, hshort⟩ fun j ↦
      ⟨P.shortRelations_mem_relations t j, P.isShort_shortRelations t j⟩⟩]

/-- The image under the step map of a vector in the saturated span of the short relations lies in
the image of the `2 * d`-dilate of the coefficient box. Indeed rounding the coefficients of its
expansion in the short relations leaves a vector of that dilate with the same image. -/
lemma stepHom_mem_boundedStepImage_of_mem_shortRelationSpan [DecidableEq G] {P : GAP G}
    {x : Fin P.dim → ℤ} (hx : x ∈ P.shortRelationSpan 2) :
    stepHom P x ∈ P.boundedStepImage (2 * P.dim) := by
  obtain ⟨y, hxy, hy⟩ := exists_congr_span_isShort (P.isShort_shortRelations 2) hx
  have hstep : stepHom P x = stepHom P y := by
    rw [← sub_eq_zero, ← map_sub]
    exact P.span_shortRelations_le_relations 2 hxy
  rw [hstep]
  refine stepHom_mem_boundedStepImage (mem_intBox_of_abs_le ?_)
  intro i
  refine (hy i).trans ?_
  push_cast
  nlinarith [(Nat.cast_le.mpr (P.shortRelationRank_le_dim 2) : (_ : ℝ) ≤ P.dim),
    (Nat.cast_nonneg (P.halfWidth i) : (0 : ℝ) ≤ _)]

/-- Multiples of a nonzero element of a prime cyclic group are distinct below the modulus. -/
lemma injOn_nsmul_of_prime {q : ℕ} (hq : Nat.Prime q) {a : ZMod q} (ha : a ≠ 0) :
    Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio q) := by
  have : Fact q.Prime := ⟨hq⟩
  intro m hm n hn h
  simp only [nsmul_eq_mul] at h
  rw [← ZMod.val_cast_of_lt hm, ← ZMod.val_cast_of_lt hn, mul_right_cancel₀ ha h]

/-- Multiples of a nonzero element of a torsion-free group are distinct. -/
lemma injOn_nsmul_of_isAddTorsionFree [IsAddTorsionFree G] (N : ℕ) {a : G} (ha : a ≠ 0) :
    Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N) :=
  ((IsAddLeftRegular.all a).nsmul_injective ha).injOn

/-- Suppose that the multiples `n • a` with `n < N` of every nonzero `a` are distinct, as in a
cyclic group of prime order `N` or in a torsion-free group, and that
`(2 * (2 * d) + 1) ^ d * #P.toFinset < N`. Then the saturated span of the short relations of `P`
consists of relations. Otherwise the first `N` multiples of the image of a vector in the span that
is not a relation would be `N` distinct elements of the image of the `2 * d`-dilate of the
coefficient box. -/
lemma shortRelationSpan_le_relations [DecidableEq G] {N : ℕ} {P : GAP G}
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N))
    (hcard : (2 * (2 * P.dim) + 1) ^ P.dim * P.toFinset.card < N) :
    (P.shortRelationSpan 2).toAddSubgroup ≤ P.relations := by
  intro x hx
  by_contra hrel
  have hmaps : Set.MapsTo (fun n : ℕ ↦ n • stepHom P x) (Finset.range N)
      (P.boundedStepImage (2 * P.dim)) := by
    intro n _
    dsimp only
    rw [← map_nsmul]
    exact stepHom_mem_boundedStepImage_of_mem_shortRelationSpan (nsmul_mem hx n)
  grind [Finset.card_le_card_of_injOn _ hmaps (by simpa using hG (stepHom P x) hrel),
    Finset.card_range, P.card_boundedStepImage_le (2 * P.dim)]

/-! ### Projecting by a saturated span -/

/-- The image of the coefficient box after quotienting by a saturated span in Smith
coordinates. -/
def smithQuotientBody (P : GAP G) {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    Set (Fin (P.dim - n) → ℝ) :=
  smithRealQuotientMap snf '' BoxLattice.realBox P.halfWidth

lemma isCompact_smithQuotientBody {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    IsCompact (P.smithQuotientBody snf) :=
  (BoxLattice.isCompact_realBox P.halfWidth).image
    (LinearMap.continuous_of_finiteDimensional (smithRealQuotientMap snf))

/-- The integer points of the projected coefficient box. -/
def smithQuotientIntegerPoints (P : GAP G) {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    Set (Fin (P.dim - n) → ℤ) :=
  {v | intVectorToReal v ∈ P.smithQuotientBody snf}

lemma smithQuotientIntegerPoints_finite {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    (P.smithQuotientIntegerPoints snf).Finite := by
  let L : AddSubgroup (Fin (P.dim - n) → ℝ) := (⊤ : AddSubgroup _).map intVectorToReal
  have : DiscreteTopology L := BoxLattice.discreteTopology_map ⊤
  have hinter : (P.smithQuotientBody snf ∩ (L : Set (Fin (P.dim - n) → ℝ))).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (P.isCompact_smithQuotientBody snf).isBounded AddSubgroup.isClosed_of_discrete
  refine Set.Finite.of_finite_image (hinter.subset ?_) intVectorToReal_injective.injOn
  rintro x ⟨v, hv, rfl⟩
  exact ⟨hv, AddSubgroup.mem_map.mpr ⟨v, Set.mem_univ v, rfl⟩⟩

/-- The finite set of integer points of the projected coefficient box. -/
def smithQuotientCoords (P : GAP G) {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    Finset (Fin (P.dim - n) → ℤ) :=
  (smithQuotientIntegerPoints_finite snf).toFinset

lemma mem_smithQuotientCoords {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    {snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n}
    {v : Fin (P.dim - n) → ℤ} :
    v ∈ P.smithQuotientCoords snf ↔ intVectorToReal v ∈ P.smithQuotientBody snf := by
  rw [smithQuotientCoords, Set.Finite.mem_toFinset]
  rfl

/-- The integer points of the projected coefficient box lie in a proper GAP of dimension at most
`d - n` whose size exceeds their number by a factor depending only on `d - n`. -/
lemma exists_proper_gap_smithQuotientCoords {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n) :
    ∃ Q : GAP (Fin (P.dim - n) → ℤ), Q.Proper ∧
      P.smithQuotientCoords snf ⊆ Q.toFinset ∧ Q.dim ≤ P.dim - n ∧
      Q.toFinset.card ≤ latticeBoxFactor (P.dim - n) * (P.smithQuotientCoords snf).card :=
  exists_proper_gap_image_realBox P.halfWidth_pos (smithRealQuotientMap_intCast snf)
    (smithRealQuotientMap_surjective snf) fun _ ↦ mem_smithQuotientCoords

/-- The coefficient vectors of the points of `P` map to integer points of the projected
coefficient box. -/
lemma smithQuotientMap_mem_smithQuotientCoords {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n)
    {v : Fin P.dim → ℤ} (hv : v ∈ symBox P) :
    smithQuotientMap snf v ∈ P.smithQuotientCoords snf := by
  rw [mem_smithQuotientCoords, ← smithRealQuotientMap_intCast]
  refine ⟨intVectorToReal v, ?_, rfl⟩
  rw [BoxLattice.mem_realBox]
  intro i
  rw [intVectorToReal_apply, ← Int.cast_abs, P.cast_halfWidth]
  exact_mod_cast (by grind [mem_symBox.mp hv i] : |v i| ≤ (P.length i : ℤ) - 1)

/-- If a saturated span consists of relations, then `P` lies in the image of every progression
containing the integer points of the projected coefficient box, translated by the origin of `P`. -/
lemma toFinset_subset_shift_map [DecidableEq G] {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    {snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n}
    (hrel : (saturatedSpan S).toAddSubgroup ≤ P.relations)
    {Q : GAP (Fin (P.dim - n) → ℤ)} (hQ : P.smithQuotientCoords snf ⊆ Q.toFinset) :
    P.toFinset ⊆ ((Q.map (stepsHom (P.smithQuotientStep snf))).shift P.origin).toFinset := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := P.mem_toFinset_iff_exists_intCoeffs.mp hx
  have hcQ : smithQuotientMap snf c ∈ Q.toFinset := by
    refine hQ (smithQuotientMap_mem_smithQuotientCoords snf (mem_symBox.mpr ?_))
    intro i
    grind [abs_of_nonneg, hc i]
  rw [toFinset_shift, toFinset_map]
  refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hcQ, ?_⟩
  rw [P.stepHom_smithQuotientMap snf hrel]
  exact add_comm _ _

/-- If a saturated span of rank `n` consists of relations, then `P` lies in a GAP of dimension at
most `d - n` whose size exceeds the number of integer points of the projected coefficient box by
a factor depending only on `d - n`. -/
lemma exists_toFinset_subset_dim_le_card_le_of_saturatedSpan_le_relations [DecidableEq G]
    {P : GAP G} {n : ℕ} {S : Finset (Fin P.dim → ℤ)}
    (snf : Module.Basis.SmithNormalForm (saturatedSpan S) (Fin P.dim) n)
    (hrel : (saturatedSpan S).toAddSubgroup ≤ P.relations) :
    ∃ Q : GAP G, P.toFinset ⊆ Q.toFinset ∧ Q.dim ≤ P.dim - n ∧
      (Q.toFinset.card : ℝ) ≤
        latticeBoxFactor (P.dim - n) * (P.smithQuotientCoords snf).card := by
  obtain ⟨Q, -, hQ, hdim, hcard⟩ := exists_proper_gap_smithQuotientCoords snf
  refine ⟨_, toFinset_subset_shift_map hrel hQ, (Q.dim_map_le _).trans hdim, ?_⟩
  rw [toFinset_shift]
  exact_mod_cast (Finset.card_image_le.trans (Q.card_map_le _)).trans hcard

/-! ### Counting the projected integer points

From here on the saturated span is that of the short relations, and `r` denotes the short rank
`P.shortRelationRank 2`. -/

/-- Let `y` be an integer point of the quotient that is the image of a real vector `b`. Then `y` is
the image of an integer vector `z` with `|z i| ≤ |b i| + r * (2 * P.halfWidth i)`. Indeed the lift
of `y` with zero coordinates along the span differs from `b` by a real combination of the short
relations, whose coefficients can be rounded. -/
lemma exists_smithQuotientMap_eq_of_smithRealQuotientMap_eq {P : GAP G} {n : ℕ}
    (snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n)
    {y : Fin (P.dim - n) → ℤ} {b : Fin P.dim → ℝ}
    (hb : smithRealQuotientMap snf b = intVectorToReal y) :
    ∃ z, smithQuotientMap snf z = y ∧
      ∀ i, |(z i : ℝ)| ≤ |b i| + P.shortRelationRank 2 * (2 * P.halfWidth i) := by
  have hspan : intVectorToReal (smithQuotientLift snf y) - b ∈
      integerGeneratedSubspace (Finset.univ.image (P.shortRelations 2)) := by
    rw [← smithRealQuotientMap_eq_zero_iff snf, map_sub, smithRealQuotientMap_intCast,
      smithQuotientMap_lift, hb, sub_self]
  rw [integerGeneratedSubspace_image_univ] at hspan
  obtain ⟨z, hz, hbound⟩ := exists_congr_close_isShort (P.isShort_shortRelations 2) hspan
  refine ⟨z, ?_, hbound⟩
  rw [← smithQuotientMap_lift snf y, eq_comm, smithQuotientMap_eq_iff]
  exact span_range_le_saturatedSpan _ hz

/-- Every integer point of the projected coefficient box is the image of an integer vector in the
`(2 * r + 1)`-dilate of the coefficient box. -/
lemma exists_bounded_lift_smithQuotientCoords {P : GAP G} {n : ℕ}
    {snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n}
    {y : Fin (P.dim - n) → ℤ} (hy : y ∈ P.smithQuotientCoords snf) :
    ∃ z ∈ intBox fun i ↦ (2 * P.shortRelationRank 2 + 1) * P.halfWidth i,
      smithQuotientMap snf z = y := by
  obtain ⟨b, hb, hby⟩ := mem_smithQuotientCoords.mp hy
  obtain ⟨z, hzy, hz⟩ := exists_smithQuotientMap_eq_of_smithRealQuotientMap_eq snf hby
  refine ⟨z, mem_intBox_of_abs_le ?_, hzy⟩
  intro i
  push_cast
  linarith [hz i, BoxLattice.mem_realBox.mp hb i]

/-- If the saturated span of the short relations consists of relations, then the image in the group
of the integer points of the projected coefficient box lies in the image of the `(2 * r + 1)`-dilate
of the coefficient box, so it has at most `(2 * (2 * r + 1) + 1) ^ d * #P.toFinset` elements. -/
lemma card_image_smithQuotientCoords_le [DecidableEq G] {P : GAP G} {n : ℕ}
    (snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n)
    (hrel : (P.shortRelationSpan 2).toAddSubgroup ≤ P.relations) :
    ((P.smithQuotientCoords snf).image (stepsHom (P.smithQuotientStep snf))).card ≤
      (2 * (2 * P.shortRelationRank 2 + 1) + 1) ^ P.dim * P.toFinset.card := by
  refine (Finset.card_le_card ?_).trans (P.card_boundedStepImage_le _)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, rfl⟩ := exists_bounded_lift_smithQuotientCoords hy
  rw [P.stepHom_smithQuotientMap snf hrel]
  exact stepHom_mem_boundedStepImage hz

/-- Two integer points of the projected coefficient box with the same image in the group differ by
the image of a relation in the `(2 * r + 2)`-dilate of the coefficient box. -/
lemma exists_bounded_relation_of_stepsHom_eq {P : GAP G} {n : ℕ}
    {snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n}
    (hrel : (P.shortRelationSpan 2).toAddSubgroup ≤ P.relations)
    {y y₀ : Fin (P.dim - n) → ℤ} (hy : y ∈ P.smithQuotientCoords snf)
    (hy₀ : y₀ ∈ P.smithQuotientCoords snf)
    (himage : stepsHom (P.smithQuotientStep snf) y = stepsHom (P.smithQuotientStep snf) y₀) :
    ∃ z ∈ P.relations, smithQuotientMap snf z = y - y₀ ∧
      z ∈ intBox fun i ↦ (2 * P.shortRelationRank 2 + 2) * P.halfWidth i := by
  obtain ⟨b, hb, hby⟩ := mem_smithQuotientCoords.mp hy
  obtain ⟨b₀, hb₀, hby₀⟩ := mem_smithQuotientCoords.mp hy₀
  obtain ⟨z, hzy, hz⟩ := exists_smithQuotientMap_eq_of_smithRealQuotientMap_eq snf
    (y := y - y₀) (b := b - b₀) (by simp [hby, hby₀])
  refine ⟨z, AddMonoidHom.mem_ker.mpr ?_, hzy, mem_intBox_of_abs_le ?_⟩
  · rw [← P.stepHom_smithQuotientMap snf hrel, hzy, map_sub, himage, sub_self]
  · intro i
    simp only [Pi.sub_apply] at hz
    push_cast
    linarith [hz i, abs_sub (b i) (b₀ i), BoxLattice.mem_realBox.mp hb i,
      BoxLattice.mem_realBox.mp hb₀ i]

/-- Two relations of `P` with distinct images in the quotient are separated by the `2`-dilate of
the coefficient box. Otherwise their difference would be a relation in the `2`-dilate outside the
saturated span of the short relations. -/
lemma exists_lt_abs_sub_of_smithQuotientMap_ne {P : GAP G} {n : ℕ}
    {snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n}
    {z z' : Fin P.dim → ℤ} (hz : z ∈ P.relations) (hz' : z' ∈ P.relations)
    (hne : smithQuotientMap snf z ≠ smithQuotientMap snf z') :
    ∃ i, ((2 * P.halfWidth i : ℕ) : ℤ) < |z i - z' i| := by
  by_contra! h
  refine hne ((smithQuotientMap_eq_iff snf z z').mpr (mem_shortRelationSpan
    (P.relations.sub_mem hz hz') ?_))
  intro i
  exact_mod_cast h i

/-- Relations of `P` in the `(2 * r + 2)`-dilate of the coefficient box with distinct images in the
quotient number at most `(2 * r + 4) ^ d`, by the packing bound. -/
lemma card_le_of_injOn_smithQuotientMap {P : GAP G} {n : ℕ}
    {snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n}
    {Z : Finset (Fin P.dim → ℤ)} (hrel : ∀ z ∈ Z, z ∈ P.relations)
    (hbox : Z ⊆ intBox fun i ↦ (2 * P.shortRelationRank 2 + 2) * P.halfWidth i)
    (hinj : Set.InjOn (smithQuotientMap snf) Z) :
    Z.card ≤ (2 * P.shortRelationRank 2 + 4) ^ P.dim := by
  refine Nat.le_of_mul_le_mul_right ((card_mul_prod_le_of_separated hbox
    fun u hu w hw huw ↦ exists_lt_abs_sub_of_smithQuotientMap_ne (hrel u hu) (hrel w hw)
      (hinj.ne hu hw huw)).trans ?_) (by positivity)
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  gcongr
  nlinarith

variable [DecidableEq G]

/-- If the saturated span of the short relations consists of relations, then each fiber of the
map to the group on the integer points of the projected coefficient box has at most
`(2 * r + 4) ^ d` elements. -/
lemma card_filter_stepsHom_eq_le {P : GAP G} {n : ℕ}
    {snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n}
    (hrel : (P.shortRelationSpan 2).toAddSubgroup ≤ P.relations)
    {y₀ : Fin (P.dim - n) → ℤ} (hy₀ : y₀ ∈ P.smithQuotientCoords snf) :
    ((P.smithQuotientCoords snf).filter fun y ↦
      stepsHom (P.smithQuotientStep snf) y = stepsHom (P.smithQuotientStep snf) y₀).card ≤
        (2 * P.shortRelationRank 2 + 4) ^ P.dim := by
  set F := (P.smithQuotientCoords snf).filter fun y ↦
    stepsHom (P.smithQuotientStep snf) y = stepsHom (P.smithQuotientStep snf) y₀
  have hlift : ∀ y ∈ F, ∃ z ∈ P.relations, smithQuotientMap snf z = y - y₀ ∧
      z ∈ intBox fun i ↦ (2 * P.shortRelationRank 2 + 2) * P.halfWidth i := by
    intro y hy
    obtain ⟨hy, himage⟩ := Finset.mem_filter.mp hy
    exact exists_bounded_relation_of_stepsHom_eq hrel hy hy₀ himage
  choose! z hzrel hzmap hzbox using hlift
  have hinj : Set.InjOn (smithQuotientMap snf ∘ z) F := by
    intro a ha b hb hab
    simpa [hzmap a ha, hzmap b hb] using hab
  rw [← Finset.card_image_of_injOn hinj.of_comp]
  apply card_le_of_injOn_smithQuotientMap
  · simpa using hzrel
  · simpa [Finset.image_subset_iff] using hzbox
  · rw [Finset.coe_image]
    exact hinj.image_of_comp

/-- If the saturated span of the short relations consists of relations, then the projected
coefficient box has at most `((2 * r + 4) * (2 * (2 * r + 1) + 1)) ^ d * #P.toFinset` integer
points, by the bound on their image in the group and the bound on each fiber. -/
lemma card_smithQuotientCoords_le {P : GAP G} {n : ℕ}
    (snf : Module.Basis.SmithNormalForm (P.shortRelationSpan 2) (Fin P.dim) n)
    (hrel : (P.shortRelationSpan 2).toAddSubgroup ≤ P.relations) :
    (P.smithQuotientCoords snf).card ≤
      ((2 * P.shortRelationRank 2 + 4) * (2 * (2 * P.shortRelationRank 2 + 1) + 1)) ^ P.dim *
        P.toFinset.card := by
  refine (Finset.card_le_mul_card_image (f := stepsHom (P.smithQuotientStep snf)) _
    ((2 * P.shortRelationRank 2 + 4) ^ P.dim) ?_).trans ?_
  · intro g hg
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hg
    exact card_filter_stepsHom_eq_le hrel hy₀
  · rw [mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ (card_image_smithQuotientCoords_le snf hrel)

/-! ### One step of properization -/

/-- One step of properization. Suppose that the multiples `n • a` with `n < N` of every nonzero `a`
are distinct and that `(2 * (2 * d) + 1) ^ d * #P.toFinset < N`. Then either `P` is `2`-proper, or
dividing by the saturated span of the short relations gives a GAP of smaller dimension containing
`P`, of size at most `exp (2 * (d + 2) ^ 2 * log (d + 2)) * #P.toFinset`. -/
lemma proper_add_self_or_exists_gap_dim_lt {N : ℕ} {P : GAP G}
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N))
    (hcard : (2 * (2 * P.dim) + 1) ^ P.dim * P.toFinset.card < N) :
    (P + P).Proper ∨ ∃ Q : GAP G, P.toFinset ⊆ Q.toFinset ∧ Q.dim < P.dim ∧
      Q.toFinset.card ≤
        Real.exp (2 * (P.dim + 2) ^ 2 * Real.log (P.dim + 2)) * P.toFinset.card := by
  by_cases hrank : P.shortRelationRank 2 = 0
  · exact Or.inl (proper_add_self_of_shortRelationRank_eq_zero hrank)
  obtain ⟨snf⟩ := P.nonempty_smithNormalForm_shortRelationSpan 2
  have hrel := shortRelationSpan_le_relations hG hcard
  obtain ⟨Q, hPQ, hdim, hQcard⟩ :=
    exists_toFinset_subset_dim_le_card_le_of_saturatedSpan_le_relations snf hrel
  have hcoords : ((P.smithQuotientCoords snf).card : ℝ) ≤
      ((2 * (P.shortRelationRank 2 : ℝ) + 4) * (2 * (2 * (P.shortRelationRank 2 : ℝ) + 1) + 1)) ^
        P.dim * P.toFinset.card := by
    exact_mod_cast card_smithQuotientCoords_le snf hrel
  refine Or.inr ⟨Q, hPQ, hdim.trans_lt (by grind [P.shortRelationRank_le_dim 2]),
    hQcard.trans ((mul_le_mul_of_nonneg_left hcoords (by positivity)).trans ?_)⟩
  rw [← mul_assoc]
  gcongr
  exact latticeBoxFactor_mul_pow_le_exp (P.shortRelationRank_le_dim 2)

end GAP

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Properization.Iteration -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/







/-!
# Iterated properization

Let `P` be a GAP of dimension `d` in an abelian group in which the multiples `n • a` with `n < N`
of every nonzero `a` are distinct, with `N` large compared with `#P.toFinset`. Each application of
`GAP.proper_add_self_or_exists_gap_dim_lt` costs a factor `exp (2 * (d + 2) ^ 2 * log (d + 2))`
and either finds that the progression is `2`-proper or lowers its dimension. Iterating proves that
`P` lies in a `2`-proper GAP of dimension at most `d` and of size at most
`exp (2 * (d + 2) ^ 3 * log (d + 2)) * #P.toFinset`.

## Main definitions

* `properizationExponent`: the exponent `2 * (d + 2) ^ 3 * log (d + 2)` in the size bound of
  properization.

## Main statements

* `exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_injOn_nsmul`: the iterated statement.
* `exists_twoProperGAP_zmod_toFinset_subset_dim_le_card_le` and
  `exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_isAddTorsionFree`: the statements in
  `ZMod q` for prime `q` and in torsion-free groups.
-/



namespace ChangFreimanRuzsa

noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- The exponent `2 * (d + 2) ^ 3 * log (d + 2)` in the size bound of properization. -/
def properizationExponent (d : ℝ) : ℝ := 2 * (d + 2) ^ 3 * Real.log (d + 2)

lemma properizationExponent_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ properizationExponent d :=
  mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (by linarith) 3)) (log_add_two_pos hd).le

lemma properizationExponent_mono {d d' : ℝ} (hd : 0 ≤ d) (hdd' : d ≤ d') :
    properizationExponent d ≤ properizationExponent d' := by
  rw [properizationExponent, properizationExponent, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_two_pow_three_mul_log_le hd hdd') zero_le_two

/-- For `0 ≤ x`, `2 * (x + 2) ^ 2 * log (x + 2)`, the exponent of one step of properization, is at
most `properizationExponent x`. -/
lemma mul_sq_mul_log_le_properizationExponent {x : ℝ} (hx : 0 ≤ x) :
    2 * (x + 2) ^ 2 * Real.log (x + 2) ≤ properizationExponent x := by
  rw [properizationExponent]
  nlinarith [two_mul_add_two_sq_mul_log_le hx,
    mul_nonneg (pow_nonneg (by linarith : 0 ≤ x + 2) 3) (log_add_two_pos hx).le]

/-- If `exp (properizationExponent d) * #P.toFinset ≤ N`, then `P` satisfies the hypothesis
`(2 * (2 * d) + 1) ^ d * #P.toFinset < N` of `GAP.proper_add_self_or_exists_gap_dim_lt`. -/
lemma GAP.mul_card_lt_of_exp_mul_card_le [DecidableEq G] {N : ℕ} {P : GAP G}
    (hcard : Real.exp (properizationExponent P.dim) * P.toFinset.card ≤ N) :
    (2 * (2 * P.dim) + 1) ^ P.dim * P.toFinset.card < N := by
  have hexp : Real.exp (((P.dim : ℝ) + 2) ^ 2 * Real.log ((P.dim : ℝ) + 2)) <
      Real.exp (properizationExponent P.dim) := by
    rw [Real.exp_lt_exp]
    linarith [mul_sq_mul_log_le_properizationExponent (Nat.cast_nonneg (α := ℝ) P.dim),
      mul_pos (pow_pos (by positivity : (0 : ℝ) < (P.dim : ℝ) + 2) 2)
        (log_add_two_pos (Nat.cast_nonneg (α := ℝ) P.dim))]
  exact_mod_cast ((mul_le_mul_of_nonneg_right (two_mul_two_mul_add_one_pow_le_exp P.dim)
    (Nat.cast_nonneg _)).trans_lt (mul_lt_mul_of_pos_right hexp
      (mod_cast P.nonempty.card_pos))).trans_le hcard

/-- For `e < d` and `0 ≤ x`, writing `E` for `properizationExponent`,
`exp (E e) * (exp (2 * (d + 2) ^ 2 * log (d + 2)) * x) ≤ exp (E d) * x`. -/
lemma exp_mul_exp_mul_le_of_lt {e d : ℕ} (hed : e < d) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (properizationExponent e) *
        (Real.exp (2 * ((d : ℝ) + 2) ^ 2 * Real.log ((d : ℝ) + 2)) * x) ≤
      Real.exp (properizationExponent d) * x := by
  rw [← mul_assoc, ← Real.exp_add]
  gcongr
  exact mul_pow_three_mul_log_add_le zero_le_two hed

variable [DecidableEq G]

/-- Let `P` be a GAP of dimension `d` in an abelian group in which the multiples `n • a` with
`n < N` of every nonzero `a` are distinct. Write `E d = 2 * (d + 2) ^ 3 * log (d + 2)` for
`properizationExponent d` and suppose `exp (E d) * #P.toFinset ≤ N`. Then `P` lies in a `2`-proper
GAP of dimension at most `d` and of size at most `exp (E d) * #P.toFinset`. The proof iterates
`GAP.proper_add_self_or_exists_gap_dim_lt`: each step costs a factor
`exp (2 * (d + 2) ^ 2 * log (d + 2))` and either finds that the progression is `2`-proper or
lowers the dimension. -/
lemma exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_injOn_nsmul {N : ℕ} (P : GAP G)
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N))
    (hcard : Real.exp (properizationExponent P.dim) * P.toFinset.card ≤ N) :
    ∃ Q : GAP G, (Q + Q).Proper ∧ P.toFinset ⊆ Q.toFinset ∧ Q.dim ≤ P.dim ∧
      Q.toFinset.card ≤ Real.exp (properizationExponent P.dim) * P.toFinset.card := by
  induction hd : P.dim using Nat.strong_induction_on generalizing P with
  | h d ih =>
    subst hd
    rcases GAP.proper_add_self_or_exists_gap_dim_lt hG
      (GAP.mul_card_lt_of_exp_mul_card_le hcard) with hP | ⟨Q, hPQ, hdim, hQcard⟩
    · refine ⟨P, hP, subset_rfl, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) ?_⟩
      exact Real.one_le_exp (properizationExponent_nonneg (Nat.cast_nonneg _))
    · have hQbound := mul_le_mul_of_nonneg_left hQcard
        (Real.exp_pos (properizationExponent Q.dim)).le
      obtain ⟨R, hR, hQR, hRdim, hRcard⟩ := ih Q.dim hdim Q
        (hQbound.trans ((exp_mul_exp_mul_le_of_lt hdim (by positivity)).trans hcard)) rfl
      exact ⟨R, hR, hPQ.trans hQR, hRdim.trans hdim.le,
        hRcard.trans (hQbound.trans (exp_mul_exp_mul_le_of_lt hdim (by positivity)))⟩

/-- Properization in `ZMod q` for a prime `q` with
`exp (properizationExponent d) * #P.toFinset ≤ q`. -/
lemma exists_twoProperGAP_zmod_toFinset_subset_dim_le_card_le {q : ℕ} (P : GAP (ZMod q))
    (hq : Nat.Prime q) (hcard : Real.exp (properizationExponent P.dim) * P.toFinset.card ≤ q) :
    ∃ Q : GAP (ZMod q), (Q + Q).Proper ∧ P.toFinset ⊆ Q.toFinset ∧ Q.dim ≤ P.dim ∧
      Q.toFinset.card ≤ Real.exp (properizationExponent P.dim) * P.toFinset.card :=
  exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_injOn_nsmul P
    (fun _ ha ↦ GAP.injOn_nsmul_of_prime hq ha) hcard

/-- Properization in a torsion-free group, such as `ℤ`, with no condition on `#P.toFinset`. -/
lemma exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_isAddTorsionFree [IsAddTorsionFree G]
    (P : GAP G) :
    ∃ Q : GAP G, (Q + Q).Proper ∧ P.toFinset ⊆ Q.toFinset ∧ Q.dim ≤ P.dim ∧
      Q.toFinset.card ≤ Real.exp (properizationExponent P.dim) * P.toFinset.card :=
  exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_injOn_nsmul P
    (fun _ ha ↦ GAP.injOn_nsmul_of_isAddTorsionFree _ ha) (Nat.le_ceil _)

end

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.ZMod -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/






/-!
# Chang's theorem in `ZMod q`

Let `q` be a prime and let `X : Finset (ZMod q)` satisfy `#(X + X) ≤ κ * #X`. Write `c` for
`containerExponent κ`, `C` for `zmodExponent κ` and `d` for `bohrGAPDim κ`. If `256 * d ≤ #X` and
`exp C * #X ≤ q`, then `X` lies in a `2`-proper generalized arithmetic progression of dimension at
most `c` and of size at most `exp C * #X`.

The proof has two stages. `exists_gap_zmod_subset_dim_le_card_le` puts `X` in a progression of
dimension at most `c` and of size at most `exp c * #X`, and
`exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_injOn_nsmul` replaces that progression by a
`2`-proper one. The second stage holds in every abelian group in which the small multiples of each
nonzero element are distinct. It is stated in that generality as
`exists_twoProperGAP_subset_dim_le_card_le_of_subset_gap`, and `ChangFreimanRuzsa.Int` applies
it to sets of integers.

## Main definitions

* `zmodExponent κ`: the exponent of the bound for the size of the progression.

## Main statements

* `exists_twoProperGAP_subset_dim_le_card_le_of_subset_gap`: the second stage, in a group with no
  small torsion.
* `exists_twoProperGAP_zmod_of_small_sumset`: Chang's theorem in `ZMod q`.
-/



open Finset
open scoped Pointwise

namespace ChangFreimanRuzsa

/-- The exponent `properizationExponent c + c` of the bound for the size of the progression in
Chang's theorem in `ZMod q`, where `c` is `containerExponent κ`. -/
 noncomputable def zmodExponent (κ : ℝ) : ℝ :=
  properizationExponent (containerExponent κ) + containerExponent κ

/-- The second stage of Chang's theorem, in an abelian group in which the multiples `n • a` with
`n < N` of every nonzero `a` are distinct. Write `c` for `containerExponent κ` and `C` for
`zmodExponent κ`. Let `X` lie in a progression `P` of dimension at most `c` and of size at most
`exp c * #X`. If `exp C * #X ≤ N`, then `X` lies in a `2`-proper progression of dimension at most
`c` and of size at most `exp C * #X`. -/
lemma exists_twoProperGAP_subset_dim_le_card_le_of_subset_gap {G : Type*} [DecidableEq G]
    [AddCommGroup G] {N : ℕ} {κ : ℝ} {X : Finset G} {P : GAP G}
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N)) (hXP : X ⊆ P.toFinset)
    (hPdim : P.dim ≤ containerExponent κ)
    (hPcard : #P.toFinset ≤ Real.exp (containerExponent κ) * #X)
    (hN : Real.exp (zmodExponent κ) * #X ≤ N) :
    ∃ Q : GAP G, (Q + Q).Proper ∧ X ⊆ Q.toFinset ∧ Q.dim ≤ containerExponent κ ∧
      #Q.toFinset ≤ Real.exp (zmodExponent κ) * #X := by
  have hP : Real.exp (properizationExponent P.dim) * #P.toFinset ≤
      Real.exp (zmodExponent κ) * #X := by
    rw [zmodExponent, Real.exp_add, mul_assoc]
    gcongr
    exact properizationExponent_mono (Nat.cast_nonneg _) hPdim
  obtain ⟨Q, hQ, hPQ, hQdim, hQcard⟩ :=
    exists_twoProperGAP_toFinset_subset_dim_le_card_le_of_injOn_nsmul P hG (hP.trans hN)
  exact ⟨Q, hQ, hXP.trans hPQ, (Nat.cast_le.2 hQdim).trans hPdim, hQcard.trans hP⟩

/-- **Chang's theorem** in `ZMod q` for a prime `q`. Write `c` for `containerExponent κ`, `C` for
`zmodExponent κ` and `d` for `bohrGAPDim κ`. A set `X` with `#(X + X) ≤ κ * #X`, `256 * d ≤ #X`
and `exp C * #X ≤ q` is contained in a `2`-proper generalized arithmetic progression of dimension
at most `c` and of size at most `exp C * #X`. -/
theorem exists_twoProperGAP_zmod_of_small_sumset {q : ℕ} {κ : ℝ} (X : Finset (ZMod q))
    (hq : q.Prime) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X)
    (hXlower : 256 * (bohrGAPDim κ : ℝ) ≤ #X)
    (hXupper : Real.exp (zmodExponent κ) * #X ≤ q) :
    ∃ Q : GAP (ZMod q), (Q + Q).Proper ∧ X ⊆ Q.toFinset ∧ Q.dim ≤ containerExponent κ ∧
      #Q.toFinset ≤ Real.exp (zmodExponent κ) * #X := by
  obtain ⟨P, hXP, hPdim, hPcard⟩ := exists_gap_zmod_subset_dim_le_card_le X hq hκ hXX hXlower
  exact exists_twoProperGAP_subset_dim_le_card_le_of_subset_gap
    (fun _ ↦ GAP.injOn_nsmul_of_prime hq) hXP hPdim hPcard hXupper

end ChangFreimanRuzsa
end

/- Source module: ChangFreimanRuzsa.Int -/
section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/






/-!
# Chang's theorem for sets of integers

A finite set `X : Finset ℤ` with `#(X + X) ≤ κ * #X` lies in a `2`-proper generalized arithmetic
progression of dimension at most `containerExponent (2 * κ)` and of size at most `exp C * #X`,
where `C` is `intExponent κ`. This is Chang's form of Freiman's theorem, Proposition 1.3 of Green
and Tao, *Compressions, convex geometry and the Freiman–Bilu theorem*. The exponent
`intExponent κ` is bounded by a polynomial in `κ`.

A progression of `ZMod q` that contains the reduction of `X` modulo `q` need not come from a
progression of `ℤ` that contains `X`, because it may wrap around. So the statement for `ZMod q`
in `ChangFreimanRuzsa.ZMod` is not used. Only the first step of its proof is carried out modulo
a large prime `q`. It gives a proper progression inside `X + X - (X + X)` in the reduction of `X`
modulo `q`. The reduction is a Freiman isomorphism of order `8` on `X`, so
`exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso` carries this progression back to a
proper progression of `ℤ` inside `X + X - (X + X)`. The rest of the argument, the covering of `X`
by translates and the passage to a `2`-proper progression, takes place in `ℤ`. These steps are
stated for general groups in `ChangFreimanRuzsa.Covering.Container` and `ChangFreimanRuzsa.ZMod`.

A set too small for this argument is first replaced by its sum with a long arithmetic progression
`(range N).image (· • M)`.

## Main definitions

* `intExponent κ`: the exponent of the bound for the size of the progression, a polynomially
  bounded function of the doubling.

## Main statements

* `exists_proper_gap_int_subset_add_sub_add_card_le`: a set of integers with small doubling that
  is not too small has a large proper progression in `X + X - (X + X)`.
* `exists_gap_int_subset_dim_le_card_le`: a set of integers with small doubling that is not too
  small lies in a progression of bounded dimension and size.
* `exists_twoProperGAP_int_of_small_sumset`: Chang's theorem for sets of integers that are not too
  small.
* `exists_twoProperGAP_of_small_sumset`: Chang's theorem for sets of integers.
-/



open Finset
open scoped Pointwise

namespace ChangFreimanRuzsa

/-- The exponent of the bound for the size of the progression in Chang's theorem for sets of
integers. -/
 noncomputable def intExponent (κ : ℝ) : ℝ :=
  zmodExponent (2 * κ) + containerExponent (2 * κ) + 1

private lemma abs_le_sup_natAbs {X : Finset ℤ} {x : ℤ} (hx : x ∈ X) : |x| ≤ X.sup Int.natAbs := by
  rw [Int.abs_eq_natAbs]
  exact mod_cast le_sup hx

/-! ## Enlarging a small set -/

private lemma image_nsmul_range_add_subset (M : ℤ) (N : ℕ) :
    (range N).image (· • M) + (range N).image (· • M) ⊆ (range (2 * N)).image (· • M) := by
  intro z hz
  simp only [mem_add, mem_image, mem_range] at hz ⊢
  obtain ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩ := hz
  exact ⟨i + j, by grind, add_nsmul M i j⟩

private lemma card_add_add_image_nsmul_range_le (X : Finset ℤ) (M : ℤ) (N : ℕ) :
    #((X + X) + ((range N).image (· • M) + (range N).image (· • M))) ≤ #(X + X) * (2 * N) :=
  card_add_le.trans (Nat.mul_le_mul_left _ ((card_le_card (image_nsmul_range_add_subset M N)).trans
    (card_image_le.trans_eq (card_range _))))

/-- If `M` exceeds the diameter of `X`, then the sum of `X` and `(range N).image (· • M)` has
`#X * N` elements. -/
private lemma card_add_image_nsmul_range {X : Finset ℤ} {M : ℤ}
    (hM : ∀ x ∈ X, ∀ y ∈ X, |x - y| < M) (N : ℕ) : #(X + (range N).image (· • M)) = #X * N := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hM0 : M ≠ 0 := (by simpa using hM x₀ hx₀ x₀ hx₀ : 0 < M).ne'
  rw [card_add_iff.2 ?_, card_image_of_injective _ fun i j h ↦ by simpa [hM0] using h, card_range]
  rintro ⟨x, a⟩ ⟨hx, ha⟩ ⟨y, b⟩ ⟨hy, hb⟩ h
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  simp only [nsmul_eq_mul] at h
  obtain rfl : x = y :=
    sub_eq_zero.1 <| Int.eq_zero_of_abs_lt_dvd ⟨j - i, by linear_combination h⟩ (hM x hx y hy)
  simp_all

private lemma lt_mul_floor_add_one {E : ℝ} {n : ℕ} (hn : 0 < n) (hE : 1 ≤ E) :
    E < ((n * (⌊E / n⌋₊ + 1) : ℕ) : ℝ) ∧ ((n * (⌊E / n⌋₊ + 1) : ℕ) : ℝ) ≤ 2 * E * n := by
  push_cast
  constructor <;> nlinarith [Nat.lt_floor_add_one (E / n), (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n),
    Nat.floor_le (div_nonneg (by linarith) (by linarith) : 0 ≤ E / n),
    div_mul_cancel₀ E (by positivity : (n : ℝ) ≠ 0)]

/-- A nonempty set `X` with `#(X + X) ≤ κ * #X` lies in a set `X'` with
`#(X' + X') ≤ 2 * κ * #X'` and `E < #X' ≤ 2 * E * #X`, namely the sum of `X` and an arithmetic
progression whose common difference exceeds the diameter of `X`. -/
private lemma exists_large_superset_of_card_add_le {κ E : ℝ} {X : Finset ℤ} (hX : X.Nonempty)
    (hXX : #(X + X) ≤ κ * #X) (hE : 1 ≤ E) :
    ∃ X' : Finset ℤ, X ⊆ X' ∧ #(X' + X') ≤ 2 * κ * #X' ∧ E < #X' ∧ #X' ≤ 2 * E * #X := by
  set M : ℤ := (X - X).sup Int.natAbs + 1
  set N : ℕ := ⌊E / #X⌋₊ + 1
  have hcard : #(X + (range N).image (· • M)) = #X * N :=
    card_add_image_nsmul_range (fun x hx y hy ↦
      (abs_le_sup_natAbs (sub_mem_sub hx hy)).trans_lt (by grind)) N
  obtain ⟨hlt, hle⟩ := lt_mul_floor_add_one hX.card_pos hE
  refine ⟨X + (range N).image (· • M), subset_add_left X (mem_image.2 ⟨0, by simp [N], by simp⟩),
    ?_, by rwa [hcard], by rwa [hcard]⟩
  rw [add_add_add_comm]
  calc (#((X + X) + ((range N).image (· • M) + (range N).image (· • M))) : ℝ)
    _ ≤ ((#(X + X) * (2 * N) : ℕ) : ℝ) := mod_cast card_add_add_image_nsmul_range_le X M N
    _ ≤ κ * #X * (2 * N) := by push_cast; gcongr
    _ = 2 * κ * #(X + (range N).image (· • M)) := by rw [hcard]; push_cast; ring

/-! ## Reduction modulo a large prime -/

private lemma abs_sum_le_card_nsmul {X : Finset ℤ} {s : Multiset ℤ} (hs : ∀ x ∈ s, x ∈ X) :
    |s.sum| ≤ Multiset.card s • ((X.sup Int.natAbs : ℕ) : ℤ) := by
  refine Multiset.abs_sum_le_sum_abs.trans ?_
  simpa using (s.map abs).sum_le_card_nsmul _
    (by simpa using fun x hx ↦ abs_le_sup_natAbs (hs x hx))

private lemma intCast_inj_of_abs_sub_lt {q : ℕ} {a b : ℤ} (h : |b - a| < q) :
    (a : ZMod q) = b ↔ a = b :=
  ⟨fun hab ↦ (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 hab) h)).symm, fun hab ↦ by rw [hab]⟩

/-- Reduction modulo `q` is a Freiman isomorphism of order `8` on a set of integers of absolute
value less than `q / 16`. -/
private lemma isAddFreimanIso_intCast {q : ℕ} {X : Finset ℤ} (hq : 16 * X.sup Int.natAbs < q) :
    IsAddFreimanIso 8 (X : Set ℤ) (X.image (Int.cast : ℤ → ZMod q) : Set (ZMod q)) Int.cast where
  bijOn := by
    rw [coe_image]
    refine Set.InjOn.bijOn_image ?_
    intro x hx y hy h
    refine (intCast_inj_of_abs_sub_lt ?_).1 h
    linarith [abs_sub y x, abs_le_sup_natAbs hx, abs_le_sup_natAbs hy,
      (by exact_mod_cast hq : 16 * ((X.sup Int.natAbs : ℕ) : ℤ) < q), abs_nonneg x]
  map_sum_eq_map_sum s t hs ht hs' ht' := by
    rw [← Int.cast_multiset_sum, ← Int.cast_multiset_sum]
    refine intCast_inj_of_abs_sub_lt ?_
    linarith [abs_sub t.sum s.sum, (by exact_mod_cast hq : 16 * ((X.sup Int.natAbs : ℕ) : ℤ) < q),
      (by simpa [hs'] using abs_sum_le_card_nsmul (X := X) fun x hx ↦ mem_coe.1 (hs hx) :
        |s.sum| ≤ 8 * X.sup Int.natAbs),
      (by simpa [ht'] using abs_sum_le_card_nsmul (X := X) fun x hx ↦ mem_coe.1 (ht hx) :
        |t.sum| ≤ 8 * X.sup Int.natAbs)]

private lemma card_image_intCast_add_le (q : ℕ) (X : Finset ℤ) :
    #(X.image (Int.cast : ℤ → ZMod q) + X.image (Int.cast : ℤ → ZMod q)) ≤ #(X + X) := by
  have h := image_add (Int.castAddHom (ZMod q)) (s := X) (t := X)
  simp only [Int.coe_castAddHom] at h
  rw [← h]
  exact card_image_le

/-! ## The progression inside `2X - 2X` -/

/-- Let `d` be `bohrGAPDim κ`. A finite set `X : Finset ℤ` with `#(X + X) ≤ κ * #X` and
`256 * d ≤ #X` has a subset `X₁` with `#X ≤ 8 * #X₁` and a proper progression `Q₁` in
`X + X - (X + X)` of dimension at most `d` with `#X ≤ 8 * bohrLoss d * #Q₁.toFinset`.

The progression is the one that `exists_proper_gap_zmod_subset_add_sub_add_card_le` gives for the
reduction of `X` modulo a large prime, carried back to `ℤ` by
`exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso`. -/
lemma exists_proper_gap_int_subset_add_sub_add_card_le {κ : ℝ} (X : Finset ℤ)
    (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) (hXlower : 256 * (bohrGAPDim κ : ℝ) ≤ #X) :
    ∃ (X₁ : Finset ℤ) (Q₁ : GAP ℤ), X₁ ⊆ X ∧ #X ≤ 8 * #X₁ ∧ Q₁.Proper ∧
      (Q₁.dim : ℝ) ≤ bohrGAPDim κ ∧ Q₁.toFinset ⊆ (X + X) - (X + X) ∧
      #X ≤ 8 * bohrLoss (bohrGAPDim κ) * #Q₁.toFinset := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (16 * X.sup Int.natAbs + 1)
  have hiso := isAddFreimanIso_intCast (q := q) (X := X) (by grind)
  have hcard : #(X.image (Int.cast : ℤ → ZMod q)) = #X := card_image_of_injOn hiso.bijOn.injOn
  obtain ⟨Y₁, Q, hY₁, hY₁card, hQ, hQdim, hQsub, hQcard⟩ :=
    exists_proper_gap_zmod_subset_add_sub_add_card_le (X.image (Int.cast : ℤ → ZMod q)) hprime
      hκ ((Nat.cast_le.2 (card_image_intCast_add_le q X)).trans (hcard ▸ hXX)) (by rwa [hcard])
  obtain ⟨Q₁, hQ₁, hQ₁dim, hQ₁card, hQ₁sub⟩ :=
    exists_proper_gap_subset_add_sub_add_of_isAddFreimanIso hiso hQ hQsub
  obtain ⟨X₁, hX₁, rfl⟩ := subset_image_iff.1 hY₁
  rw [hcard] at hY₁card hQcard
  exact ⟨X₁, Q₁, hX₁, hY₁card.trans (Nat.mul_le_mul_left 8 card_image_le), hQ₁,
    (Nat.cast_le.2 hQ₁dim).trans hQdim, hQ₁sub, by rwa [hQ₁card]⟩

/-- Let `c` be `containerExponent κ` and `d` be `bohrGAPDim κ`. A finite set `X : Finset ℤ` with
`#(X + X) ≤ κ * #X` and `256 * d ≤ #X` lies in a generalized arithmetic progression of dimension
at most `c` and of size at most `exp c * #X`. -/
lemma exists_gap_int_subset_dim_le_card_le {κ : ℝ} (X : Finset ℤ) (hκ : 2 ≤ κ)
    (hXX : #(X + X) ≤ κ * #X) (hXlower : 256 * (bohrGAPDim κ : ℝ) ≤ #X) :
    ∃ P : GAP ℤ, X ⊆ P.toFinset ∧ P.dim ≤ containerExponent κ ∧
      #P.toFinset ≤ Real.exp (containerExponent κ) * #X := by
  obtain ⟨X₁, Q₁, hX₁X, hX₁card, hQ₁, hQ₁dim, hQ₁sub, hQ₁card⟩ :=
    exists_proper_gap_int_subset_add_sub_add_card_le X hκ hXX hXlower
  exact exists_gap_subset_dim_le_card_le_of_subset_add_sub_add
    (nonempty_of_mul_bohrGAPDim_le hXlower) hκ hXX hX₁X hX₁card hQ₁ hQ₁dim hQ₁sub hQ₁card

/-! ## Chang's theorem -/

/-- **Chang's theorem** for sets of integers that are not too small. Write `c` for
`containerExponent κ`, `C` for `zmodExponent κ` and `d` for `bohrGAPDim κ`. A finite set
`X : Finset ℤ` with `#(X + X) ≤ κ * #X` and `256 * d ≤ #X` is contained in a `2`-proper
generalized arithmetic progression of dimension at most `c` and of size at most `exp C * #X`. -/
theorem exists_twoProperGAP_int_of_small_sumset {κ : ℝ} (X : Finset ℤ) (hκ : 2 ≤ κ)
    (hXX : #(X + X) ≤ κ * #X) (hXlower : 256 * (bohrGAPDim κ : ℝ) ≤ #X) :
    ∃ Q : GAP ℤ, (Q + Q).Proper ∧ X ⊆ Q.toFinset ∧ Q.dim ≤ containerExponent κ ∧
      #Q.toFinset ≤ Real.exp (zmodExponent κ) * #X := by
  obtain ⟨P, hXP, hPdim, hPcard⟩ := exists_gap_int_subset_dim_le_card_le X hκ hXX hXlower
  exact exists_twoProperGAP_subset_dim_le_card_le_of_subset_gap
    (fun _ ↦ GAP.injOn_nsmul_of_isAddTorsionFree _) hXP hPdim hPcard (Nat.le_ceil _)

private lemma exp_mul_le_exp_add_add_one_mul {z c x y : ℝ} (hx : 0 ≤ x)
    (hyx : y ≤ 2 * Real.exp c * x) : Real.exp z * y ≤ Real.exp (z + c + 1) * x := by
  rw [Real.exp_add, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hyx (Real.exp_nonneg z)).trans ?_
  nlinarith [Real.add_one_le_exp (1 : ℝ),
    mul_nonneg (mul_nonneg (Real.exp_nonneg z) (Real.exp_nonneg c)) hx]

/-- **Chang's theorem** for sets of integers. A finite nonempty set `X : Finset ℤ` with
`#(X + X) ≤ κ * #X` is contained in a `2`-proper generalized arithmetic progression of dimension
at most `containerExponent (2 * κ)` and of size at most `exp C * #X`, where `C` is
`intExponent κ`. -/
theorem exists_twoProperGAP_of_small_sumset {κ : ℝ} (X : Finset ℤ) (hX : X.Nonempty)
    (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) :
    ∃ P : GAP ℤ, (P + P).Proper ∧ X ⊆ P.toFinset ∧ P.dim ≤ containerExponent (2 * κ) ∧
      #P.toFinset ≤ Real.exp (intExponent κ) * #X := by
  have hκ' : (2 : ℝ) ≤ 2 * κ := by linarith
  obtain ⟨X', hXX', hX'X', hX'lower, hX'upper⟩ :=
    exists_large_superset_of_card_add_le hX hXX (Real.one_le_exp (containerExponent_pos hκ').le)
  obtain ⟨P, hP, hX'P, hdim, hcard⟩ :=
    exists_twoProperGAP_int_of_small_sumset X' hκ' hX'X' (mul_bohrGAPDim_le_of_exp_lt hκ' hX'lower)
  exact ⟨P, hP, hXX'.trans hX'P, hdim,
    hcard.trans (exp_mul_le_exp_add_add_one_mul (Nat.cast_nonneg _) hX'upper)⟩

end ChangFreimanRuzsa
end

#print axioms ChangFreimanRuzsa.exists_twoProperGAP_of_small_sumset


set_option autoImplicit false

open scoped Pointwise

namespace AlmostLinSubsetSum.Main

/-- Before a generating set fills a finite group, Kneser's inequality gives
an increase of at least half of that set's cardinality at every addition. -/
private theorem card_add_growth_of_generating {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (h0 : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set G) = ⊤)
    (hB : B.Nonempty) (hnot : B + A ≠ Finset.univ) :
    2 * B.card + A.card ≤ 2 * (B + A).card := by
  let H := (B + A).addStab
  let K := AddAction.stabilizer G (↑(B + A) : Set G)
  have hsum : (B + A).Nonempty := hB.add ⟨0, h0⟩
  have hH : (H : Set G) = (K : Set G) := Finset.coe_addStab hsum
  have hmem {x : G} : x ∈ H ↔ x ∈ K := by
    change x ∈ (H : Set G) ↔ x ∈ (K : Set G)
    rw [hH]
  have hH0 : 0 ∈ H := hmem.mpr K.zero_mem
  have hne : ∃ a ∈ A, a ∉ H := by
    by_contra! hs
    have hsub : (A : Set G) ⊆ (K : Set G) := fun _ ha => hmem.mp (hs _ ha)
    have hle : AddSubgroup.closure (A : Set G) ≤ K := (AddSubgroup.closure_le K).mpr hsub
    have htop : K = ⊤ := top_unique (by simpa only [hgen] using hle)
    apply hnot
    ext x
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨y, hy⟩ := hsum
    have hx : x - y ∈ H := hmem.mpr (by rw [htop]; trivial)
    rw [← Finset.addStab_add (B + A)]
    exact Finset.mem_add.mpr ⟨x - y, hx, y, hy, sub_add_cancel _ _⟩
  obtain ⟨a, ha, haH⟩ := hne
  let H' := H.image (fun x => a + x)
  have hdis : Disjoint H H' := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx'
    have hxy := K.sub_mem (hmem.mp hx) (hmem.mp hy)
    rw [← he, add_sub_cancel_right] at hxy
    exact haH (hmem.mpr hxy)
  have hsubH : H ∪ H' ⊆ A + H := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_add.mpr ⟨0, h0, x, hx, zero_add _⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_add.mpr ⟨a, ha, y, hy, rfl⟩
  have hbig : 2 * H.card ≤ (A + H).card := by
    have hH' : H'.card = H.card := Finset.card_image_of_injective _ (add_right_injective a)
    have hcard := Finset.card_le_card hsubH
    rw [Finset.card_union_of_disjoint hdis, hH'] at hcard
    omega
  have hBH : B.card ≤ (B + H).card := Finset.card_le_card (Finset.subset_add_left _ hH0)
  have hAH : A.card ≤ (A + H).card := Finset.card_le_card (Finset.subset_add_left _ hH0)
  have hkn : (B + H).card + (A + H).card ≤ (B + A).card + H.card := Finset.add_kneser B A
  omega

/-- A dense generating subset fills a finite abelian group in a number of
summands bounded by twice the reciprocal of its density. -/
theorem nsmul_eq_univ_of_generation_density {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (h0 : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set G) = ⊤)
    {n : ℕ} (hn : 2 * Fintype.card G < n * A.card) : n • A = Finset.univ := by
  have hz (j : ℕ) : 0 ∈ j • A := by
    induction j with
    | zero => exact Finset.mem_singleton_self 0
    | succ j ih => rw [succ_nsmul]; simpa using Finset.add_mem_add ih h0
  have hs (j : ℕ) : j • A ⊆ (j + 1) • A := by
    rw [succ_nsmul]; exact Finset.subset_add_left _ h0
  have hbound (j : ℕ) (hj : j • A ≠ Finset.univ) : j * A.card ≤ 2 * (j • A).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j • A ≠ Finset.univ := by
        intro he
        apply hj
        apply Finset.eq_univ_iff_forall.mpr
        intro x
        have hsubset := hs j
        rw [he] at hsubset
        exact hsubset (Finset.mem_univ x)
      have hstep := card_add_growth_of_generating h0 hgen ⟨0, hz j⟩
        (show j • A + A ≠ Finset.univ by rwa [← succ_nsmul])
      rw [← succ_nsmul] at hstep
      have hprev := ih hj'
      rw [Nat.succ_mul]
      omega
  by_contra! hnot
  have ht : (n • A).card ≤ Fintype.card G := Finset.card_le_univ _
  exact hn.not_ge ((hbound n hnot).trans (Nat.mul_le_mul_left 2 ht))

end AlmostLinSubsetSum.Main


set_option autoImplicit false

namespace AlmostLinSubsetSum.Main

/--
Conlon–Fox–Pham, Corollary 2.24 with its uniform dimension bound from Lemma 2.22,
for integer growth exponent at least two. The statement uses centered coefficient
boxes as obtained in Lemma 2.22 and retains the lower threshold on the interval size.
-/
def LongSumsetsOnHalfOpenIntervals : Prop :=
  ∀ β : ℕ, 2 ≤ β →
    ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) (X : Set ℤ), n₀ ≤ n → X ⊆ Set.Ico (0 : ℤ) n → (0 : ℤ) ∈ X →
        ∀ s : ℕ, 0 < s → s ≤ n → n ≤ s ^ β →
          ∃ P : GAP, P.IsCentered ∧ P.rank ≤ r ∧ X ⊆ P.carrier ∧
            P.IsDilateProper (c * s) ∧
            ∃ z : ℤ, intTranslate z (P.dilateSet (c * s)) ⊆ kFold s X

private lemma bound_add_one (α : ℝ) (hα : 0 < α) :
    ∃ β : ℕ, 2 ≤ β ∧ ∀ L s : ℕ, 2 ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
      L + 1 ≤ s ^ β := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / α)
  have hmα : 1 < (m : ℝ) * α := (div_lt_iff₀ hα).mp hm
  have hm0R : (0 : ℝ) < m := by
    have := div_pos (show (0 : ℝ) < 1 by norm_num) hα
    exact this.trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm0R
  use m + 1, (by omega)
  intro L s hs hpow
  have hL : L ≤ s ^ m := by
    by_cases hzero : L = 0
    · simp [hzero]
    have hLone : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hzero)
    have h₁ : (L : ℝ) ^ (1 : ℝ) ≤ (L : ℝ) ^ (α * (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hLone (by simpa [mul_comm] using hmα.le)
    have h₂ : ((L : ℝ) ^ α) ^ m ≤ (s : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) hpow m
    have h₃ : (L : ℝ) ≤ (s : ℝ) ^ m := by
      rw [Real.rpow_one, Real.rpow_mul (by positivity), Real.rpow_natCast] at h₁
      exact h₁.trans h₂
    exact_mod_cast h₃
  have hsm : 1 ≤ s ^ m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  calc
    L + 1 ≤ s ^ m + s ^ m := Nat.add_le_add hL hsm
    _ = s ^ m * 2 := by omega
    _ ≤ s ^ (m + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ hs

theorem theorem_9_A_from_conlon_fox_pham (hCFP : LongSumsetsOnHalfOpenIntervals) :
    ∀ α : ℝ, 0 < α →
    ∃ rα : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ s₀ : ℕ,
    ∀ (L : ℕ) (X : Set ℤ), X ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ X →
    ∀ s : ℕ, s₀ ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
      ∃ P : GAP, P.IsCentered ∧ P.rank ≤ rα ∧ X ⊆ P.carrier ∧
        P.IsDilateProper (c' * s) ∧
        ∃ z : ℤ, intTranslate z (P.dilateSet (c' * s)) ⊆ kFold s X := by
  intro α hα
  obtain ⟨β, hβ, hLbound⟩ := bound_add_one α hα
  obtain ⟨r, c, hc, n₀, hg⟩ := hCFP β hβ
  refine ⟨r, c, hc, max n₀ 2, ?_⟩
  intro L X hX hzero s hs hpow
  let n := max s (L + 1)
  have hn₀ : n₀ ≤ n := ((le_max_left _ _).trans hs).trans (le_max_left _ _)
  have hs₂ : 2 ≤ s := (le_max_right _ _).trans hs
  have hsn : s ≤ n := le_max_left _ _
  have hn : n ≤ s ^ β := max_le (by
    have hs₁ : 1 ≤ s := by omega
    simpa using (pow_le_pow_right₀ hs₁ (show 1 ≤ β by omega))) (hLbound L s hs₂ hpow)
  apply hg n X hn₀ _ hzero s (by omega) hsn hn
  intro x hx
  obtain ⟨hl, hh⟩ := hX hx
  have hsuc : (L + 1 : ℕ) ≤ n := le_max_right _ _
  have hsuc' : (L : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hsuc
  exact ⟨hl, by omega⟩


open scoped Pointwise BigOperators

private lemma fold_zero {G : Type*} [AddCommMonoid G] (A : Set G) :
    kFold 0 A = 0 := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    simp
  · intro hx
    have h : x = 0 := by simpa using hx
    subst x
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩

private lemma fold_succ {G : Type*} [AddCommMonoid G] (t : ℕ) (A : Set G) :
    kFold (t + 1) A = A + kFold t A := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, ∑ i : Fin t, f i.succ,
      ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩, (Fin.sum_univ_succ f).symm⟩
  · rintro ⟨a, ha, _, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨Fin.cons a f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hf j
    · simp [Fin.sum_univ_succ]

private lemma fold_add {G : Type*} [AddCommMonoid G] (p q : ℕ) (A : Set G) :
    kFold (p + q) A = kFold p A + kFold q A := by
  induction p with
  | zero => simp [fold_zero]
  | succ p ih =>
    rw [Nat.succ_add, fold_succ, ih, fold_succ, add_assoc]

private lemma fold_mul {G : Type*} [AddCommMonoid G] (p q : ℕ) (A : Set G) :
    kFold (p * q) A = kFold p (kFold q A) := by
  induction p with
  | zero => simp [fold_zero]
  | succ p ih =>
    rw [Nat.succ_mul, fold_add, ih, fold_succ, add_comm]

private lemma fold_mono {G : Type*} [AddCommMonoid G] {p : ℕ} {A B : Set G}
    (h : A ⊆ B) : kFold p A ⊆ kFold p B := by
  rintro x ⟨f, hf, rfl⟩
  exact ⟨f, fun i => h (hf i), rfl⟩

private lemma fold_mono_count {G : Type*} [AddCommMonoid G] {p q : ℕ} {A : Set G}
    (h0 : 0 ∈ A) (hpq : p ≤ q) : kFold p A ⊆ kFold q A := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hzero : (0 : G) ∈ kFold r A := ⟨fun _ => 0, fun _ => h0, by simp⟩
  rw [fold_add]
  intro x hx
  exact ⟨x, hx, 0, hzero, by simp⟩

private lemma translate_fold {m : ℕ} {z : ℤ} {A : Set ℤ} :
    intTranslate ((m : ℤ) * z) (kFold m A) ⊆ kFold m (intTranslate z A) := by
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨fun i => z + f i, fun i => ⟨f i, hf i, rfl⟩, ?_⟩
  simp [Finset.sum_add_distrib]

private lemma box_coord {P : GAP} {u : ℝ} (hu : 0 < u) {x : Fin P.rank → ℤ} :
    x ∈ P.dilatedPoints u ↔ ∀ j,
      u * P.lo j ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ u * P.hi j := by
  change (∃ y ∈ P.coeffBox, u • y = toReal x) ↔ _
  constructor
  · rintro ⟨y, hy, hxy⟩ j
    have heq : u * y j = (x j : ℝ) := congrFun hxy j
    obtain ⟨hl, hr⟩ := hy j
    rw [← heq]
    exact ⟨mul_le_mul_of_nonneg_left hl hu.le, mul_le_mul_of_nonneg_left hr hu.le⟩
  · intro h
    refine ⟨fun j => (x j : ℝ) / u, ?_, ?_⟩
    · intro j
      exact ⟨(le_div_iff₀ hu).2 (by simpa [mul_comm] using (h j).1),
        (div_le_iff₀ hu).2 (by simpa [mul_comm] using (h j).2)⟩
    · funext j
      change u * ((x j : ℝ) / u) = (x j : ℝ)
      field_simp

private lemma dilatedPoints_mono {P : GAP} (hP : P.IsCentered) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) :
    P.dilatedPoints u ⊆ P.dilatedPoints v := by
  have hv := hu.trans_le huv
  intro x hx
  rw [box_coord hv]
  intro j
  obtain ⟨hl, hh⟩ := (box_coord hu).mp hx j
  exact ⟨(mul_le_mul_of_nonpos_right huv (hP.2 j).1).trans hl,
    hh.trans (mul_le_mul_of_nonneg_right huv (hP.2 j).2)⟩

private lemma integerBox_decompose {ι : Type*} {lo hi : ι → ℤ}
    (hbox : ∀ j, lo j ≤ hi j) (m : ℕ) (x : ι → ℤ)
    (hx : ∀ j, (m : ℤ) * lo j ≤ x j ∧ x j ≤ (m : ℤ) * hi j) :
    x ∈ kFold m {y : ι → ℤ | ∀ j, lo j ≤ y j ∧ y j ≤ hi j} := by
  induction m generalizing x with
  | zero =>
    rw [fold_zero]
    have hz : x = 0 := by
      funext j
      have hj := hx j
      simpa using (show x j = 0 by simp at hj; omega)
    simp [hz]
  | succ m ih =>
    let y : ι → ℤ := fun j => max (lo j) (x j - (m : ℤ) * hi j)
    have hy : ∀ j, lo j ≤ y j ∧ y j ≤ hi j := by
      intro j
      refine ⟨le_max_left _ _, max_le (hbox j) ?_⟩
      have hj := (hx j).2
      push_cast at hj
      rw [add_mul, one_mul] at hj
      omega
    have hz : ∀ j, (m : ℤ) * lo j ≤ (x - y) j ∧ (x - y) j ≤ (m : ℤ) * hi j := by
      intro j
      change (m : ℤ) * lo j ≤ x j - y j ∧ x j - y j ≤ (m : ℤ) * hi j
      have hl := (hx j).1
      push_cast at hl
      rw [add_mul, one_mul] at hl
      have hmul := mul_le_mul_of_nonneg_left (hbox j) (by positivity : (0 : ℤ) ≤ m)
      have hmax : y j ≤ x j - (m : ℤ) * lo j := max_le (by omega) (by omega)
      have hmin : x j - (m : ℤ) * hi j ≤ y j := le_max_right _ _
      omega
    rw [fold_succ]
    refine ⟨y, hy, x - y, ih (x - y) hz, ?_⟩
    change y + (x - y) = x
    rw [add_comm, sub_add_cancel]

private lemma dilateSet_subset_fold {Q : GAP} (hQ : Q.IsCentered)
    {lo hi : Fin Q.rank → ℤ} (hl : ∀ j, Q.lo j = (lo j : ℝ))
    (hh : ∀ j, Q.hi j = (hi j : ℝ)) {m : ℕ} (hm : 0 < m) :
    Q.dilateSet m ⊆ kFold m Q.carrier := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbox : ∀ j, lo j ≤ hi j := by
    intro j
    have hj : (lo j : ℝ) ≤ (hi j : ℝ) := by
      rw [← hl j, ← hh j]
      exact (hQ.2 j).1.trans (hQ.2 j).2
    exact_mod_cast hj
  have hxd : ∀ j, (m : ℤ) * lo j ≤ x j ∧ x j ≤ (m : ℤ) * hi j := by
    intro j
    have hj := (box_coord hmR).mp hx j
    rw [hl j, hh j] at hj
    exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  obtain ⟨f, hf, rfl⟩ := integerBox_decompose hbox m x hxd
  refine ⟨fun i => Q.ρ (f i), ?_, (map_sum Q.ρ _ _).symm⟩
  intro i
  refine ⟨f i, (box_coord (by norm_num : (0 : ℝ) < 1)).2 ?_, by simp [hQ.1]⟩
  intro j
  rw [one_mul, one_mul, hl j, hh j]
  exact ⟨by exact_mod_cast (hf i j).1, by exact_mod_cast (hf i j).2⟩


/-- The centered, integral-coefficient witnesses supplied by CFP Lemma 2.22.
Here the dyadic length is named k. Only the properties needed for Corollary 2.24
are recorded, so the implication does not depend on how the scale was found. -/
def LongSumsetsFromShortBlocks : Prop :=
  ∀ β : ℕ, 2 ≤ β →
    ∃ r C D n₀ : ℕ, 0 < C ∧ 0 < D ∧
      ∀ (n : ℕ) (X : Set ℤ), n₀ ≤ n → X ⊆ Set.Ico (0 : ℤ) n → (0 : ℤ) ∈ X →
        ∀ s : ℕ, 0 < s → s ≤ n → n ≤ s ^ β →
          ∃ (Q : GAP) (k : ℕ), Q.IsCentered ∧ Q.rank ≤ r ∧ 0 < k ∧ 2 * (C * k) ≤ s ∧
            (∃ lo hi : Fin Q.rank → ℤ, ∀ j, Q.lo j = (lo j : ℝ) ∧ Q.hi j = (hi j : ℝ)) ∧
            X ⊆ Q.dilateSet (1 / (k : ℝ)) ∧ Q.IsDilateProper ((s : ℝ) / (D * (k : ℝ))) ∧
            ∃ z : ℤ, intTranslate z Q.carrier ⊆ kFold (C * k) X

theorem cfpCorollary24_from_shortBlocks (hblocks : LongSumsetsFromShortBlocks) :
    LongSumsetsOnHalfOpenIntervals := by
  intro β hβ
  obtain ⟨r, C, D, n₀, hC, hD, h⟩ := hblocks β hβ
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  let c : ℝ := min (1 / (2 * (C : ℝ))) (1 / (D : ℝ))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨r, c, hc, n₀, ?_⟩
  intro n X hn₀ hX hzero s hs hsn hn
  obtain ⟨Q, k, hQ, hr, hk, hsize, ⟨lo, hi, hends⟩, hcover, hproper, z, hz⟩ :=
    h n X hn₀ hX hzero s hs hsn hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  let P : GAP := {Q with lo := fun j => Q.lo j / (k : ℝ), hi := fun j => Q.hi j / (k : ℝ)}
  have hP : P.IsCentered := by
    exact ⟨hQ.1, fun j => ⟨div_nonpos_of_nonpos_of_nonneg (hQ.2 j).1 hkR.le,
      div_nonneg (hQ.2 j).2 hkR.le⟩⟩
  have hdilate {u : ℝ} (hu : 0 < u) : P.dilatedPoints u = Q.dilatedPoints (u / (k : ℝ)) := by
    ext x
    rw [box_coord hu, box_coord (div_pos hu hkR)]
    simp [P, div_eq_mul_inv, mul_assoc, mul_comm]
  have hPcarrier : P.carrier = Q.dilateSet (1 / (k : ℝ)) := by
    unfold GAP.carrier GAP.dilateSet
    rw [hdilate one_pos]
    simp [P, hQ.1]
  have hsmallPos : 0 < c * (s : ℝ) / (k : ℝ) := by positivity
  have hscale : c * (s : ℝ) / (k : ℝ) ≤ (s : ℝ) / ((D : ℝ) * k) := by
    calc
      _ ≤ (1 / (D : ℝ)) * (s : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (min_le_right (1 / (2 * (C : ℝ))) _) hsR.le) hkR.le
      _ = _ := by field_simp
  refine ⟨P, hP, hr, by simpa only [hPcarrier] using hcover, ?_, ?_⟩
  · rw [GAP.IsDilateProper, hdilate (mul_pos hc hsR)]
    exact hproper.mono (dilatedPoints_mono hQ hsmallPos hscale)
  · let m := s / (C * k)
    have hCk : 0 < C * k := Nat.mul_pos hC hk
    have hm : 0 < m := Nat.div_pos (by omega) hCk
    have hmul₁ : m * (C * k) ≤ s := Nat.div_mul_le_self s _
    have hmul₂ : s ≤ 2 * (m * (C * k)) := by
      have hrem := Nat.mod_lt s hCk
      have hid := Nat.mod_add_div s (C * k)
      have hm' : 1 ≤ m := hm
      have hprod : (C * k) ≤ m * (C * k) := by simpa using Nat.mul_le_mul_right (C * k) hm'
      change s % (C * k) + (C * k) * m = s at hid
      rw [mul_comm (C * k) m] at hid
      omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hmul₂R : (s : ℝ) ≤ 2 * (m * ((C : ℝ) * k)) := by exact_mod_cast hmul₂
    have hscaled : c * (s : ℝ) / (k : ℝ) ≤ (m : ℝ) := by
      calc
        _ ≤ (1 / (2 * (C : ℝ))) * (s : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (min_le_left (1 / (2 * (C : ℝ))) (1 / (D : ℝ))) hsR.le) hkR.le
        _ = (s : ℝ) / (2 * ((C : ℝ) * k)) := by field_simp
        _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hPsub : P.dilateSet (c * s) ⊆ Q.dilateSet m := by
      unfold GAP.dilateSet
      rw [hdilate (mul_pos hc hsR)]
      exact Set.image_mono (dilatedPoints_mono hQ hsmallPos hscaled)
    have hQsub : Q.dilateSet m ⊆ kFold m Q.carrier :=
      dilateSet_subset_fold hQ (fun j => (hends j).1) (fun j => (hends j).2) hm
    refine ⟨(m : ℤ) * z, ?_⟩
    calc
      _ ⊆ intTranslate ((m : ℤ) * z) (kFold m Q.carrier) :=
        Set.image_mono (hPsub.trans hQsub)
      _ ⊆ kFold m (intTranslate z Q.carrier) := translate_fold
      _ ⊆ kFold m (kFold (C * k) X) := fold_mono hz
      _ = kFold (m * (C * k)) X := (fold_mul m (C * k) X).symm
      _ ⊆ kFold s X := fold_mono_count hzero hmul₁

/-- The official statement is a consequence of the short-block witnesses. -/
theorem theorem_9_A_from_shortBlocks (hblocks : LongSumsetsFromShortBlocks) :
    ∀ α : ℝ, 0 < α →
    ∃ rα : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ s₀ : ℕ,
    ∀ (L : ℕ) (X : Set ℤ), X ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ X →
    ∀ s : ℕ, s₀ ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
      ∃ P : GAP, P.IsCentered ∧ P.rank ≤ rα ∧ X ⊆ P.carrier ∧
        P.IsDilateProper (c' * s) ∧
        ∃ z : ℤ, intTranslate z (P.dilateSet (c' * s)) ⊆ kFold s X :=
  theorem_9_A_from_conlon_fox_pham (cfpCorollary24_from_shortBlocks hblocks)


private lemma kFold_sits_in_interval {n t : ℕ} {X : Set ℤ}
    (hX : X ⊆ Set.Ico (0 : ℤ) n) :
    kFold t X ⊆ Set.Icc (0 : ℤ) ((t : ℤ) * n) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨Finset.sum_nonneg (fun i _ => (hX (hf i)).1), ?_⟩
  calc
    ∑ i, f i ≤ ∑ _i : Fin t, (n : ℤ) :=
      Finset.sum_le_sum fun i _ => (hX (hf i)).2.le
    _ = (t : ℤ) * n := by simp

private lemma kFold_interval_card_bound {n t : ℕ} {X : Set ℤ}
    (hX : X ⊆ Set.Ico (0 : ℤ) n) : (kFold t X).ncard ≤ t * n + 1 := by
  calc
    _ ≤ (Set.Icc (0 : ℤ) ((t : ℤ) * n)).ncard :=
      Set.ncard_le_ncard (kFold_sits_in_interval hX) (Set.finite_Icc _ _)
    _ = _ := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc, sub_zero]
      exact Int.toNat_natCast (t * n + 1)

/-- A dyadic sumset of bounded doubling exists above scale 2^T and below
s / 2^B. This is the slow-growth selection preceding CFP Lemma 2.22. -/
theorem exists_dyadic_slow_growth (β B T : ℕ) :
    ∃ s₀ : ℕ, ∀ (n s : ℕ) (X : Set ℤ), s₀ ≤ s → s ≤ n → n ≤ s ^ β →
      X ⊆ Set.Ico (0 : ℤ) n → (0 : ℤ) ∈ X →
      ∃ y : ℕ, T ≤ y ∧ 2 ^ B * 2 ^ (y + 1) ≤ s ∧
        (kFold (2 ^ (y + 1)) X).ncard ≤ 2 ^ (β + 2) * (kFold (2 ^ y) X).ncard := by
  let M := T + 2 + (B + T + 1) * β
  refine ⟨2 ^ (B + T + M), ?_⟩
  intro n s X hs hsn hn hX hzero
  let m := Nat.log 2 s - (B + T)
  have hspos : 0 < s := (pow_pos Nat.zero_lt_two _).trans_le hs
  have hnpos := hspos.trans_le hsn
  have hlog := Nat.le_log_of_pow_le Nat.one_lt_two hs
  have hm : M ≤ m := by
    dsimp [m]
    omega
  have hmLog : B + T + m = Nat.log 2 s := by
    dsimp [m]
    omega
  have hsUpper : s < 2 ^ (B + T + m + 1) := by
    rw [hmLog]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two s
  let f : ℕ → ℕ := fun j => (kFold (2 ^ (T + j)) X).ncard
  have hf₀ : 1 ≤ f 0 := by
    apply (Set.ncard_pos ((Set.finite_Icc (0 : ℤ) _).subset (kFold_sits_in_interval hX))).mpr
    exact ⟨0, fun _ => 0, fun _ => hzero, by simp⟩
  by_contra hno
  push Not at hno
  have hnext : ∀ j < m, 2 ^ (β + 2) * f j ≤ f (j + 1) := by
    intro j hj
    have hle : 2 ^ B * 2 ^ (T + j + 1) ≤ s := by
      rw [← pow_add]
      apply Nat.pow_le_of_le_log hspos.ne'
      omega
    have hstep := hno (T + j) (Nat.le_add_right T j) hle
    exact hstep.le
  have hmin : ∀ j ≤ m, 2 ^ (j * (β + 2)) ≤ f j := by
    intro j
    induction j with
    | zero => simpa using hf₀
    | succ j ih =>
      intro hj
      have hj' : j < m := by omega
      calc
        _ = 2 ^ (β + 2) * 2 ^ (j * (β + 2)) := by rw [Nat.succ_mul, pow_add, mul_comm]
        _ ≤ 2 ^ (β + 2) * f j := Nat.mul_le_mul_left _ (ih hj'.le)
        _ ≤ _ := hnext j hj'
  have hnBound : n ≤ 2 ^ ((B + T + m + 1) * β) := by
    rw [pow_mul]
    exact hn.trans (Nat.pow_le_pow_left hsUpper.le _)
  have hmax : f m ≤ 2 ^ (T + m + 1 + (B + T + m + 1) * β) := by
    calc
      _ ≤ 2 ^ (T + m) * n + 1 := kFold_interval_card_bound hX
      _ ≤ 2 ^ (T + m + 1) * n := by
        rw [pow_succ, mul_right_comm]
        have hpos := Nat.mul_pos (pow_pos Nat.zero_lt_two (T + m)) hnpos
        omega
      _ ≤ _ := by
        rw [pow_add 2 (T + m + 1) ((B + T + m + 1) * β)]
        exact Nat.mul_le_mul_left _ hnBound
  have he : T + m + 1 + (B + T + m + 1) * β < m * (β + 2) := by
    dsimp [M] at hm
    nlinarith
  exact ((hmin m le_rfl).trans hmax).not_gt (Nat.pow_lt_pow_right Nat.one_lt_two he)


private lemma coeff_zero {P : GAP} (hP : P.IsCentered) :
    (0 : Fin P.rank → ℤ) ∈ P.dilatedPoints 1 := by
  rw [box_coord (by norm_num : (0 : ℝ) < 1)]
  intro j
  simpa using hP.2 j

private lemma coeff_add {P : GAP} {u v : Fin P.rank → ℤ}
    (hu : u ∈ P.dilatedPoints 1) (hv : v ∈ P.dilatedPoints 1) :
    u + v ∈ P.dilatedPoints 2 := by
  rw [box_coord (by norm_num : (0 : ℝ) < 2)]
  intro j
  have h₁ := (box_coord (by norm_num : (0 : ℝ) < 1)).mp hu j
  have h₂ := (box_coord (by norm_num : (0 : ℝ) < 1)).mp hv j
  simp only [one_mul] at h₁ h₂
  simp only [Pi.add_apply, Int.cast_add]
  constructor <;> linarith

/-- If a two-proper centered GAP contains a repeated sumset, the original set
lies in the inversely scaled coefficient box. Two-properness makes successive
representatives agree with addition of the representative of the first step. -/
theorem subset_contracted_of_repeatedSumset_subset {P : GAP} (hP : P.IsCentered)
    (hproper : P.IsDilateProper 2) {k : ℕ} (hk : 0 < k) {X : Set ℤ}
    (h0 : 0 ∈ X) (hle : kFold k X ⊆ P.carrier) :
    X ⊆ P.dilateSet (1 / (k : ℝ)) := by
  classical
  intro x hx
  have hcover : ∀ j ≤ k, ∃ y, y ∈ P.dilatedPoints 1 ∧ P.ρ y = (j : ℤ) * x := by
    intro j hj
    have hx₁ : (j : ℤ) * x ∈ kFold j X := ⟨fun _ => x, fun _ => hx, by simp⟩
    obtain ⟨y, hy, heq⟩ := hle (fold_mono_count h0 hj hx₁)
    exact ⟨y, hy, by simpa [hP.1] using heq⟩
  choose v hv hvval using hcover
  have h1 : 1 ≤ k := hk
  let y := v 1 h1
  have hy : y ∈ P.dilatedPoints 1 := hv 1 h1
  have hyval : P.ρ y = x := by
    simpa [y] using hvval 1 h1
  have hrep : ∀ (j : ℕ) (hj : j ≤ k), v j hj = j • y := by
    intro j
    induction j with
    | zero =>
      intro hj
      have heq : P.ρ (v 0 hj) = P.ρ 0 := by simp [hvval]
      have huv : v 0 hj ∈ P.dilatedPoints 2 :=
        dilatedPoints_mono hP (by norm_num : (0 : ℝ) < 1) (by norm_num) (hv 0 hj)
      have hzero : (0 : Fin P.rank → ℤ) ∈ P.dilatedPoints 2 :=
        dilatedPoints_mono hP (by norm_num : (0 : ℝ) < 1) (by norm_num) (coeff_zero hP)
      simpa using hproper huv hzero heq
    | succ j ih =>
      intro hj
      have hj' : j ≤ k := Nat.le_of_succ_le hj
      have hmem := coeff_add (hv j hj') hy
      have hmem' : v (j + 1) hj ∈ P.dilatedPoints 2 :=
        dilatedPoints_mono hP (by norm_num : (0 : ℝ) < 1) (by norm_num) (hv (j + 1) hj)
      have heq : P.ρ (v j hj' + y) = P.ρ (v (j + 1) hj) := by
        rw [map_add, hvval, hyval, hvval]
        push_cast
        ring
      rw [← hproper hmem hmem' heq, ih hj', succ_nsmul]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨y, (box_coord (one_div_pos.mpr hkR)).mpr ?_, hyval⟩
  intro j
  have hj := (box_coord (by norm_num : (0 : ℝ) < 1)).mp (hv k le_rfl) j
  rw [hrep k le_rfl] at hj
  have hkj : (((k • y) j : ℤ) : ℝ) = (k : ℝ) * (y j : ℝ) := by
    simp [Pi.smul_apply]
  rw [hkj, one_mul, one_mul] at hj
  constructor
  · rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hkR).mpr (by simpa [mul_comm] using hj.1)
  · rw [one_div_mul_eq_div]
    exact (le_div_iff₀ hkR).mpr (by simpa [mul_comm] using hj.2)


/-- The coefficient box with its endpoints rounded inwards to integers. -/
noncomputable abbrev coefficientIntegerHull (P : GAP) : GAP :=
  {P with lo := fun j => (⌈P.lo j⌉ : ℤ), hi := fun j => (⌊P.hi j⌋ : ℤ)}

theorem coefficientIntegerHull_centered {P : GAP} (hP : P.IsCentered) :
    (coefficientIntegerHull P).IsCentered := by
  refine ⟨hP.1, ?_⟩
  intro j
  change (⌈P.lo j⌉ : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ ⌊P.hi j⌋
  constructor
  · exact_mod_cast (Int.ceil_le.mpr (by simpa using (hP.2 j).1) : ⌈P.lo j⌉ ≤ (0 : ℤ))
  · exact_mod_cast (Int.le_floor.mpr (by simpa using (hP.2 j).2) : (0 : ℤ) ≤ ⌊P.hi j⌋)

theorem coefficientIntegerHull_dilated_subset (P : GAP) {u : ℝ} (hu : 0 < u) :
    (coefficientIntegerHull P).dilatedPoints u ⊆ P.dilatedPoints u := by
  intro x hx
  rw [box_coord hu]
  intro j
  obtain ⟨hl, hh⟩ := (box_coord hu).mp hx j
  exact ⟨(mul_le_mul_of_nonneg_left (Int.le_ceil _) hu.le).trans hl,
    hh.trans (mul_le_mul_of_nonneg_left (Int.floor_le _) hu.le)⟩

/-- Rounding the endpoints leaves the points at scale 1/k unchanged because
the coefficients of a witness, multiplied by k, are themselves integers. -/
theorem coefficientIntegerHull_dilated_eq_at_inv_nat (P : GAP) {k : ℕ} (hk : 0 < k) :
    (coefficientIntegerHull P).dilatedPoints (1 / (k : ℝ)) = P.dilatedPoints (1 / (k : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hu := one_div_pos.mpr hkR
  apply Set.Subset.antisymm (coefficientIntegerHull_dilated_subset P hu)
  intro x hx
  rw [box_coord hu]
  intro j
  obtain ⟨ha, hb⟩ := (box_coord hu).mp hx j
  rw [one_div_mul_eq_div] at ha hb
  have ha' : P.lo j ≤ (((x j * (k : ℤ)) : ℤ) : ℝ) := by
    push_cast
    exact (div_le_iff₀ hkR).mp ha
  have hb' : (((x j * (k : ℤ)) : ℤ) : ℝ) ≤ P.hi j := by
    push_cast
    exact (le_div_iff₀ hkR).mp hb
  have ha₁ : (⌈P.lo j⌉ : ℝ) ≤ (x j : ℝ) * k := by
    exact_mod_cast (Int.ceil_le.mpr ha' : ⌈P.lo j⌉ ≤ x j * (k : ℤ))
  have hb₁ : (x j : ℝ) * k ≤ (⌊P.hi j⌋ : ℝ) := by
    exact_mod_cast (Int.le_floor.mpr hb' : x j * (k : ℤ) ≤ ⌊P.hi j⌋)
  change 1 / (k : ℝ) * (⌈P.lo j⌉ : ℤ) ≤ _ ∧ _ ≤ 1 / (k : ℝ) * (⌊P.hi j⌋ : ℤ)
  rw [one_div_mul_eq_div, one_div_mul_eq_div]
  exact ⟨(div_le_iff₀ hkR).mpr ha₁, (le_div_iff₀ hkR).mpr hb₁⟩


/-- A set containing zero which generates a finite abelian group fills the group
after at most the group order many summands. This is the repeated-set case of
Conlon–Fox–Pham Claim 2.12 used for filling a fixed residue group. -/
theorem finite_group_fill_of_generating {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Set G) (h0 : 0 ∈ A) (hgen : AddSubgroup.closure A = ⊤) :
    kFold (Fintype.card G) A = Set.univ := by
  have hzero (k : ℕ) : (0 : G) ∈ kFold k A := ⟨fun _ => 0, fun _ => h0, by simp⟩
  have hstrict (k : ℕ) (hproper : kFold k A ≠ Set.univ) :
      (kFold k A).ncard < (kFold (k + 1) A).ncard := by
    let S := kFold k A
    by_contra! hle
    have heq : S = kFold (k + 1) A :=
      Set.eq_of_subset_of_ncard_le (fold_mono_count h0 (Nat.le_succ k)) hle
    have hclosure : ∀ a ∈ A, ∀ x ∈ S, x + a ∈ S := by
      intro a ha x hx
      rw [heq, fold_succ]
      exact ⟨a, ha, x, hx, add_comm _ _⟩
    let T : AddSubgroup G :=
      { carrier := {a | ∀ x ∈ S, x + a ∈ S}
        zero_mem' := by simpa only [Set.mem_ofPred_eq, add_zero] using (fun x hx => hx)
        add_mem' := by
          intro a b ha hb x hx
          rw [← add_assoc]
          exact hb _ (ha _ hx)
        neg_mem' := by
          intro a ha x hx
          have hsub : (fun s : G => s + a) '' S ⊆ S := by
            rintro _ ⟨s, hs, rfl⟩
            exact ha s hs
          have hcard : ((fun s : G => s + a) '' S).ncard = S.ncard :=
            Set.ncard_image_of_injective S fun _ _ hh => add_right_cancel hh
          have himage := Set.eq_of_subset_of_ncard_le hsub hcard.ge
          have he : x ∈ (fun s : G => s + a) '' S := himage.symm ▸ hx
          obtain ⟨s, hs, hsa⟩ := he
          rwa [← hsa, add_assoc, add_neg_cancel, add_zero] }
    have hAT : A ⊆ T := hclosure
    have hT := (AddSubgroup.closure_le T).mpr hAT
    rw [hgen] at hT
    apply hproper
    exact Set.eq_univ_of_forall fun x => by
      have hx : x ∈ T := hT (AddSubgroup.mem_top x)
      have h := hx 0 (hzero k)
      simpa using h
  by_contra hproper
  have hall (k : ℕ) (hk : k ≤ Fintype.card G) : kFold k A ≠ Set.univ := by
    intro heq
    apply hproper
    apply Set.eq_univ_of_forall
    intro x
    exact fold_mono_count h0 hk (heq.symm ▸ Set.mem_univ x)
  have hmin : ∀ k ≤ Fintype.card G, k + 1 ≤ (kFold k A).ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (Set.ncard_pos (Set.toFinite _)).2 ⟨0, hzero 0⟩
    | succ k ih =>
      intro hk
      have hk' := (Nat.le_succ k).trans hk
      exact Nat.succ_le_of_lt ((ih hk').trans_lt (hstrict k (hall k hk')))
  have hmax : (kFold (Fintype.card G) A).ncard ≤ Fintype.card G :=
    by simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (kFold (Fintype.card G) A)
  exact (Nat.not_succ_le_self _) ((hmin _ le_rfl).trans hmax)

private def integerBox {ι : Type*} (lo hi : ι → ℤ) : Set (ι → ℤ) :=
  Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))

private lemma mem_integerBox {ι : Type*} {lo hi x : ι → ℤ} :
    x ∈ integerBox lo hi ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  change (∀ i ∈ (Set.univ : Set ι), x i ∈ Set.Icc (lo i) (hi i)) ↔ _
  simp only [Set.mem_univ, Set.mem_Icc, forall_const]

private lemma integerBox_finite {ι : Type*} [Fintype ι] (lo hi : ι → ℤ) :
    (integerBox lo hi).Finite := by
  apply Set.Finite.pi
  intro i
  exact Set.finite_Icc _ _

private lemma integerBox_ncard {ι : Type*} [Fintype ι] (lo hi : ι → ℤ) :
    (integerBox lo hi).ncard = ∏ i, (hi i + 1 - lo i).toNat := by
  classical
  let (i : ι) : Fintype (Set.Icc (lo i) (hi i)) := (Set.finite_Icc _ _).fintype
  let e : integerBox lo hi ≃ (∀ i, Set.Icc (lo i) (hi i)) :=
    { toFun := fun x i => ⟨x.val i, mem_integerBox.mp x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, mem_integerBox.mpr (fun i => (x i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let := (integerBox_finite lo hi).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hcard : _ = Fintype.card (∀ i, Set.Icc (lo i) (hi i)) := Fintype.card_congr e
  rw [hcard, Fintype.card_pi]
  congr 1
  funext i
  rw [Fintype.card_Icc, Int.card_Icc]

private def edgeStart {ι : Type*} (lo hi v : ι → ℤ) (i : ι) : ℤ :=
  if 0 ≤ v i then hi i + 1 - v i else lo i

private def edgeEnd {ι : Type*} (lo hi v : ι → ℤ) (i : ι) : ℤ :=
  if 0 ≤ v i then hi i else lo i - 1 - v i

private lemma edge_width {ι : Type*} (lo hi v : ι → ℤ) (i : ι) :
    (edgeEnd lo hi v i + 1 - edgeStart lo hi v i).toNat = (v i).natAbs := by
  by_cases h : 0 ≤ v i
  · simp only [edgeStart, edgeEnd, if_pos h, sub_sub_cancel]
    exact_mod_cast (Int.toNat_of_nonneg h).trans (Int.natAbs_of_nonneg h).symm
  · simp only [edgeStart, edgeEnd, if_neg h]
    have heq : lo i - 1 - v i + 1 - lo i = -v i := by omega
    rw [heq, ← Int.natAbs_neg (v i)]
    have hneg : 0 ≤ -v i := by omega
    exact_mod_cast (Int.toNat_of_nonneg hneg).trans (Int.natAbs_of_nonneg hneg).symm

private lemma edge_box_cover {ι : Type*} [Fintype ι] [DecidableEq ι] (lo hi v : ι → ℤ)
    (ρ : (ι → ℤ) →+ ℤ) (hv : v ≠ 0) (hρ : ρ v = 0) :
    ρ '' integerBox lo hi ⊆ ⋃ i, ρ '' integerBox
      (Function.update lo i (edgeStart lo hi v i))
      (Function.update hi i (edgeEnd lo hi v i)) := by
  classical
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hnonzero : ∃ j, v j ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  obtain ⟨j, hj⟩ := hnonzero
  let fiber : Set (ι → ℤ) := {w ∈ integerBox lo hi | ρ w = ρ x}
  have hfiber : fiber.Finite := (integerBox_finite lo hi).subset (fun _ h => h.1)
  have hxFiber : x ∈ hfiber.toFinset := hfiber.mem_toFinset.mpr ⟨hx, rfl⟩
  obtain ⟨w, hw, hmax⟩ := hfiber.toFinset.exists_max_image (fun a => v j * a j) ⟨x, hxFiber⟩
  have hwFiber : w ∈ fiber := hfiber.mem_toFinset.mp hw
  have hnext : w + v ∉ integerBox lo hi := by
    intro hnext
    have hnextFiber : w + v ∈ hfiber.toFinset := hfiber.mem_toFinset.mpr
      ⟨hnext, by rw [map_add, hρ, add_zero]; exact hwFiber.2⟩
    have hle := hmax _ hnextFiber
    change v j * (w j + v j) ≤ v j * w j at hle
    nlinarith [sq_pos_of_ne_zero hj]
  have hex : ∃ i, ¬(lo i ≤ w i + v i ∧ w i + v i ≤ hi i) := by
    simpa only [mem_integerBox, not_forall, Pi.add_apply] using hnext
  obtain ⟨i, hiBad⟩ := hex
  refine Set.mem_iUnion.mpr ⟨i, w, mem_integerBox.mpr ?_, hwFiber.2⟩
  intro a
  by_cases ha : a = i
  · subst a
    have hwBounds := mem_integerBox.mp hwFiber.1 i
    simp only [Function.update_self, edgeStart, edgeEnd]
    split_ifs with h <;> omega
  · simpa only [Function.update_of_ne ha] using mem_integerBox.mp hwFiber.1 a

private lemma edge_box_size {ι : Type*} [Fintype ι] [DecidableEq ι] (lo hi v : ι → ℤ)
    (width : ι → ℕ) (bound edge : ℕ)
    (hwidth : ∀ i, (hi i + 1 - lo i).toNat ≤ bound * width i)
    (hedge : ∀ i, (v i).natAbs ≤ edge * width i) (i : ι) :
    (integerBox (Function.update lo i (edgeStart lo hi v i))
      (Function.update hi i (edgeEnd lo hi v i))).ncard ≤
      edge * bound ^ (Fintype.card ι - 1) * ∏ a, width a := by
  let w := fun a => (Function.update hi i (edgeEnd lo hi v i) a + 1 -
    Function.update lo i (edgeStart lo hi v i) a).toNat
  have hiUniv : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  have hw : w i = (v i).natAbs := by simpa only [w, Function.update_self] using edge_width lo hi v i
  have hprod : (∏ a ∈ Finset.univ.erase i, w a) ≤
      ∏ a ∈ Finset.univ.erase i, bound * width a := by
    apply Finset.prod_le_prod'
    intro a ha
    have hne := (Finset.mem_erase.mp ha).1
    simpa only [w, Function.update_of_ne hne] using hwidth a
  rw [integerBox_ncard]
  change (∏ a, w a) ≤ _
  rw [← Finset.mul_prod_erase Finset.univ w hiUniv, hw]
  calc
    _ ≤ (edge * width i) * (∏ a ∈ Finset.univ.erase i, bound * width a) :=
      Nat.mul_le_mul (hedge i) hprod
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem hiUniv,
        Finset.card_univ, ← Finset.mul_prod_erase Finset.univ width hiUniv]
      ac_rfl

private lemma integerBox_image_upper {ι : Type*} [Fintype ι] (lo hi v : ι → ℤ)
    (ρ : (ι → ℤ) →+ ℤ) (hv : v ≠ 0) (hρ : ρ v = 0)
    (width : ι → ℕ) (bound edge : ℕ)
    (hwidth : ∀ i, (hi i + 1 - lo i).toNat ≤ bound * width i)
    (hedge : ∀ i, (v i).natAbs ≤ edge * width i) :
    (ρ '' integerBox lo hi).ncard ≤
      Fintype.card ι * (edge * bound ^ (Fintype.card ι - 1) * ∏ a, width a) := by
  classical
  let slab := fun i => integerBox (Function.update lo i (edgeStart lo hi v i))
    (Function.update hi i (edgeEnd lo hi v i))
  have hfin : ∀ i, (slab i).Finite := fun i => integerBox_finite _ _
  calc
    _ ≤ (⋃ i, ρ '' slab i).ncard := Set.ncard_le_ncard
      (edge_box_cover lo hi v ρ hv hρ) (Set.finite_iUnion (fun i => (hfin i).image ρ))
    _ ≤ ∑ i, (ρ '' slab i).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : ι, edge * bound ^ (Fintype.card ι - 1) * ∏ a, width a :=
      Finset.sum_le_sum fun i _ => (Set.ncard_image_le (hfin i)).trans
        (edge_box_size lo hi v width bound edge hwidth hedge i)
    _ = _ := by simp

private lemma dilatedPoints_eq_integerBox (P : GAP) {a : ℝ} (ha : 0 < a) :
    P.dilatedPoints a = integerBox (fun i => ⌈a * P.lo i⌉) (fun i => ⌊a * P.hi i⌋) := by
  ext x
  rw [mem_integerBox]
  change (∃ y ∈ P.coeffBox, a • y = toReal x) ↔ _
  constructor
  · rintro ⟨y, hy, heq⟩ i
    have hi := congrFun heq i
    change a * y i = (x i : ℝ) at hi
    have hyi := hy i
    exact ⟨Int.ceil_le.mpr (hi ▸ mul_le_mul_of_nonneg_left hyi.1 ha.le),
      Int.le_floor.mpr (hi ▸ mul_le_mul_of_nonneg_left hyi.2 ha.le)⟩
  · intro hx
    refine ⟨fun i => (x i : ℝ) / a, fun i => ?_, funext (fun i => ?_)⟩
    · exact ⟨(le_div_iff₀ ha).mpr (by simpa only [mul_comm] using Int.ceil_le.mp (hx i).1),
        (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using Int.le_floor.mp (hx i).2)⟩
    · change a * ((x i : ℝ) / a) = (x i : ℝ)
      field_simp

private noncomputable def roundedWidth (a b : ℝ) : ℕ := (⌊b⌋ + 1 - ⌈a⌉).toNat

private lemma roundedWidth_cast {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (roundedWidth a b : ℝ) = (⌊b⌋ : ℤ) + 1 - (⌈a⌉ : ℤ) := by
  have hlo : ⌈a⌉ ≤ (0 : ℤ) := Int.ceil_le.mpr (by simpa using ha)
  have hhi : (0 : ℤ) ≤ ⌊b⌋ := Int.le_floor.mpr (by simpa using hb)
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ by omega)

private lemma roundedWidth_bounds {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    1 ≤ (roundedWidth a b : ℝ) ∧
    b - a < (roundedWidth a b : ℝ) + 1 ∧ (roundedWidth a b : ℝ) ≤ b - a + 1 := by
  rw [roundedWidth_cast ha hb]
  constructor
  · have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast Int.ceil_le.mpr (show a ≤ ((0 : ℤ) : ℝ) by simpa using ha)
    have h₂ : 0 ≤ ((⌊b⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (show ((0 : ℤ) : ℝ) ≤ b by simpa using hb)
    linarith
  · constructor
    · linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
    · linarith [Int.floor_le b, Int.le_ceil a]

private lemma roundedWidth_mul {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {m : ℕ} (hm : 1 ≤ m) : roundedWidth ((m : ℝ) * a) ((m : ℝ) * b) ≤ 3 * m * roundedWidth a b := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := roundedWidth_bounds ha hb
  have hc := (roundedWidth_bounds (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ m) ha)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ m) hb)).2.2
  have hle : (roundedWidth ((m : ℝ) * a) ((m : ℝ) * b) : ℝ) ≤
      3 * (m : ℝ) * (roundedWidth a b : ℝ) := by nlinarith
  exact_mod_cast hle

private lemma roundedWidth_sub_bound {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {q : ℕ} {x y : ℤ} (hx : q * a ≤ (x : ℝ) ∧ (x : ℝ) ≤ q * b)
    (hy : q * a ≤ (y : ℝ) ∧ (y : ℝ) ≤ q * b) :
    (x - y).natAbs ≤ (2 * q) * roundedWidth a b := by
  have hw := roundedWidth_bounds ha hb
  have hbox : b - a ≤ 2 * (roundedWidth a b : ℝ) := by linarith [hw.1, hw.2.1]
  have hscale := mul_le_mul_of_nonneg_left hbox (by positivity : (0 : ℝ) ≤ q)
  have h : ((x - y).natAbs : ℝ) ≤ (2 * q) * (roundedWidth a b : ℝ) := by
    by_cases hxy : y ≤ x
    · have hcast : ((x - y).natAbs : ℝ) = (x : ℝ) - (y : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_sub] using
          congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg (sub_nonneg.mpr hxy))
      linarith [hx.2, hy.1]
    · have hcast : ((x - y).natAbs : ℝ) = (y : ℝ) - (x : ℝ) := by
        rw [← Int.natAbs_neg, neg_sub]
        simpa only [Int.cast_natCast, Int.cast_sub] using
          congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy)))
      linarith [hx.1, hy.2]
  exact_mod_cast h

/-- After a coefficient collision at a fixed multiple of a proper scale, every larger dilation
can be counted using boundary slabs, with one power of the dilation lost. -/
theorem dilateSet_card_le_after_collision {P : GAP} (hP : P.IsCentered) {a : ℝ} (ha : 0 < a)
    (hproper : P.IsDilateProper a) {q : ℕ} (hq : 1 ≤ q)
    (hcollision : ¬P.IsDilateProper ((q : ℝ) * a))
    {m : ℕ} (hm : 1 ≤ m) :
    (P.dilateSet ((m : ℝ) * a)).ncard ≤
      P.rank * ((2 * q) * (3 * m) ^ (P.rank - 1) * (P.dilateSet a).ncard) := by
  classical
  rw [GAP.IsDilateProper, Set.InjOn] at hcollision
  push Not at hcollision
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := hcollision
  let v := x - y
  let width := fun i => roundedWidth (a * P.lo i) (a * P.hi i)
  have hzero : P.ρ v = 0 := by simp [v, hxy]
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have ha_lo (i : Fin P.rank) : a * P.lo i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (hP.2 i).1
  have ha_hi (i : Fin P.rank) : 0 ≤ a * P.hi i := mul_nonneg ha.le (hP.2 i).2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have haq : (0 : ℝ) < q * a := mul_pos hqR ha
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [dilatedPoints_eq_integerBox P haq] at hx hy
  have hcoord {w : Fin P.rank → ℤ}
      (hw : w ∈ integerBox (fun i => ⌈q * a * P.lo i⌉) (fun i => ⌊q * a * P.hi i⌋))
      (i : Fin P.rank) : q * (a * P.lo i) ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ q * (a * P.hi i) := by
    have hi := mem_integerBox.mp hw i
    simpa only [mul_assoc] using And.intro (Int.ceil_le.mp hi.1) (Int.le_floor.mp hi.2)
  have hwidth (i : Fin P.rank) : (v i).natAbs ≤ (2 * q) * width i :=
    roundedWidth_sub_bound (ha_lo i) (ha_hi i) (hcoord hx i) (hcoord hy i)
  rw [GAP.dilateSet, dilatedPoints_eq_integerBox P (mul_pos hmR ha)]
  have hcard : (P.dilateSet a).ncard = ∏ i, width i := by
    unfold GAP.dilateSet
    rw [hproper.ncard_image, dilatedPoints_eq_integerBox P ha, integerBox_ncard]
    rfl
  rw [hcard]
  simpa only [Fintype.card_fin] using integerBox_image_upper _ _ v P.ρ hv hzero width (3 * m) (2 * q)
    (fun i => by simpa only [width, roundedWidth, mul_assoc] using roundedWidth_mul (ha_lo i) (ha_hi i) hm)
    hwidth

/-- Fast growth of a sequence squeezed between two dilations keeps the GAP
proper until a bounded number of scales before the growth interval ends. -/
theorem proper_of_geometric_growth {P : GAP} (hP : P.IsCentered) {a : ℝ} (ha : 0 < a)
    (hinit : P.IsDilateProper a) {limit offset gap : ℕ} (f : ℕ → ℕ)
    (hpos : ∀ i ≤ limit, 0 < f i)
    (hgrowth : ∀ i < limit, (2 * 4 ^ (P.rank - 1)) * f i ≤ f (i + 1))
    (hlower : ∀ i ≤ limit, (P.dilateSet ((4 : ℝ) ^ i * a)).ncard ≤ f i)
    (hupper : ∀ i ≤ limit, f i ≤ (P.dilateSet ((4 : ℝ) ^ (i + offset) * a)).ncard)
    (hgap : P.rank * 8 * 3 ^ (P.rank - 1) * 4 ^ (offset * (P.rank - 1)) < 2 ^ gap)
    {i : ℕ} (hi : i + gap ≤ limit) : P.IsDilateProper ((4 : ℝ) ^ i * a) := by
  classical
  by_contra hfail
  let failed := fun j : ℕ => ¬P.IsDilateProper ((4 : ℝ) ^ j * a)
  have hex : ∃ j, failed j := ⟨i, hfail⟩
  have hfirst := Nat.find_spec hex
  have hfirst_le : Nat.find hex ≤ i := Nat.find_min' hex hfail
  have hfirst_pos : 0 < Nat.find hex := by
    by_contra! h
    have heq : Nat.find hex = 0 := by omega
    exact (show ¬P.IsDilateProper a by simpa [failed, heq] using hfirst) hinit
  let j := Nat.find hex - 1
  have hj : j + 1 = Nat.find hex := by dsimp [j]; omega
  have hjlt : j < Nat.find hex := by omega
  have hbounded : j + gap ≤ limit := by omega
  have hjproper : P.IsDilateProper ((4 : ℝ) ^ j * a) :=
    not_not.mp (Nat.find_min hex hjlt)
  have hjcollision : ¬P.IsDilateProper ((4 : ℝ) * ((4 : ℝ) ^ j * a)) := by
    have hjpow : (4 : ℝ) * ((4 : ℝ) ^ j * a) = (4 : ℝ) ^ (j + 1) * a := by
      rw [pow_succ']; ac_rfl
    rw [hjpow, hj]
    exact hfirst
  have hiter (k : ℕ) (hk : j + k ≤ limit) :
      (2 * 4 ^ (P.rank - 1)) ^ k * f j ≤ f (j + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (hgrowth (j + k) (by omega))
  let m := 4 ^ (gap + offset)
  have hm : 1 ≤ m := pow_pos (by decide : 0 < (4 : ℕ)) _
  have hcollapse := dilateSet_card_le_after_collision hP (mul_pos (by positivity) ha)
    hjproper (by decide : 1 ≤ (4 : ℕ)) (show _ from hjcollision) hm
  have hva : (4 : ℝ) ^ (j + gap + offset) * a = (m : ℝ) * ((4 : ℝ) ^ j * a) := by
    rw [add_assoc, pow_add]
    push_cast [m]
    ac_rfl
  have hcompare : (2 * 4 ^ (P.rank - 1)) ^ gap * f j ≤
      (P.rank * (8 * (3 * m) ^ (P.rank - 1))) * f j := by
    calc
      _ ≤ f (j + gap) := hiter gap hbounded
      _ ≤ (P.dilateSet ((4 : ℝ) ^ (j + gap + offset) * a)).ncard := hupper _ hbounded
      _ ≤ P.rank * (8 * (3 * m) ^ (P.rank - 1) * (P.dilateSet ((4 : ℝ) ^ j * a)).ncard) := by
        rw [hva]
        exact hcollapse
      _ ≤ _ := by
        rw [← mul_assoc P.rank (8 * (3 * m) ^ (P.rank - 1))]
        exact Nat.mul_le_mul_left _ (hlower j (by omega))
  have hconst : (2 * 4 ^ (P.rank - 1)) ^ gap ≤ P.rank * (8 * (3 * m) ^ (P.rank - 1)) :=
    (Nat.mul_le_mul_right_iff (hpos j (by omega))).mp hcompare
  let r := P.rank - 1
  have hexpand : (2 * 4 ^ r) ^ gap = 2 ^ gap * 4 ^ (gap * r) := by
    rw [mul_pow, ← pow_mul, mul_comm r gap]
  have hmexpand : P.rank * (8 * (3 * m) ^ r) =
      (P.rank * 8 * 3 ^ r * 4 ^ (offset * r)) * 4 ^ (gap * r) := by
    simp only [m, mul_pow, ← pow_mul, pow_add]
    ring
  change (2 * 4 ^ r) ^ gap ≤ P.rank * (8 * (3 * m) ^ r) at hconst
  rw [hexpand, hmexpand] at hconst
  exact hgap.not_ge ((Nat.mul_le_mul_right_iff (pow_pos (by decide : 0 < (4 : ℕ)) _)).mp hconst)


private lemma fold_subset_dilateSet {P : GAP} {X : Set ℤ} {a : ℝ} (ha : 0 < a)
    (hX : X ⊆ P.dilateSet a) {m : ℕ} (hm : 0 < m) :
    kFold m X ⊆ P.dilateSet ((m : ℝ) * a) := by
  classical
  intro y hy
  obtain ⟨f, hf, rfl⟩ := hy
  choose v hv hval using fun i : Fin m => hX (hf i)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨∑ i, v i, (box_coord (mul_pos hmR ha)).mpr ?_, ?_⟩
  · intro j
    rw [Finset.sum_apply, Int.cast_sum]
    have hl : (∑ _ : Fin m, a * P.lo j) = (m : ℝ) * a * P.lo j := by
      simp [nsmul_eq_mul, mul_assoc]
    have hh : (∑ _ : Fin m, a * P.hi j) = (m : ℝ) * a * P.hi j := by
      simp [nsmul_eq_mul, mul_assoc]
    rw [← hl, ← hh]
    exact ⟨Finset.sum_le_sum fun i _ => ((box_coord ha).mp (hv i) j).1,
      Finset.sum_le_sum fun i _ => ((box_coord ha).mp (hv i) j).2⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hval i

private lemma intTranslate_ncard (z : ℤ) (A : Set ℤ) : (intTranslate z A).ncard = A.ncard :=
  (show Set.InjOn (fun x : ℤ => z + x) A from fun _ _ _ _ h => add_left_cancel h).ncard_image

private lemma dilateSet_finite (P : GAP) {a : ℝ} (ha : 0 < a) : (P.dilateSet a).Finite := by
  unfold GAP.dilateSet
  rw [dilatedPoints_eq_integerBox P ha]
  exact (integerBox_finite _ _).image _

/-- The short blocks before the last, large-scale properness step of CFP 2.22.
The last condition is the lower growth bound in the range considered when choosing
the smallest permissible rank, paired over two successive powers of two. -/
def LongSumsetShortBlockSeeds : Prop :=
  ∀ β : ℕ, 2 ≤ β →
    ∃ r B : ℕ, ∀ gap : ℕ, ∃ n₀ : ℕ,
      ∀ (n : ℕ) (X : Set ℤ), n₀ ≤ n → X ⊆ Set.Ico (0 : ℤ) n → (0 : ℤ) ∈ X →
        ∀ s : ℕ, 0 < s → s ≤ n → n ≤ s ^ β →
          ∃ (Q : GAP) (k : ℕ), Q.IsCentered ∧ Q.rank ≤ r ∧ 0 < k ∧
            4 ^ (gap + 1) * (4 ^ B * k) ≤ s ∧
            (∃ lo hi : Fin Q.rank → ℤ, ∀ j, Q.lo j = (lo j : ℝ) ∧ Q.hi j = (hi j : ℝ)) ∧
            X ⊆ Q.dilateSet (1 / (k : ℝ)) ∧ Q.IsDilateProper (1 / (4 : ℝ) ^ B) ∧
            (∃ z : ℤ, intTranslate z Q.carrier ⊆ kFold (4 ^ B * k) X) ∧
            (∀ i < Nat.log 4 (s / (4 ^ B * k)),
              0 < Q.rank →
              (2 * 4 ^ (Q.rank - 1)) * (kFold ((4 ^ B * k) * 4 ^ i) X).ncard ≤
                (kFold ((4 ^ B * k) * 4 ^ (i + 1)) X).ncard)

theorem shortBlocks_of_shortBlockSeeds (hseeds : LongSumsetShortBlockSeeds) :
    LongSumsetsFromShortBlocks := by
  intro β hβ
  obtain ⟨r, B, hs⟩ := hseeds β hβ
  let gap := r * 8 * 3 ^ r * 4 ^ (2 * B * r)
  obtain ⟨n₀, hwitness⟩ := hs gap
  let C : ℕ := 4 ^ B
  let D : ℕ := 4 ^ (gap + 1) * C ^ 2
  have hC : 0 < C := by positivity
  have hD : 0 < D := by positivity
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hCeq : (C : ℝ) = (4 : ℝ) ^ B := by push_cast [C]; rfl
  refine ⟨r, C, D, n₀, hC, hD, ?_⟩
  intro n X hn hX h0 s hspos hsn hns
  obtain ⟨Q, k, hQ, hr, hk, hlarge, ⟨lo, hi, hends⟩, hcover, hproper, ⟨z, hz⟩, hgrowth⟩ :=
    hwitness n X hn hX h0 s hspos hsn hns
  change 4 ^ (gap + 1) * (C * k) ≤ s at hlarge
  change intTranslate z Q.carrier ⊆ kFold (C * k) X at hz
  have h2 : 2 * (C * k) ≤ s := by
    apply le_trans _ hlarge
    apply Nat.mul_le_mul_right
    rw [pow_succ]
    have hpow : 0 < (4 : ℕ) ^ gap := by positivity
    omega
  refine ⟨Q, k, hQ, hr, hk, h2, ⟨lo, hi, hends⟩, hcover, ?_, z, hz⟩
  by_cases hr0 : Q.rank = 0
  · intro x _ y _ _
    funext j
    have hj := j.isLt
    omega
  let a := 1 / (C : ℝ)
  have ha : 0 < a := by positivity
  have hfirst : Q.IsDilateProper a := by simpa only [a, hCeq] using hproper
  let limit := Nat.log 4 (s / (C * k))
  let f := fun i => (kFold ((C * k) * 4 ^ i) X).ncard
  have hCk : 0 < C * k := Nat.mul_pos hC hk
  have hlog : gap + 1 ≤ limit :=
    Nat.le_log_of_pow_le (by decide : 1 < (4 : ℕ)) ((Nat.le_div_iff_mul_le hCk).2 hlarge)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have Hpos (i : ℕ) (hi : i ≤ limit) : 0 < f i := by
    have hf : (kFold ((C * k) * 4 ^ i) X).Finite := (Set.finite_Icc _ _).subset (kFold_sits_in_interval hX)
    exact (Set.ncard_pos hf).2 ⟨0, fun _ => 0, fun _ => h0, by simp⟩
  have Hgrow (i : ℕ) (hi : i < limit) : (2 * 4 ^ (Q.rank - 1)) * f i ≤ f (i + 1) :=
    hgrowth i hi (Nat.pos_of_ne_zero hr0)
  have Hlower (i : ℕ) (hi : i ≤ limit) :
      (Q.dilateSet ((4 : ℝ) ^ i * a)).ncard ≤ f i := by
    have hiPow : 0 < (4 : ℕ) ^ i := by positivity
    have hipowR : 0 < (4 : ℝ) ^ i := by positivity
    have ha1 : a ≤ 1 := by
      exact (div_le_one hCR).2 (by exact_mod_cast hC)
    have hsmall : (4 : ℝ) ^ i * a ≤ ((4 ^ i : ℕ) : ℝ) := by
      push_cast
      calc
        _ ≤ (4 : ℝ) ^ i * 1 := mul_le_mul_of_nonneg_left ha1 hipowR.le
        _ = _ := by rw [mul_one]
    have hsub : Q.dilateSet ((4 : ℝ) ^ i * a) ⊆ Q.dilateSet ((4 ^ i : ℕ) : ℝ) :=
      Set.image_mono (dilatedPoints_mono hQ (mul_pos hipowR ha) hsmall)
    let m : ℕ := 4 ^ i
    have htranslate : intTranslate ((m : ℤ) * z) (Q.dilateSet ((4 : ℝ) ^ i * a)) ⊆
        kFold ((C * k) * m) X := by
      calc
        _ ⊆ intTranslate ((m : ℤ) * z) (Q.dilateSet (m : ℝ)) := Set.image_mono hsub
        _ ⊆ intTranslate ((m : ℤ) * z) (kFold m Q.carrier) := Set.image_mono
          (dilateSet_subset_fold hQ (fun j => (hends j).1) (fun j => (hends j).2) hiPow)
        _ ⊆ kFold m (intTranslate z Q.carrier) := translate_fold
        _ ⊆ kFold m (kFold (C * k) X) := fold_mono hz
        _ = _ := by rw [← fold_mul m (C * k) X, mul_comm m]
    have hf : (kFold ((C * k) * 4 ^ i) X).Finite := (Set.finite_Icc _ _).subset (kFold_sits_in_interval hX)
    have hcard := Set.ncard_le_ncard htranslate hf
    rwa [intTranslate_ncard] at hcard
  have Hupper (i : ℕ) (hi : i ≤ limit) :
      f i ≤ (Q.dilateSet ((4 : ℝ) ^ (i + 2 * B) * a)).ncard := by
    have hm : 0 < (C * k) * 4 ^ i := by positivity
    have hsub := fold_subset_dilateSet (one_div_pos.mpr hkR) hcover hm
    have hscale : (((C * k) * 4 ^ i : ℕ) : ℝ) * (1 / (k : ℝ)) = (4 : ℝ) ^ (i + 2 * B) * a := by
      push_cast
      rw [pow_add, mul_comm 2 B, pow_mul, ← hCeq]
      dsimp [a]
      field_simp <;> ring
    rw [hscale] at hsub
    exact Set.ncard_le_ncard hsub (dilateSet_finite Q (by positivity))
  have hgap : Q.rank * 8 * 3 ^ (Q.rank - 1) * 4 ^ (2 * B * (Q.rank - 1)) < 2 ^ gap := by
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    have hrank : Q.rank - 1 ≤ r := (Nat.sub_le _ _).trans hr
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hr)
      (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hrank))
      (Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) (Nat.mul_le_mul_left _ hrank))
  let large := limit - gap
  have hlarge_eq : large + gap = limit := Nat.sub_add_cancel (by omega)
  have hlproper : Q.IsDilateProper ((4 : ℝ) ^ large * a) :=
    proper_of_geometric_growth hQ ha hfirst f Hpos Hgrow Hlower Hupper hgap hlarge_eq.le
  have hsmax : s < 4 ^ (limit + 1) * (C * k) := Nat.lt_mul_of_div_lt
    (Nat.lt_pow_succ_log_self (by decide : 1 < (4 : ℕ)) (s / (C * k))) hCk
  have hsmax' : (s : ℝ) < (4 : ℝ) ^ large * ((D : ℝ) * k) / (C : ℝ) := by
    have hsReal : (s : ℝ) < (4 : ℝ) ^ (limit + 1) * ((C : ℝ) * k) := by exact_mod_cast hsmax
    apply hsReal.trans_le
    rw [← hlarge_eq, Nat.add_assoc, pow_add]
    push_cast [D]
    apply le_of_eq
    field_simp <;> ring
  refine hlproper.mono (dilatedPoints_mono hQ (by positivity) ?_)
  dsimp [a]
  apply (div_le_iff₀ (show 0 < (D : ℝ) * k by positivity)).2
  convert hsmax'.le using 1 <;> ring



private lemma finite_fold_of_finite {G : Type*} [AddCommMonoid G] {A : Set G}
    (hA : A.Finite) (m : ℕ) : (kFold m A).Finite := by
  induction m with
  | zero => rw [fold_zero]; exact Set.finite_singleton _
  | succ m ih => rw [fold_succ]; exact hA.add ih

private def coordParity (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod 2) where
  toFun v i := v i
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp

private lemma coordParity_surjective (d : ℕ) : Function.Surjective (coordParity d) := by
  intro x
  exact ⟨fun i => ZMod.cast (x i), funext fun i => ZMod.intCast_zmod_cast (x i)⟩

private lemma coordParity_double (d : ℕ) (x : Fin d → ℤ) : coordParity d (x + x) = 0 := by
  funext i
  change ((x i + x i : ℤ) : ZMod 2) = 0
  rw [Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem exists_parity_rep_in_fold {d : ℕ} {A : Set (Fin d → ℤ)}
    (h0 : 0 ∈ A) (hgen : AddSubgroup.closure A = ⊤) (z : Fin d → ZMod 2) :
    ∃ x ∈ kFold d A, coordParity d x = z := by
  classical
  let S : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) (coordParity d '' A)
  have hs : S = ⊤ := by
    have hsub : AddSubgroup.closure A ≤ S.toAddSubgroup.comap (coordParity d) := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := coordParity_surjective d x
    exact hsub (by rw [hgen]; trivial)
  let b := Module.Basis.ofSpan (le_of_eq hs.symm)
  have hcard := Module.finrank_eq_card_basis b
  rw [Module.finrank_fin_fun] at hcard
  let e := Fintype.equivOfCardEq ((Fintype.card_fin d).trans hcard)
  let b' : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2) := b.reindex e.symm
  have hb' (i : Fin d) : ∃ x ∈ A, coordParity d x = b' i := by
    have hb : b' i ∈ Set.range b := ⟨e i, by simp [b']⟩
    exact Module.Basis.ofSpan_subset (le_of_eq hs.symm) hb
  choose u hu hred using hb'
  let v (i : Fin d) := if b'.equivFun z i = 0 then 0 else u i
  have hvA (i : Fin d) : v i ∈ A := by
    by_cases hi : b'.equivFun z i = 0
    · simpa only [v, if_pos hi] using h0
    · simpa only [v, if_neg hi] using hu i
  have hv (i : Fin d) : coordParity d (v i) = b'.equivFun z i • b' i := by
    by_cases hi : b'.equivFun z i = 0
    · simp only [v, if_pos hi, hi, zero_smul, map_zero]
    · have hi' : b'.equivFun z i = 1 := ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _).resolve_left hi
      simpa only [v, if_neg hi, hi', one_smul] using hred i
  refine ⟨∑ i, v i, ⟨v, hvA, rfl⟩, ?_⟩
  rw [map_sum]
  simp_rw [hv]
  exact b'.sum_equivFun z

/-- The parity classes of a generating set provide a rank-dependent lower bound
at the next shifted dyadic scale. -/
theorem fold_card_ge_of_parity {d : ℕ} {A : Set (Fin d → ℤ)} (hA : A.Finite)
    (h0 : 0 ∈ A) (hgen : AddSubgroup.closure A = ⊤) (t : ℕ) :
    2 ^ d * (kFold t A).ncard ≤ (kFold (2 * t + d) A).ncard := by
  classical
  let domain : Set ((Fin d → ZMod 2) × (Fin d → ℤ)) := Set.univ ×ˢ kFold t A
  choose rep hrep hred using exists_parity_rep_in_fold h0 hgen
  let f (p : (Fin d → ZMod 2) × (Fin d → ℤ)) := (p.2 + p.2) + rep p.1
  have hf : Set.MapsTo f domain (kFold (2 * t + d) A) := by
    intro p hp
    have h : p.2 ∈ kFold t A := hp.2
    rw [two_mul, fold_add, fold_add]
    exact ⟨p.2 + p.2, ⟨p.2, h, p.2, h, rfl⟩, rep p.1, hrep p.1, rfl⟩
  have hi : Set.InjOn f domain := by
    intro p _ q _ he
    have hfirst : p.1 = q.1 := by
      have hproject (v : (Fin d → ZMod 2) × (Fin d → ℤ)) : coordParity d (f v) = v.1 := by
        change coordParity d ((v.2 + v.2) + rep v.1) = v.1
        rw [map_add, coordParity_double, zero_add, hred]
      rw [← hproject p, ← hproject q, he]
    have hsecond : p.2 = q.2 := by
      have hh : p.2 + p.2 = q.2 + q.2 := by
        have hh := he
        dsimp [f] at hh
        rw [hfirst] at hh
        exact add_right_cancel hh
      funext i
      have hi := congrFun hh i
      change p.2 i + p.2 i = q.2 i + q.2 i at hi
      omega
    exact Prod.ext hfirst hsecond
  have hc := Set.ncard_le_ncard_of_injOn f hf hi (finite_fold_of_finite hA _)
  have hcard : Fintype.card (ZMod 2) = 2 := by decide
  simpa [domain, Set.ncard_prod, Fintype.card_fun, hcard] using hc


private theorem fold_eq_nsmul {G : Type*} [AddCommMonoid G] (m : ℕ) (A : Set G) :
    kFold m A = m • A := by
  induction m with
  | zero => rw [fold_zero, zero_nsmul]
  | succ m ih => rw [fold_succ, ih, succ_nsmul, add_comm]

private theorem fold_bounded_by_endpoints {L : ℕ} {A : Set ℤ} (hA : A ⊆ Set.Icc 0 L) (m : ℕ) :
    kFold m A ⊆ Set.Icc (0 : ℤ) ((m : ℤ) * L) := by
  rintro _ ⟨f, hf, rfl⟩
  constructor
  · exact Finset.sum_nonneg fun i _ => (hA (hf i)).1
  · calc
      _ ≤ ∑ _ : Fin m, (L : ℤ) := Finset.sum_le_sum fun i _ => (hA (hf i)).2
      _ = _ := by simp [nsmul_eq_mul]

/-- Cover an interval by lifting complete residue classes and using the two
endpoints of the original dense, primitive one-dimensional set. -/
theorem interval_subset_fold_of_density {L m : ℕ} (hL : 0 < L) {A : Set ℤ}
    (hA : A ⊆ Set.Icc 0 L) (h0 : 0 ∈ A) (hLmem : (L : ℤ) ∈ A)
    (hgen : AddSubgroup.closure A = ⊤) (hbudget : 2 * L < m * (A.ncard - 1)) :
    Set.Icc ((m : ℤ) * L) (((m + 1 : ℕ) : ℤ) * L) ⊆ kFold (2 * m + 1) A := by
  classical
  letI : NeZero L := ⟨hL.ne'⟩
  have hAf : A.Finite := (Set.finite_Icc _ _).subset hA
  let U := hAf.toFinset
  let π := Int.castAddHom (ZMod L)
  let B := U.image π
  have hU : (U : Set ℤ) = A := hAf.coe_toFinset
  have hLmem' : (L : ℤ) ∈ U := by rw [← Finset.mem_coe, hU]; exact hLmem
  have hBgen : AddSubgroup.closure (B : Set (ZMod L)) = ⊤ := by
    change AddSubgroup.closure (↑(U.image π) : Set (ZMod L)) = ⊤
    rw [Finset.coe_image, hU, ← π.map_closure, hgen, AddSubgroup.map_top_of_surjective π ZMod.intCast_surjective]
  have h0B : 0 ∈ B := Finset.mem_image.mpr ⟨0, by rwa [← Finset.mem_coe, hU], map_zero _⟩
  have hinj : Set.InjOn π (↑(U.erase (L : ℤ)) : Set ℤ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_erase.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_erase.mp (Finset.mem_coe.mp hy)
    have hAx : x ∈ A := by rw [← hU]; exact hx'.2
    have hAy : y ∈ A := by rw [← hU]; exact hy'.2
    have hxB := hA hAx
    have hyB := hA hAy
    have hh := (ZMod.intCast_eq_intCast_iff' x y L).mp hxy
    rwa [Int.emod_eq_of_lt hxB.1 (lt_of_le_of_ne hxB.2 hx'.1),
      Int.emod_eq_of_lt hyB.1 (lt_of_le_of_ne hyB.2 hy'.1)] at hh
  have hBcard : A.ncard - 1 ≤ B.card := by
    have hcard := Finset.card_le_card (Finset.image_subset_image (f := π) (Finset.erase_subset (L : ℤ) U))
    rw [Finset.card_image_iff.mpr hinj, Finset.card_erase_of_mem hLmem'] at hcard
    rw [Set.ncard_eq_toFinset_card A hAf]
    exact hcard
  have hfull : m • B = Finset.univ := nsmul_eq_univ_of_generation_density h0B hBgen (by
    rw [ZMod.card]
    exact hbudget.trans_le (Nat.mul_le_mul_left m hBcard))
  intro x hx
  have hX : π x ∈ (m • U).image π := by
    rw [Finset.image_nsmul π U m]
    change π x ∈ m • B
    rw [hfull]
    exact Finset.mem_univ _
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hX
  have hy' : y ∈ kFold m A := by
    rw [fold_eq_nsmul, ← hU, ← Finset.coe_nsmul]
    exact hy
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y x L).mp hxy
  have hLZ : (0 : ℤ) < L := by exact_mod_cast hL
  have hyI := fold_bounded_by_endpoints hA m hy'
  have hq₁ : 0 ≤ q := by
    have hnonneg : 0 ≤ x - y := sub_nonneg.mpr (hyI.2.trans hx.1)
    rw [hq] at hnonneg
    exact nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hnonneg) hLZ
  have hq₂ : q ≤ ((m + 1 : ℕ) : ℤ) := by
    have hle : x - y ≤ (((m + 1 : ℕ) : ℤ) * L) := (sub_le_self _ hyI.1).trans hx.2
    rw [hq, mul_comm (L : ℤ) q] at hle
    exact le_of_mul_le_mul_right hle hLZ
  have hqN : q.toNat ≤ m + 1 := by omega
  have hrep : (q : ℤ) * L ∈ kFold q.toNat A := by
    refine ⟨fun _ => (L : ℤ), fun _ => hLmem, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Int.toNat_of_nonneg hq₁]
  have hx' : x ∈ kFold (m + q.toNat) A := by
    rw [fold_add]
    exact ⟨y, hy', q * L, hrep, by linarith [show x - y = q * L by simpa [mul_comm] using hq]⟩
  exact fold_mono_count h0 (by omega) hx'


/-- An interval with dense points and both endpoints present supplies a translated
grid of the same diameter, with a step bounded only by the density parameter. -/
theorem intervalGrid_subset_fold_of_density {L m : ℕ} (hL : 0 < L) {A : Set ℤ}
    (hA : A ⊆ Set.Icc 0 L) (h0 : 0 ∈ A) (hLmem : (L : ℤ) ∈ A)
    (hbudget : 2 * L < m * (A.ncard - 1)) :
    ∃ g q : ℕ, 0 < g ∧ 2 * g < m ∧ L = g * q ∧
      intTranslate ((m : ℤ) * L) ((fun x : ℤ => (g : ℤ) * x) '' Set.Icc 0 (q : ℤ)) ⊆
        kFold (2 * m + 1) A := by
  classical
  let H := AddSubgroup.closure A
  obtain ⟨u, hu⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic H)
  have hspan : AddSubgroup.zmultiples (u : ℤ) = H := by
    change AddSubgroup.zmultiples (H.subtype u) = H
    rw [← AddMonoidHom.map_zmultiples H.subtype u, hu]
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  let g := (u : ℤ).natAbs
  have hH : AddSubgroup.zmultiples (g : ℤ) = H :=
    (Int.zmultiples_natAbs (u : ℤ)).trans hspan
  have hLZ : (0 : ℤ) < L := by exact_mod_cast hL
  have hg : 0 < g := by
    by_contra! h
    have hg0 : g = 0 := by omega
    have hh : (L : ℤ) ∈ AddSubgroup.zmultiples (g : ℤ) := by rw [hH]; exact AddSubgroup.subset_closure hLmem
    simp [hg0] at hh
    omega
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  let μ : ℤ →+ ℤ :=
    { toFun := fun x => (g : ℤ) * x
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hinj : Function.Injective μ := fun _ _ h => mul_left_cancel₀ hgZ.ne' h
  let S := μ ⁻¹' A
  have himage : μ '' S = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxH : x ∈ AddSubgroup.zmultiples (g : ℤ) := by rw [hH]; exact AddSubgroup.subset_closure hx
      obtain ⟨y, hy⟩ := (Int.mem_zmultiples_iff.mp hxH)
      refine ⟨y, ?_, hy.symm⟩
      change μ y ∈ A
      rwa [show μ y = x from hy.symm]
  have hGen : AddSubgroup.closure S = ⊤ := by
    have hm : (AddSubgroup.closure S).map μ = H := by rw [μ.map_closure, himage]
    apply top_unique
    intro x _
    have hx : μ x ∈ H := by
      rw [← hH, Int.mem_zmultiples_iff]
      exact ⟨x, rfl⟩
    have hxmap : μ x ∈ (AddSubgroup.closure S).map μ := by rwa [hm]
    obtain ⟨y, hy, hxy⟩ := AddSubgroup.mem_map.mp hxmap
    exact hinj hxy ▸ hy
  have h0S : (0 : ℤ) ∈ S := by change μ 0 ∈ A; rw [map_zero]; exact h0
  have hLS : (L : ℤ) ∈ μ '' S := by rwa [himage]
  obtain ⟨qz, hqz, hqzL⟩ := hLS
  change (g : ℤ) * qz = L at hqzL
  have hqnon : 0 ≤ qz := by
    have hqmul : (0 : ℤ) ≤ (g : ℤ) * qz := by rw [hqzL]; exact hLZ.le
    exact nonneg_of_mul_nonneg_right hqmul hgZ
  let q := qz.toNat
  have hqZ : (q : ℤ) = qz := Int.toNat_of_nonneg hqnon
  have hfactorZ : (L : ℤ) = (g : ℤ) * q := by simpa only [hqZ] using hqzL.symm
  have hfactor : L = g * q := by exact_mod_cast hfactorZ
  have hq : 0 < q := by
    by_contra! h
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero h
    rw [hq0, mul_zero] at hfactor
    exact hL.ne' hfactor
  have hqS : (q : ℤ) ∈ S := by rwa [hqZ]
  have hbounds : S ⊆ Set.Icc 0 (q : ℤ) := by
    intro x hx
    have hxA := hA hx
    have hnonneg : (0 : ℤ) ≤ g * x := hxA.1
    have hle : (g : ℤ) * x ≤ (g : ℤ) * q := hxA.2.trans_eq hfactorZ
    exact ⟨nonneg_of_mul_nonneg_right hnonneg hgZ, le_of_mul_le_mul_left hle hgZ⟩
  have hcard : S.ncard = A.ncard := by
    rw [← himage]
    exact (hinj.injOn.ncard_image).symm
  have hqcard : S.ncard ≤ q + 1 := by
    refine (Set.ncard_le_ncard hbounds (Set.finite_Icc _ _)).trans ?_
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have hglt : 2 * g < m := by
    have hb := hbudget
    rw [hfactor, ← hcard, ← mul_assoc] at hb
    exact (Nat.mul_lt_mul_right hq).1 (hb.trans_le (Nat.mul_le_mul_left _ (by omega)))
  have hbudget' : 2 * q < m * (S.ncard - 1) := by
    rw [hcard]
    apply lt_of_le_of_lt _ hbudget
    rw [hfactor]
    exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right q hg)
  have hcoverage := interval_subset_fold_of_density hq hbounds h0S hqS hGen hbudget'
  have hsum : μ '' kFold (2 * m + 1) S = kFold (2 * m + 1) A := by
    rw [fold_eq_nsmul, Set.image_nsmul, himage, ← fold_eq_nsmul]
  refine ⟨g, q, hg, hglt, hfactor, ?_⟩
  rintro x ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  rw [← hsum]
  refine ⟨(m : ℤ) * q + j, hcoverage ?_, ?_⟩
  · constructor
    · exact le_add_of_nonneg_right hj.1
    · push_cast
      linarith [hj.2]
  · change (g : ℤ) * ((m : ℤ) * q + j) = (m : ℤ) * L + (g : ℤ) * j
    rw [hfactorZ]
    ring

/-- The short blocks before the last, large-scale properness step of CFP 2.22.
The cardinal profile permits lengths that differ from exact powers of four
by a bounded factor, to retain the residue representatives at each scale. -/
def LongSumsetVariableBlockSeeds : Prop :=
  ∀ β : ℕ, 2 ≤ β →
    ∃ r B n₀ R : ℕ, 0 < R ∧
      ∀ (n : ℕ) (X : Set ℤ), n₀ ≤ n → X ⊆ Set.Ico (0 : ℤ) n → (0 : ℤ) ∈ X →
        ∀ s : ℕ, 0 < s → s ≤ n → n ≤ s ^ β →
          ∃ (Q : GAP) (k limit : ℕ) (length : ℕ → ℕ), Q.IsCentered ∧ Q.rank ≤ r ∧ 0 < k ∧
            2 * (4 ^ B * k) ≤ s ∧
            s ≤ R * 4 ^ limit * (4 ^ B * k) ∧
            (∃ lo hi : Fin Q.rank → ℤ, ∀ j, Q.lo j = (lo j : ℝ) ∧ Q.hi j = (hi j : ℝ)) ∧
            X ⊆ Q.dilateSet (1 / (k : ℝ)) ∧ Q.IsDilateProper (1 / (4 : ℝ) ^ B) ∧
            (∃ z : ℤ, intTranslate z Q.carrier ⊆ kFold (4 ^ B * k) X) ∧
            (∀ i ≤ limit, (4 ^ B * k) * 4 ^ i ≤ length i ∧ length i ≤ 4 * ((4 ^ B * k) * 4 ^ i)) ∧
            (∀ i < limit, 0 < Q.rank →
              (2 * 4 ^ (Q.rank - 1)) * (kFold (length i) X).ncard ≤ (kFold (length (i + 1)) X).ncard)

theorem shortBlocks_of_variableBlockSeeds (hseeds : LongSumsetVariableBlockSeeds) :
    LongSumsetsFromShortBlocks := by
  intro β hβ
  obtain ⟨r, B, n₀, R, hR, hwitness⟩ := hseeds β hβ
  let offset := 2 * B + 1
  let gap := r * 8 * 3 ^ r * 4 ^ (offset * r)
  let C : ℕ := 4 ^ B
  let D : ℕ := R * 4 ^ gap * C ^ 2
  have hC : 0 < C := by positivity
  have hD : 0 < D := by positivity
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hCeq : (C : ℝ) = (4 : ℝ) ^ B := by push_cast [C]; rfl
  refine ⟨r, C, D, n₀, hC, hD, ?_⟩
  intro n X hn hX h0 s hspos hsn hns
  obtain ⟨Q, k, limit, length, hQ, hr, hk, h2, hmax, ⟨lo, hi, hends⟩,
    hcover, hproper, ⟨z, hz⟩, hlen, hgrowth⟩ := hwitness n X hn hX h0 s hspos hsn hns
  refine ⟨Q, k, hQ, hr, hk, h2, ⟨lo, hi, hends⟩, hcover, ?_, z, hz⟩
  by_cases hr0 : Q.rank = 0
  · intro x _ y _ _
    funext j
    have hj := j.isLt
    omega
  let a := 1 / (C : ℝ)
  have ha : 0 < a := by positivity
  have hfirst : Q.IsDilateProper a := by simpa only [a, hCeq] using hproper
  let f := fun i => (kFold (length i) X).ncard
  have hCk : 0 < C * k := Nat.mul_pos hC hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have Hpos (i : ℕ) (hi : i ≤ limit) : 0 < f i := by
    have hf : (kFold (length i) X).Finite := (Set.finite_Icc _ _).subset (kFold_sits_in_interval hX)
    exact (Set.ncard_pos hf).2 ⟨0, fun _ => 0, fun _ => h0, by simp⟩
  have Hgrow (i : ℕ) (hi : i < limit) : (2 * 4 ^ (Q.rank - 1)) * f i ≤ f (i + 1) :=
    hgrowth i hi (Nat.pos_of_ne_zero hr0)
  have Hlower (i : ℕ) (hi : i ≤ limit) :
      (Q.dilateSet ((4 : ℝ) ^ i * a)).ncard ≤ f i := by
    have hiPow : 0 < (4 : ℕ) ^ i := by positivity
    have hipowR : 0 < (4 : ℝ) ^ i := by positivity
    have ha1 : a ≤ 1 := by
      exact (div_le_one hCR).2 (by exact_mod_cast hC)
    have hsmall : (4 : ℝ) ^ i * a ≤ ((4 ^ i : ℕ) : ℝ) := by
      push_cast
      calc
        _ ≤ (4 : ℝ) ^ i * 1 := mul_le_mul_of_nonneg_left ha1 hipowR.le
        _ = _ := by rw [mul_one]
    have hsub : Q.dilateSet ((4 : ℝ) ^ i * a) ⊆ Q.dilateSet ((4 ^ i : ℕ) : ℝ) :=
      Set.image_mono (dilatedPoints_mono hQ (mul_pos hipowR ha) hsmall)
    let m : ℕ := 4 ^ i
    have htranslate : intTranslate ((m : ℤ) * z) (Q.dilateSet ((4 : ℝ) ^ i * a)) ⊆
        kFold ((C * k) * m) X := by
      calc
        _ ⊆ intTranslate ((m : ℤ) * z) (Q.dilateSet (m : ℝ)) := Set.image_mono hsub
        _ ⊆ intTranslate ((m : ℤ) * z) (kFold m Q.carrier) := Set.image_mono
          (dilateSet_subset_fold hQ (fun j => (hends j).1) (fun j => (hends j).2) hiPow)
        _ ⊆ kFold m (intTranslate z Q.carrier) := translate_fold
        _ ⊆ kFold m (kFold (C * k) X) := fold_mono hz
        _ = _ := by rw [← fold_mul m (C * k) X, mul_comm m]
    have hf : (kFold (length i) X).Finite := (Set.finite_Icc _ _).subset (kFold_sits_in_interval hX)
    have hcard := Set.ncard_le_ncard (htranslate.trans (fold_mono_count h0 (hlen i hi).1)) hf
    rwa [intTranslate_ncard] at hcard
  have Hupper (i : ℕ) (hi : i ≤ limit) :
      f i ≤ (Q.dilateSet ((4 : ℝ) ^ (i + offset) * a)).ncard := by
    let upper := 4 * ((C * k) * 4 ^ i)
    have hm : 0 < upper := by positivity
    have hsub := fold_subset_dilateSet (one_div_pos.mpr hkR) hcover hm
    have hscale : (upper : ℝ) * (1 / (k : ℝ)) = (4 : ℝ) ^ (i + offset) * a := by
      push_cast [upper]
      dsimp [offset]
      rw [pow_add, pow_succ, mul_comm 2 B, pow_mul, ← hCeq]
      dsimp [a]
      field_simp
    rw [hscale] at hsub
    exact Set.ncard_le_ncard ((fold_mono_count h0 (hlen i hi).2).trans hsub)
      (dilateSet_finite Q (by positivity))
  have hgap : Q.rank * 8 * 3 ^ (Q.rank - 1) * 4 ^ (offset * (Q.rank - 1)) < 2 ^ gap := by
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    have hrank : Q.rank - 1 ≤ r := (Nat.sub_le _ _).trans hr
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hr)
      (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hrank))
      (Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) (Nat.mul_le_mul_left _ hrank))
  let large := limit - gap
  have hlproper : Q.IsDilateProper ((4 : ℝ) ^ large * a) := by
    by_cases hg : gap ≤ limit
    · exact proper_of_geometric_growth hQ ha hfirst f Hpos Hgrow Hlower Hupper hgap
        (Nat.sub_add_cancel hg).le
    · have hlarge : large = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hg)
      simpa [hlarge] using hfirst
  have hsmax' : (s : ℝ) ≤ (4 : ℝ) ^ large * ((D : ℝ) * k) / (C : ℝ) := by
    have hcompare : limit ≤ large + gap := by dsimp [large]; omega
    have hsNat := hmax.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) hcompare)))
    have hsReal : (s : ℝ) ≤ (R : ℝ) * (4 : ℝ) ^ (large + gap) * ((C : ℝ) * k) := by
      exact_mod_cast hsNat
    apply hsReal.trans
    rw [pow_add]
    push_cast [D]
    apply le_of_eq
    field_simp
  refine hlproper.mono (dilatedPoints_mono hQ (by positivity) ?_)
  dsimp [a]
  apply (div_le_iff₀ (show 0 < (D : ℝ) * k by positivity)).2
  calc
    _ ≤ (4 : ℝ) ^ large * ((D : ℝ) * k) / (C : ℝ) := hsmax'
    _ = _ := by simp only [div_eq_mul_inv, one_mul]; ring


/-- Consecutive powers of two with a fixed number of spare summands. -/
noncomputable def shiftedFoldCard (R : ℕ) (X : Set ℤ) (j : ℕ) : ℕ := (kFold (2 ^ j - R) X).ncard

/-- Choose a scale with the smallest dyadic growth threshold. The fixed subtraction
leaves `R` summands available in the next fold for parity representatives. -/
theorem exists_shifted_dyadic_growth (β B T R : ℕ) :
    ∃ s₀ : ℕ, ∀ (n s : ℕ) (X : Set ℤ), s₀ ≤ s → s ≤ n → n ≤ s ^ β →
      X ⊆ Set.Ico (0 : ℤ) n → (0 : ℤ) ∈ X →
      let horizon := Nat.log 2 s - B
      ∃ d y : ℕ, d ≤ β + 2 ∧ T ≤ y ∧ y < horizon ∧
        2 * shiftedFoldCard R X (y + 1) ≤ 3 * 2 ^ d * shiftedFoldCard R X y ∧
        ∀ j, T ≤ j → j < horizon → 0 < d →
          3 * 2 ^ (d - 1) * shiftedFoldCard R X j < 2 * shiftedFoldCard R X (j + 1) := by
  classical
  let M := T + 2 + (B + T + 1) * β
  refine ⟨2 ^ (B + T + M), ?_⟩
  intro n s X hs hsn hn hX hzero
  let horizon := Nat.log 2 s - B
  let m := horizon - T
  have hspos : 0 < s := (pow_pos Nat.zero_lt_two _).trans_le hs
  have hnpos := hspos.trans_le hsn
  have hlog := Nat.le_log_of_pow_le Nat.one_lt_two hs
  have hm : M ≤ m := by dsimp [m, horizon]; omega
  have hTm : T + m = horizon := by dsimp [m, horizon]; omega
  have hmLog : B + T + m = Nat.log 2 s := by dsimp [m, horizon]; omega
  have hsUpper : s < 2 ^ (B + T + m + 1) := by
    rw [hmLog]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two s
  let f := shiftedFoldCard R X
  have hf₀ : 1 ≤ f T := by
    apply (Set.ncard_pos ((Set.finite_Icc (0 : ℤ) _).subset (kFold_sits_in_interval hX))).mpr
    exact ⟨0, fun _ => 0, fun _ => hzero, by simp⟩
  have hslow : ∃ y, T ≤ y ∧ y < horizon ∧ f (y + 1) ≤ 2 ^ (β + 2) * f y := by
    by_contra hno
    push Not at hno
    have hnext : ∀ j < m, 2 ^ (β + 2) * f (T + j) ≤ f (T + (j + 1)) := by
      intro j hj
      exact (hno (T + j) (Nat.le_add_right T j) (by omega)).le
    have hmin : ∀ j ≤ m, 2 ^ (j * (β + 2)) ≤ f (T + j) := by
      intro j
      induction j with
      | zero => simpa using hf₀
      | succ j ih =>
        intro hj
        have hj' : j < m := by omega
        calc
          _ = 2 ^ (β + 2) * 2 ^ (j * (β + 2)) := by rw [Nat.succ_mul, pow_add, mul_comm]
          _ ≤ 2 ^ (β + 2) * f (T + j) := Nat.mul_le_mul_left _ (ih hj'.le)
          _ ≤ _ := hnext j hj'
    have hnBound : n ≤ 2 ^ ((B + T + m + 1) * β) := by
      rw [pow_mul]
      exact hn.trans (Nat.pow_le_pow_left hsUpper.le _)
    have hmax : f (T + m) ≤ 2 ^ (T + m + 1 + (B + T + m + 1) * β) := by
      calc
        _ ≤ (2 ^ (T + m) - R) * n + 1 := kFold_interval_card_bound hX
        _ ≤ 2 ^ (T + m) * n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
        _ ≤ 2 ^ (T + m + 1) * n := by
          rw [pow_succ, mul_right_comm]
          have hpos := Nat.mul_pos (pow_pos Nat.zero_lt_two (T + m)) hnpos
          omega
        _ ≤ _ := by
          rw [pow_add 2 (T + m + 1) ((B + T + m + 1) * β)]
          exact Nat.mul_le_mul_left _ hnBound
    have he : T + m + 1 + (B + T + m + 1) * β < m * (β + 2) := by
      dsimp [M] at hm
      nlinarith
    exact ((hmin m le_rfl).trans hmax).not_gt (Nat.pow_lt_pow_right Nat.one_lt_two he)
  let hasScale (d : ℕ) := ∃ y, T ≤ y ∧ y < horizon ∧ 2 * f (y + 1) ≤ 3 * 2 ^ d * f y
  have hcap : hasScale (β + 2) := by
    obtain ⟨y, hy, hyh, hs⟩ := hslow
    refine ⟨y, hy, hyh, ?_⟩
    have hmove := Nat.mul_le_mul_left 2 hs
    calc
      _ ≤ 2 * (2 ^ (β + 2) * f y) := hmove
      _ ≤ 3 * 2 ^ (β + 2) * f y := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  have hfound : ∃ d, hasScale d := ⟨β + 2, hcap⟩
  let d := Nat.find hfound
  obtain ⟨y, hy, hyh, hySlow⟩ := Nat.find_spec hfound
  refine ⟨d, y, Nat.find_min' hfound hcap, hy, hyh, hySlow, ?_⟩
  intro j hj hjh hd
  have hp : ¬hasScale (d - 1) := Nat.find_min hfound (by omega)
  exact lt_of_not_ge (fun hc => hp ⟨j, hj, hjh, hc⟩)

private lemma shiftedPairGrowth {d x y z : ℕ}
    (h₁ : 3 * 2 ^ (d - 1) * x ≤ 2 * y) (h₂ : 3 * 2 ^ (d - 1) * y ≤ 2 * z) :
    2 * 4 ^ (d - 1) * x ≤ z := by
  let b := 2 ^ (d - 1)
  have hsq : b ^ 2 = 4 ^ (d - 1) := by
    dsimp [b]
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  rw [← hsq]
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < (4 : ℕ))).mp
  calc
    _ ≤ 9 * b ^ 2 * x := by
      have h : (8 : ℕ) ≤ 9 := by decide
      have hh := Nat.mul_le_mul_right (b ^ 2 * x) h
      convert hh using 1 <;> ring
    _ = (3 * b) * (3 * b * x) := by ring
    _ ≤ (3 * b) * (2 * y) := Nat.mul_le_mul_left _ h₁
    _ = 2 * (3 * b * y) := by ring
    _ ≤ 2 * (2 * z) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

private lemma shifted_length_eq {R y B : ℕ} (k : ℕ) (hk : k + R = 2 ^ (y + 1)) (i : ℕ) :
    2 ^ (y + 1 + 2 * B + 2 * i) = (4 ^ B * 4 ^ i) * (k + R) := by
  rw [hk, pow_add, pow_add, pow_mul, pow_mul]
  ring

private lemma shifted_length_bounds {R y B : ℕ} (k : ℕ) (hk : k + R = 2 ^ (y + 1))
    (hR : R ≤ k) (i : ℕ) :
    (4 ^ B * k) * 4 ^ i ≤ 2 ^ (y + 1 + 2 * B + 2 * i) - R ∧
      2 ^ (y + 1 + 2 * B + 2 * i) - R ≤ 4 * ((4 ^ B * k) * 4 ^ i) := by
  let p := 4 ^ B * 4 ^ i
  have hp : 1 ≤ p := Nat.succ_le_of_lt (by dsimp [p]; positivity)
  have hp' : R ≤ p * R := by simpa using Nat.mul_le_mul_right R hp
  have hmem := Nat.mul_le_mul_left p hR
  have hproduct : (4 ^ B * k) * 4 ^ i = p * k := by dsimp [p]; ring
  rw [shifted_length_eq k hk i, hproduct]
  change p * k ≤ p * (k + R) - R ∧ p * (k + R) - R ≤ 4 * (p * k)
  rw [mul_add]
  omega

private lemma shifted_horizon_bound {s cut horizon y B R : ℕ}
    (hlog : cut + horizon = Nat.log 2 s) (k : ℕ) (hk : k + R = 2 ^ (y + 1)) (hR : R ≤ k) :
    let start := y + 1 + 2 * B
    let limit := (horizon - start) / 2
    s ≤ 2 ^ (cut + 3) * 4 ^ limit * (4 ^ B * k) := by
  let start := y + 1 + 2 * B
  let limit := (horizon - start) / 2
  have hb : horizon ≤ start + 2 * limit + 1 := by dsimp [limit]; omega
  calc
    s ≤ 2 ^ (Nat.log 2 s + 1) := (Nat.lt_pow_succ_log_self (by decide) s).le
    _ ≤ 2 ^ (cut + 2 + (start + 2 * limit)) := by
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      rw [← hlog]
      omega
    _ = 2 ^ (cut + 2) * ((4 ^ B * 4 ^ limit) * (k + R)) := by
      rw [pow_add, shifted_length_eq k hk limit]
    _ ≤ 2 ^ (cut + 2) * ((4 ^ B * 4 ^ limit) * (2 * k)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [show cut + 3 = (cut + 2) + 1 by omega, pow_succ]; ring


/-- Remove all coordinates in which points of the contracted box are forced
to have coefficient zero. The smaller box keeps the original properness. -/
theorem exists_thick_box {P : GAP} (hP : P.IsCentered) (hproper : P.IsDilateProper 2)
    {k : ℕ} (hk : 0 < k) {X : Set ℤ} (hX : X ⊆ P.dilateSet (1 / (k : ℝ))) :
    ∃ Q : GAP, Q.IsCentered ∧ Q.rank ≤ P.rank ∧ Q.IsDilateProper 2 ∧ Q.carrier ⊆ P.carrier ∧
      X ⊆ Q.dilateSet (1 / (k : ℝ)) ∧ (∀ i, (k : ℝ) ≤ Q.hi i - Q.lo i) ∧
      ((∃ lo hi : Fin P.rank → ℤ, ∀ i, P.lo i = (lo i : ℝ) ∧ P.hi i = (hi i : ℝ)) →
        ∃ lo hi : Fin Q.rank → ℤ, ∀ i, Q.lo i = (lo i : ℝ) ∧ Q.hi i = (hi i : ℝ)) := by
  classical
  let active := (Finset.univ : Finset (Fin P.rank)).filter (fun i => (k : ℝ) ≤ P.hi i - P.lo i)
  have hactive {i : Fin P.rank} : i ∈ active ↔ (k : ℝ) ≤ P.hi i - P.lo i := by simp [active]
  let e : active ≃ Fin active.card := Finset.equivFin active
  let project (v : Fin P.rank → ℤ) (i : Fin active.card) := v (e.symm i).val
  let extend : (Fin active.card → ℤ) →+ (Fin P.rank → ℤ) :=
    { toFun := fun v i => if hi : i ∈ active then v (e ⟨i, hi⟩) else 0
      map_zero' := by funext i; by_cases hi : i ∈ active <;> simp [hi]
      map_add' := by intro v w; funext i; by_cases hi : i ∈ active <;> simp [hi] }
  have hval (v : Fin active.card → ℤ) (i : Fin active.card) :
      extend v (e.symm i).val = v i := by
    change (if hi : (e.symm i).val ∈ active then v (e ⟨_, hi⟩) else 0) = _
    rw [dif_pos (e.symm i).property]
    simp
  have hinj : Function.Injective extend := by
    intro v w he
    funext i
    have hi := congrFun he (e.symm i).val
    rw [hval, hval] at hi
    exact hi
  let Q : GAP :=
    { rank := active.card
      base := 0
      lo := fun i => P.lo (e.symm i).val
      hi := fun i => P.hi (e.symm i).val
      ρ := P.ρ.comp extend }
  have hQ : Q.IsCentered := ⟨rfl, fun i => hP.2 (e.symm i).val⟩
  have hr : Q.rank ≤ P.rank := by
    have h : active.card ≤ (Finset.univ : Finset (Fin P.rank)).card := Finset.card_filter_le _ _
    simpa [Q] using h
  have hboxes {a : ℝ} (ha : 0 < a) {x : Fin Q.rank → ℤ}
      (hx : x ∈ Q.dilatedPoints a) : extend x ∈ P.dilatedPoints a := by
    rw [box_coord ha] at hx ⊢
    intro i
    by_cases hi : i ∈ active
    · have hprev := hx (e ⟨i, hi⟩)
      simpa [Q, extend, hi] using hprev
    · have hzero : extend x i = 0 := by change dite (i ∈ active) _ _ = _; rw [dif_neg hi]
      rw [hzero, Int.cast_zero]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos ha.le (hP.2 i).1, mul_nonneg ha.le (hP.2 i).2⟩
  have hproperQ : Q.IsDilateProper 2 := by
    intro x hx y hy he
    apply hinj
    exact hproper (hboxes (by norm_num) hx) (hboxes (by norm_num) hy) he
  have hcar : Q.carrier ⊆ P.carrier := by
    rintro x ⟨v, hv, rfl⟩
    exact ⟨extend v, hboxes one_pos hv, by simp [Q, hP.1]⟩
  have hkR : (k : ℝ) > 0 := by exact_mod_cast hk
  refine ⟨Q, hQ, hr, hproperQ, hcar, ?_, fun i => hactive.mp (e.symm i).property, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hX hx
    have hpos := one_div_pos.mpr hkR
    have hzero (i : Fin P.rank) (hi : i ∉ active) : v i = 0 := by
      have hwidth : P.hi i - P.lo i < k := lt_of_not_ge (fun h => hi (hactive.mpr h))
      have hvb := (box_coord hpos).mp hv i
      have hvl : P.lo i ≤ (v i : ℝ) * k :=
        (div_le_iff₀ hkR).mp (by simpa only [one_div_mul_eq_div] using hvb.1)
      have hvu : (v i : ℝ) * k ≤ P.hi i :=
        (le_div_iff₀ hkR).mp (by simpa only [one_div_mul_eq_div] using hvb.2)
      have hlo : -(k : ℝ) < P.lo i := by linarith [(hP.2 i).2]
      have hhi : P.hi i < (k : ℝ) := by linarith [(hP.2 i).1]
      have hv₁ : -1 < (v i : ℝ) := by
        apply (lt_of_mul_lt_mul_right _ hkR.le)
        simpa using hlo.trans_le hvl
      have hv₂ : (v i : ℝ) < 1 := by
        apply (lt_of_mul_lt_mul_right _ hkR.le)
        simpa using hvu.trans_lt hhi
      have h1 : (-1 : ℤ) < v i := by exact_mod_cast hv₁
      have h2 : v i < (1 : ℤ) := by exact_mod_cast hv₂
      omega
    have hrestore : extend (project v) = v := by
      funext i
      change (if hi : i ∈ active then project v (e ⟨i, hi⟩) else 0) = _
      split_ifs with hi
      · simp [project]
      · exact (hzero i hi).symm
    refine ⟨project v, (box_coord hpos).mpr (fun i => ?_), ?_⟩
    · exact (box_coord hpos).mp hv (e.symm i).val
    · exact congrArg P.ρ hrestore
  · rintro ⟨lo, hi, hEnd⟩
    exact ⟨fun i => lo (e.symm i).val, fun i => hi (e.symm i).val, fun i => hEnd (e.symm i).val⟩

/-- Lift the original set to the contracted coefficient box. At every shorter
length the lift is compatible with summation and the proper progression's cardinality. -/
theorem exists_coeff_lift {P : GAP} (hP : P.IsCentered) (hproper : P.IsDilateProper 1)
    {k : ℕ} (hk : 0 < k) {X : Set ℤ} (hX : X ⊆ P.dilateSet (1 / (k : ℝ))) (hzero : 0 ∈ X) :
    ∃ A : Set (Fin P.rank → ℤ), A.Finite ∧ 0 ∈ A ∧ A ⊆ P.dilatedPoints (1 / (k : ℝ)) ∧
      P.ρ '' A = X ∧ ∀ m ≤ k, kFold m A ⊆ P.dilatedPoints 1 ∧
        P.ρ '' kFold m A = kFold m X ∧ (kFold m A).ncard = (kFold m X).ncard := by
  let A := {v ∈ P.dilatedPoints (1 / (k : ℝ)) | P.ρ v ∈ X}
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 0 < 1 / (k : ℝ) := one_div_pos.mpr hkR
  have hA : A.Finite := by
    apply Set.Finite.subset _ (fun _ h => h.1)
    rw [dilatedPoints_eq_integerBox P ha]
    exact integerBox_finite _ _
  have hzeroA : 0 ∈ A := by
    constructor
    · apply (box_coord ha).mpr
      intro i
      simpa only [Pi.zero_apply, Int.cast_zero] using
        And.intro (mul_nonpos_of_nonneg_of_nonpos ha.le (hP.2 i).1) (mul_nonneg ha.le (hP.2 i).2)
    · simpa using hzero
  have himage : P.ρ '' A = X := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro x hx
      obtain ⟨v, hv, he⟩ := hX hx
      exact ⟨v, ⟨hv, by simpa only [he] using hx⟩, he⟩
  refine ⟨A, hA, hzeroA, fun _ h => h.1, himage, ?_⟩
  intro m hm
  have hsum : P.ρ '' kFold m A = kFold m X := by
    rw [fold_eq_nsmul, Set.image_nsmul, himage, ← fold_eq_nsmul]
  have hbox : kFold m A ⊆ P.dilatedPoints 1 := by
    by_cases hz : m = 0
    · subst m
      rw [fold_zero]
      intro x hx
      have hx0 : x = 0 := by simpa using hx
      subst x
      exact coeff_zero hP
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hz
      have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
      have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hm
      have hscale : (m : ℝ) * (1 / (k : ℝ)) ≤ 1 := by rw [mul_one_div]; exact (div_le_one hkR).mpr hmkR
      intro x hx
      apply dilatedPoints_mono hP (mul_pos hmR ha) hscale
      rcases hx with ⟨f, hf, rfl⟩
      apply (box_coord (mul_pos hmR ha)).mpr
      intro j
      rw [Finset.sum_apply, Int.cast_sum]
      have hlo : (∑ _ : Fin m, (1 / (k : ℝ)) * P.lo j) = (m : ℝ) * (1 / (k : ℝ)) * P.lo j := by
        simp [nsmul_eq_mul, mul_assoc]
      have hhi : (∑ _ : Fin m, (1 / (k : ℝ)) * P.hi j) = (m : ℝ) * (1 / (k : ℝ)) * P.hi j := by
        simp [nsmul_eq_mul, mul_assoc]
      rw [← hlo, ← hhi]
      exact ⟨Finset.sum_le_sum fun i _ => ((box_coord ha).mp ((hf i).1) j).1,
        Finset.sum_le_sum fun i _ => ((box_coord ha).mp ((hf i).1) j).2⟩
  exact ⟨hbox, hsum, (hproper.mono hbox).ncard_image.symm.trans (congrArg Set.ncard hsum)⟩


/-- A dense set of integer points has a dense fiber parallel to every coordinate axis. -/
theorem exists_dense_axis_fiber {d K : ℕ} {lo hi : Fin d → ℤ} {A : Set (Fin d → ℤ)}
    (hc : ∀ i, lo i ≤ 0 ∧ 0 ≤ hi i) (hA : A ⊆ integerBox lo hi)
    (hdense : (integerBox lo hi).ncard ≤ K * A.ncard) (i : Fin d) :
    ∃ b : Fin d → ℤ, b ∈ integerBox lo hi ∧ b i = 0 ∧
      (hi i + 1 - lo i).toNat ≤ K * {x : ℤ | Function.update b i x ∈ A}.ncard := by
  classical
  let base := integerBox (Function.update lo i 0) (Function.update hi i 0)
  have hbase : base.Finite := integerBox_finite _ _
  have hAfinite : A.Finite := (integerBox_finite _ _).subset hA
  let Z := hbase.toFinset
  let S := hAfinite.toFinset
  let slice (b : Fin d → ℤ) := S.filter (fun x => Function.update x i 0 = b)
  have hz : 0 ∈ Z := by
    apply hbase.mem_toFinset.mpr
    apply mem_integerBox.mpr
    intro j
    by_cases hji : j = i
    · subst j; simp
    · simpa only [Function.update_of_ne hji, Pi.zero_apply] using hc j
  have htoBase : ∀ x ∈ S, Function.update x i 0 ∈ Z := by
    intro x hx
    apply hbase.mem_toFinset.mpr
    apply mem_integerBox.mpr
    intro j
    by_cases hji : j = i
    · subst j; simp
    · simpa only [Function.update_of_ne hji] using
        (mem_integerBox.mp (hA (hAfinite.mem_toFinset.mp hx)) j)
  obtain ⟨b, hb, hbmax⟩ := Z.exists_max_image (fun b => (slice b).card) ⟨0, hz⟩
  have hbBase := mem_integerBox.mp (hbase.mem_toFinset.mp hb)
  have hbi : b i = 0 := by
    have h := hbBase i
    simp only [Function.update_self] at h
    exact le_antisymm h.2 h.1
  have hbBox : b ∈ integerBox lo hi := by
    apply mem_integerBox.mpr
    intro j
    by_cases hji : j = i
    · subst j; simpa only [hbi] using hc i
    · simpa only [Function.update_of_ne hji] using hbBase j
  have hvolume : (integerBox lo hi).ncard = base.ncard * (hi i + 1 - lo i).toNat := by
    let w := fun j => (hi j + 1 - lo j).toNat
    let w' := fun j => (Function.update hi i 0 j + 1 - Function.update lo i 0 j).toNat
    have hmem := Finset.mem_univ i
    have heq : (∏ j, w' j) = ∏ j ∈ Finset.univ.erase i, w j := by
      rw [← Finset.prod_erase_mul Finset.univ w' hmem]
      have hi' : w' i = 1 := by simp [w']
      rw [hi', mul_one]
      apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp only [w', w, Function.update_of_ne hji]
    unfold base
    rw [integerBox_ncard, integerBox_ncard]
    change (∏ j, w j) = (∏ j, w' j) * w i
    rw [heq, Finset.prod_erase_mul Finset.univ w hmem]
  have hsum : S.card ≤ Z.card * (slice b).card := by
    calc
      _ = ∑ z ∈ Z, (slice z).card := Finset.card_eq_sum_card_fiberwise htoBase
      _ ≤ ∑ _ ∈ Z, (slice b).card := Finset.sum_le_sum fun z hz => hbmax z hz
      _ = _ := by simp
  have hbound : (hi i + 1 - lo i).toNat ≤ K * (slice b).card := by
    have hZpos : 0 < Z.card := Finset.card_pos.mpr ⟨0, hz⟩
    apply (Nat.mul_le_mul_left_iff hZpos).mp
    rw [← Set.ncard_eq_toFinset_card base hbase, ← hvolume]
    calc
      _ ≤ K * A.ncard := hdense
      _ ≤ K * (Z.card * (slice b).card) := Nat.mul_le_mul_left K (by
        rw [Set.ncard_eq_toFinset_card A hAfinite]; exact hsum)
      _ = _ := by
        rw [Set.ncard_eq_toFinset_card base hbase]
        change K * (Z.card * (slice b).card) = Z.card * (K * (slice b).card)
        ring
  let F := {x : ℤ | Function.update b i x ∈ A}
  have hFbounds : F ⊆ Set.Icc (lo i) (hi i) := by
    intro x hx
    simpa using mem_integerBox.mp (hA hx) i
  have hFfinite : F.Finite := (Set.finite_Icc _ _).subset hFbounds
  have hrecover {x : Fin d → ℤ} (hx : x ∈ slice b) : Function.update b i (x i) = x := by
    have hx' := (Finset.mem_filter.mp hx).2
    rw [← hx']
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Function.update_of_ne hji]
  have hproj : (slice b).card ≤ F.ncard := by
    have hMaps : Set.MapsTo (fun x : Fin d → ℤ => x i) ↑(slice b) F := by
      intro x hx
      change Function.update b i (x i) ∈ A
      rw [hrecover hx]
      exact hAfinite.mem_toFinset.mp (Finset.mem_filter.mp hx).1
    have hInj : Set.InjOn (fun x : Fin d → ℤ => x i) ↑(slice b) := by
      intro x hx y hy he
      exact (hrecover hx).symm.trans ((congrArg (Function.update b i) he).trans (hrecover hy))
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard_of_injOn _ hMaps hInj hFfinite
  exact ⟨b, hbBox, hbi, hbound.trans (Nat.mul_le_mul_left K hproj)⟩


private theorem int_subgroup_has_pos_generator (H : AddSubgroup ℤ) {z : ℤ}
    (hz : 0 < z) (hmem : z ∈ H) : ∃ g : ℤ, 0 < g ∧ H = AddSubgroup.zmultiples g := by
  obtain ⟨u, hu⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic H)
  have hspan : AddSubgroup.zmultiples (H.subtype u) = H := by
    rw [← AddMonoidHom.map_zmultiples H.subtype u, hu]
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  let g := ((u : ℤ).natAbs : ℤ)
  have hgH : AddSubgroup.zmultiples g = H := (Int.zmultiples_natAbs (u : ℤ)).trans hspan
  have hg : 0 < g := by
    by_contra! h
    have hz' : z ∈ AddSubgroup.zmultiples g := by rwa [hgH]
    have hg0 : (0 : ℤ) ≤ g := Int.natCast_nonneg _
    have he : g = 0 := le_antisymm h hg0
    simp [he] at hz'
    omega
  exact ⟨g, hg, hgH.symm⟩

private def consZeroHom (d : ℕ) : (Fin d → ℤ) →+ (Fin (d + 1) → ℤ) where
  toFun := fun x => Fin.cons (α := fun _ => ℤ) 0 x
  map_zero' := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.zero_apply]
    · simp only [Fin.cons_succ, Pi.zero_apply]
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Pi.add_apply, add_zero]
    · simp only [Pi.add_apply, Fin.cons_succ]

private def headHom (d : ℕ) : (Fin (d + 1) → ℤ) →+ ℤ where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem consZero_single (d : ℕ) (i : Fin d) (a : ℤ) :
    consZeroHom d (Pi.single i a) = Pi.single i.succ a := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [consZeroHom, Pi.single_apply]
  · simp [consZeroHom, Pi.single_apply]

/-- A subgroup containing bounded axial multiples has coordinates that are
uniformly bounded in both directions on boxes ordered by width. -/
theorem exists_bounded_lattice_coordinates (d K : ℕ) (H : AddSubgroup (Fin d → ℤ))
    (axes : ∀ i, ∃ g : ℤ, 0 < g ∧ g ≤ K ∧ Pi.single i g ∈ H) :
    ∃ f : (Fin d → ℤ) →+ (Fin d → ℤ), Function.Injective f ∧ Set.range f = (H : Set _) ∧
      (∀ (W : Fin d → ℤ), Monotone W → ∀ x : Fin d → ℤ, (∀ i, |x i| ≤ W i) →
        ∀ i, |f x i| ≤ ((K : ℤ) + 1) ^ d * W i) ∧
      (∀ (W : Fin d → ℤ), Monotone W → ∀ x ∈ H, (∀ i, |x i| ≤ W i) →
        ∃ y : Fin d → ℤ, f y = x ∧ ∀ i, |y i| ≤ ((K : ℤ) + 1) ^ d * W i) := by
  classical
  induction d with
  | zero =>
    refine ⟨AddMonoidHom.id _, fun _ _ h => h, ?_, ?_, ?_⟩
    · ext x
      have hx : x = 0 := Subsingleton.elim _ _
      subst x
      exact ⟨fun _ => H.zero_mem, fun _ => ⟨0, rfl⟩⟩
    · exact fun _ _ _ _ i => Fin.elim0 i
    · exact fun _ _ x _ _ => ⟨x, rfl, fun i => Fin.elim0 i⟩
  | succ d ih =>
    choose g hg hKg hgH using axes
    let head := headHom d
    have hhead : g 0 ∈ H.map head := ⟨Pi.single 0 (g 0), hgH 0, by simp [head, headHom]⟩
    obtain ⟨p, hp, hpH⟩ := int_subgroup_has_pos_generator (H.map head) (hg 0) hhead
    have hpK : p ≤ (K : ℤ) := by
      have hdiv : p ∣ g 0 := Int.mem_zmultiples_iff.mp (hpH ▸ hhead)
      exact (Int.le_of_dvd (hg 0) hdiv).trans (hKg 0)
    have hpMem : p ∈ H.map head := by rw [hpH, Int.mem_zmultiples_iff]
    obtain ⟨u, hu, hu0⟩ := AddSubgroup.mem_map.mp hpMem
    let T := consZeroHom d
    let H' := H.comap T
    have haxes (i : Fin d) : ∃ q : ℤ, 0 < q ∧ q ≤ K ∧ Pi.single i q ∈ H' := by
      refine ⟨g i.succ, hg i.succ, hKg i.succ, ?_⟩
      change T (Pi.single i (g i.succ)) ∈ H
      rw [consZero_single]
      exact hgH i.succ
    obtain ⟨F, hFinj, hFimage, hForward, hBackward⟩ := ih H' haxes
    let v := u - ∑ i : Fin d, (u i.succ / g i.succ) • Pi.single i.succ (g i.succ)
    have hvH : v ∈ H := H.sub_mem hu (H.sum_mem (fun i _ => H.zsmul_mem (hgH i.succ) _))
    have hv0 : v 0 = p := by
      simp [v, Finset.sum_apply, Pi.single_apply, show u 0 = p from hu0]
    have hvTail (i : Fin d) : v i.succ = u i.succ % g i.succ := by
      have hcalc := Int.emod_add_ediv_mul (u i.succ) (g i.succ)
      simp [v, Finset.sum_apply, Pi.single_apply, zsmul_eq_mul]
      omega
    have hvb (i : Fin (d + 1)) : |v i| ≤ (K : ℤ) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hv0, abs_of_pos hp] using hpK
      · rw [hvTail, abs_of_nonneg (Int.emod_nonneg _ (hg j.succ).ne')]
        exact (Int.emod_lt_of_pos _ (hg j.succ)).le.trans (hKg j.succ)
    let f : (Fin (d + 1) → ℤ) →+ (Fin (d + 1) → ℤ) :=
      { toFun := fun x => (x 0) • v + T (F (Fin.tail x))
        map_zero' := by
          have htail : Fin.tail (0 : Fin (d + 1) → ℤ) = 0 := rfl
          simp [htail]
        map_add' := by
          intro x y
          have htail : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
          simp only [Pi.add_apply, htail, add_zsmul, map_add]
          abel }
    have hMemF (x : Fin d → ℤ) : T (F x) ∈ H := by
      change F x ∈ H'
      rw [← SetLike.mem_coe, ← hFimage]
      exact ⟨x, rfl⟩
    have hMemf (x : Fin (d + 1) → ℤ) : f x ∈ H := H.add_mem (H.zsmul_mem hvH _) (hMemF _)
    have hf0 (x : Fin (d + 1) → ℤ) : f x 0 = x 0 * p := by simp [f, T, consZeroHom, hv0, zsmul_eq_mul]
    have hfSucc (x : Fin (d + 1) → ℤ) (i : Fin d) :
        f x i.succ = x 0 * v i.succ + F (Fin.tail x) i := by simp [f, T, consZeroHom, zsmul_eq_mul]
    have hinj : Function.Injective f := by
      intro x y he
      have hprod := congrFun he 0
      rw [hf0, hf0] at hprod
      have h0 := mul_right_cancel₀ hp.ne' hprod
      have htail : Fin.tail x = Fin.tail y := by
        apply hFinj
        funext i
        have hprod' := congrFun he i.succ
        rw [hfSucc, hfSucc, h0] at hprod'
        exact add_left_cancel hprod'
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, htail]
    have hsplit (x : Fin (d + 1) → ℤ) (hx : x ∈ H) :
        ∃ a : ℤ, x 0 = p * a ∧ Fin.tail (x - a • v) ∈ H' := by
      have hxhead : x 0 ∈ H.map head := ⟨x, hx, rfl⟩
      rw [hpH, Int.mem_zmultiples_iff] at hxhead
      obtain ⟨a, ha⟩ := hxhead
      refine ⟨a, ha, ?_⟩
      let z := x - a • v
      have hz0 : z 0 = 0 := by simp [z, ha, hv0, zsmul_eq_mul, mul_comm]
      change T (Fin.tail z) ∈ H
      have hz : T (Fin.tail z) = z := by
        change Fin.cons 0 (Fin.tail z) = z
        rw [← hz0, Fin.cons_self_tail]
      rw [hz]
      exact H.sub_mem hx (H.zsmul_mem hvH a)
    have hassemble (x : Fin (d + 1) → ℤ) (a : ℤ) (ha : x 0 = p * a) {y : Fin d → ℤ}
        (hy : F y = Fin.tail (x - a • v)) : f (Fin.cons a y) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hf0, Fin.cons_zero, ha, mul_comm]
      · rw [hfSucc, Fin.cons_zero, Fin.tail_cons, hy]
        have hmul : (a • v) j.succ = a * v j.succ := by
          rw [Pi.smul_apply]
          exact zsmul_eq_mul _ _
        change a * v j.succ + (x - a • v) j.succ = x j.succ
        rw [Pi.sub_apply, hmul]
        ring
    refine ⟨f, hinj, ?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact hMemf y
      · intro hx
        obtain ⟨a, ha, htail⟩ := hsplit x hx
        have hy : Fin.tail (x - a • v) ∈ Set.range F := by rw [hFimage]; exact htail
        obtain ⟨y, hy⟩ := hy
        exact ⟨Fin.cons a y, hassemble x a ha hy⟩
    · intro W hW x hx i
      have hWt : Monotone (Fin.tail W) := fun a b hab => hW (Fin.succ_le_succ_iff.mpr hab)
      have hWt0 (j : Fin (d + 1)) : W 0 ≤ W j := hW (Fin.zero_le j)
      have hnn (j : Fin (d + 1)) : 0 ≤ W j := (abs_nonneg _).trans (hx j)
      have hK : (1 : ℤ) ≤ (K : ℤ) + 1 := le_add_of_nonneg_left (Int.natCast_nonneg K)
      let c : ℤ := ((K : ℤ) + 1) ^ d
      have hc : 1 ≤ c := one_le_pow₀ hK
      have hfactor : (K : ℤ) + c ≤ ((K : ℤ) + 1) * c := by nlinarith
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hf0, abs_mul, abs_of_pos hp, pow_succ']
        have h1 := mul_le_mul (hx 0) hpK hp.le (hnn 0)
        have h2 := mul_le_mul_of_nonneg_right hfactor (hnn 0)
        have h3 := mul_nonneg (hnn 0) (show (0 : ℤ) ≤ c from (by omega))
        change |x 0| * p ≤ ((K : ℤ) + 1) * c * W 0
        nlinarith
      · rw [hfSucc, pow_succ']
        have hv0 := mul_le_mul ((hx 0).trans (hWt0 j.succ)) (hvb j.succ) (abs_nonneg _) (hnn j.succ)
        have hFT := hForward (Fin.tail W) hWt (Fin.tail x) (fun i => hx i.succ) j
        have h2 := mul_le_mul_of_nonneg_right hfactor (hnn j.succ)
        calc
          _ ≤ |x 0 * v j.succ| + |F (Fin.tail x) j| := abs_add_le _ _
          _ ≤ W j.succ * K + c * W j.succ := by rw [abs_mul]; exact add_le_add hv0 hFT
          _ = ((K : ℤ) + c) * W j.succ := by ring
          _ ≤ _ := h2
    · intro W hW x hx hxb
      obtain ⟨a, ha, htail⟩ := hsplit x hx
      have hnn (i : Fin (d + 1)) : 0 ≤ W i := (abs_nonneg _).trans (hxb i)
      have haW : |a| ≤ W 0 := by
        have h := hxb 0
        rw [ha, abs_mul, abs_of_pos hp] at h
        have hp1 : (1 : ℤ) ≤ p := by omega
        nlinarith [mul_le_mul_of_nonneg_right hp1 (abs_nonneg a)]
      let W' (i : Fin d) := ((K : ℤ) + 1) * W i.succ
      have hW' : Monotone W' := fun i j hij =>
        mul_le_mul_of_nonneg_left (hW (Fin.succ_le_succ_iff.mpr hij)) (by positivity)
      have hTailBounds (i : Fin d) : |Fin.tail (x - a • v) i| ≤ W' i := by
        change |x i.succ - a * v i.succ| ≤ ((K : ℤ) + 1) * W i.succ
        have hv0 := mul_le_mul (haW.trans (hW (Fin.zero_le i.succ))) (hvb i.succ) (abs_nonneg _) (hnn i.succ)
        calc
          _ ≤ |x i.succ| + |a * v i.succ| := abs_sub _ _
          _ ≤ W i.succ + W i.succ * K := by rw [abs_mul]; exact add_le_add (hxb _) hv0
          _ = _ := by ring
      obtain ⟨y, hy, hyW⟩ := hBackward W' hW' (Fin.tail (x - a • v)) htail hTailBounds
      refine ⟨Fin.cons a y, hassemble x a ha hy, ?_⟩
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [Fin.cons_zero]
        have hK : (1 : ℤ) ≤ (K : ℤ) + 1 := le_add_of_nonneg_left (Int.natCast_nonneg K)
        exact haW.trans (le_mul_of_one_le_left (hnn 0) (one_le_pow₀ hK))
      · rw [Fin.cons_succ, pow_succ]
        exact (hyW i).trans_eq (by simp only [W', mul_assoc])

private def permuteHom {d : ℕ} (p : Equiv.Perm (Fin d)) : (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun x := x ∘ p
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Reindex the domain of the lattice coordinates in order of side widths. -/
theorem exists_bounded_lattice_coordinates_for_box {d K : ℕ} (H : AddSubgroup (Fin d → ℤ))
    (axes : ∀ i, ∃ g : ℤ, 0 < g ∧ g ≤ K ∧ Pi.single i g ∈ H) (W : Fin d → ℤ) :
    ∃ (p : Equiv.Perm (Fin d)) (f : (Fin d → ℤ) →+ (Fin d → ℤ)),
      Function.Injective f ∧ Set.range f = (H : Set _) ∧
      (∀ (a : ℤ), 0 ≤ a → ∀ x : Fin d → ℤ, (∀ i, |x i| ≤ a * W (p i)) →
        ∀ i, |f x i| ≤ ((K : ℤ) + 1) ^ d * (a * W i)) ∧
      (∀ x ∈ H, (∀ i, |x i| ≤ W i) →
        ∃ y : Fin d → ℤ, f y = x ∧ ∀ i, |y i| ≤ ((K : ℤ) + 1) ^ d * W (p i)) := by
  classical
  let p := Tuple.sort W
  let unsort := permuteHom p.symm
  let sort := permuteHom p
  have hunsort (x : Fin d → ℤ) : unsort (sort x) = x := by
    funext i
    change x (p (p.symm i)) = x i
    rw [Equiv.apply_symm_apply]
  have hUinj : Function.Injective unsort := by
    intro x y he
    funext i
    have hi := congrFun he (p i)
    change x (p.symm (p i)) = y (p.symm (p i)) at hi
    simpa using hi
  let U := H.comap unsort
  have haxes (i : Fin d) : ∃ g : ℤ, 0 < g ∧ g ≤ K ∧ Pi.single i g ∈ U := by
    obtain ⟨g, hg, hgK, hgH⟩ := axes (p i)
    refine ⟨g, hg, hgK, ?_⟩
    change unsort (Pi.single i g) ∈ H
    have he : unsort (Pi.single i g) = Pi.single (p i) g := by
      funext j
      change (Pi.single i g : Fin d → ℤ) (p.symm j) = (Pi.single (p i) g : Fin d → ℤ) j
      simp only [Pi.single_apply]
      have hiff : p.symm j = i ↔ j = p i := p.symm_apply_eq
      by_cases hh : j = p i
      · rw [if_pos (hiff.mpr hh), if_pos hh]
      · rw [if_neg (fun h => hh (hiff.mp h)), if_neg hh]
    rwa [he]
  obtain ⟨F, hF, hFU, hforward, hbackward⟩ := exists_bounded_lattice_coordinates d K U haxes
  let f := unsort.comp F
  refine ⟨p, f, hUinj.comp hF, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy : F y ∈ U := by rw [← SetLike.mem_coe, ← hFU]; exact ⟨y, rfl⟩
      exact hy
    · intro hx
      have hxU : sort x ∈ U := by change unsort (sort x) ∈ H; rwa [hunsort]
      have he : sort x ∈ Set.range F := by rw [hFU]; exact hxU
      obtain ⟨y, hy⟩ := he
      exact ⟨y, by change unsort (F y) = x; rw [hy, hunsort]⟩
  · intro a ha x hx i
    have hm : Monotone (fun j => a * W (p j)) :=
      fun _ _ hj => mul_le_mul_of_nonneg_left (Tuple.monotone_sort W hj) ha
    have hp := hforward _ hm x hx (p.symm i)
    change |F x (p.symm i)| ≤ _
    simpa only [Equiv.apply_symm_apply] using hp
  · intro x hx hbounds
    have hxU : sort x ∈ U := by change unsort (sort x) ∈ H; rwa [hunsort]
    obtain ⟨y, hy, hyW⟩ := hbackward (W ∘ p) (Tuple.monotone_sort W) (sort x) hxU (fun i => hbounds (p i))
    exact ⟨y, by change unsort (F y) = x; rw [hy, hunsort], hyW⟩


private def axisHom {d : ℕ} (i : Fin d) : ℤ →+ (Fin d → ℤ) :=
  { toFun := fun a j => if j = i then a else 0
    map_zero' := by funext j; simp
    map_add' := fun a b => by
      ext j
      by_cases h : j = i <;> simp [Pi.single_apply, h] }

private lemma axisHom_eq_single {d : ℕ} (i : Fin d) (a : ℤ) : axisHom i a = Pi.single i a := by
  funext j
  simp [axisHom, Pi.single_apply]

private lemma int_interval_card {l h : ℤ} : (Set.Icc l h).ncard = (h + 1 - l).toNat := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]

private theorem exists_axis_grid {d K : ℕ} {lo hi : Fin d → ℤ} {A : Set (Fin d → ℤ)}
    (hK : 0 < K) (hc : ∀ i, lo i ≤ 0 ∧ 0 ≤ hi i) (hA : A ⊆ integerBox lo hi)
    (hdense : (integerBox lo hi).ncard ≤ K * A.ncard) (i : Fin d)
    (hwide : (2 * K : ℕ) ≤ (hi i - lo i).toNat) :
    ∃ (g q : ℕ) (z : Fin d → ℤ), 0 < g ∧ 2 * g < 4 * K + 1 ∧
      (hi i - lo i).toNat ≤ 2 * K * (g * q) ∧
      ∀ j : ℤ, 0 ≤ j → j ≤ (q : ℤ) → z + Pi.single i ((g : ℤ) * j) ∈ kFold (2 * (4 * K + 1) + 1) A := by
  classical
  let W := (hi i - lo i).toNat
  obtain ⟨b, hb, hbi, hcard⟩ := exists_dense_axis_fiber hc hA hdense i
  let F := {x : ℤ | Function.update b i x ∈ A}
  have hwidth : (hi i + 1 - lo i).toNat = W + 1 := by
    have h := hc i
    dsimp [W]
    omega
  have hfit : W + 1 ≤ K * F.ncard := hwidth ▸ hcard
  have hsmall : 2 ≤ F.ncard := by
    by_contra! h
    have h' := Nat.mul_le_mul_left K (show F.ncard ≤ 1 by omega)
    omega
  have hF : F ⊆ Set.Icc (lo i) (hi i) := by
    intro x hx
    simpa using mem_integerBox.mp (hA hx) i
  have hFf : F.Finite := (Set.finite_Icc _ _).subset hF
  have hFne : F.Nonempty := (Set.ncard_pos hFf).mp (by omega)
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image F (fun x => x) hFf hFne
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image F (fun x => x) hFf hFne
  let L := (v - u).toNat
  have huv : u ≤ v := hmin v hv
  have hLZ : (L : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
  let E := {x : ℤ | u + x ∈ F}
  have hE : E ⊆ Set.Icc 0 (L : ℤ) := by
    intro x hx
    have hl := hmin (u + x) hx
    have hh := hmax (u + x) hx
    change u ≤ u + x at hl
    change u + x ≤ v at hh
    exact ⟨by omega, by omega⟩
  have hE0 : (0 : ℤ) ∈ E := by simpa [E] using hu
  have hEL : (L : ℤ) ∈ E := by simpa [E, hLZ] using hv
  have hEcard : E.ncard = F.ncard := by
    have he : intTranslate u E = F := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro ht
        refine ⟨t - u, by simpa [E] using ht, ?_⟩
        change u + (t - u) = t
        omega
    rw [← he, intTranslate_ncard]
  let n := E.ncard - 1
  have hEn : E.ncard = n + 1 := by dsimp [n]; omega
  have hn : 1 ≤ n := by omega
  have hnL : n ≤ L := by
    have hnL' := Set.ncard_le_ncard hE (Set.finite_Icc (0 : ℤ) _)
    rw [hEn, int_interval_card] at hnL'
    omega
  have hL : 0 < L := hn.trans hnL
  have hLW : L ≤ W := by
    have hbound : (L : ℤ) ≤ (W : ℤ) := by
      have hl := (hF hu).1
      have hh := (hF hv).2
      have hw : (W : ℤ) = hi i - lo i := Int.toNat_of_nonneg (by linarith [(hc i).1, (hc i).2])
      omega
    exact_mod_cast hbound
  have hWn : W + 1 ≤ K * (n + 1) := by
    rw [← hEn, hEcard]
    exact hfit
  have hKn := Nat.mul_le_mul_left K hn
  have hwid : W ≤ 2 * K * n := by
    rw [Nat.mul_add, mul_one] at hWn
    rw [mul_assoc]
    omega
  have hbudget : 2 * L < (4 * K + 1) * (E.ncard - 1) := by
    have hLle := Nat.mul_le_mul_left 2 (hLW.trans hwid)
    rw [mul_assoc] at hLle
    change 2 * L < (4 * K + 1) * n
    rw [Nat.add_mul, one_mul]
    linarith
  obtain ⟨g, q, hg, hgK, hLq, hfill⟩ := intervalGrid_subset_fold_of_density hL hE hE0 hEL hbudget
  let m := 4 * K + 1
  let origin := Function.update b i u
  let γ := axisHom i
  have horigin (t : ℤ) : origin + γ t = Function.update b i (u + t) := by
    funext j
    by_cases hj : j = i <;> simp [origin, γ, axisHom, Pi.single_apply, hj]
  have hfold (t : ℤ) (ht : t ∈ kFold (2 * m + 1) E) :
      ((2 * m + 1) : ℕ) • origin + γ t ∈ kFold (2 * m + 1) A := by
    obtain ⟨v, hv, rfl⟩ := ht
    refine ⟨fun j => origin + γ (v j), fun j => ?_, ?_⟩
    · change origin + γ (v j) ∈ A
      rw [horigin]
      exact hv j
    · rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨g, q, (2 * m + 1) • origin + γ ((m : ℤ) * L), hg, hgK, ?_, ?_⟩
  · rw [← hLq]
    exact hwid.trans (Nat.mul_le_mul_left _ hnL)
  · intro j hj hjq
    have hmem : (m : ℤ) * L + (g : ℤ) * j ∈ kFold (2 * m + 1) E :=
      hfill ⟨(g : ℤ) * j, ⟨j, ⟨hj, hjq⟩, rfl⟩, rfl⟩
    have h := hfold _ hmem
    rw [map_add, ← add_assoc] at h
    simpa only [γ, axisHom_eq_single] using h

/-- Fill a rectangular grid with a bounded step in each coordinate. -/
theorem exists_rectangular_grid {d K : ℕ} {lo hi : Fin d → ℤ} {A : Set (Fin d → ℤ)}
    (hK : 0 < K) (hc : ∀ i, lo i ≤ 0 ∧ 0 ≤ hi i) (hA : A ⊆ integerBox lo hi)
    (hdense : (integerBox lo hi).ncard ≤ K * A.ncard)
    (hwide : ∀ i, (2 * K : ℕ) ≤ (hi i - lo i).toNat) :
    ∃ (g q : Fin d → ℕ) (z : Fin d → ℤ),
      (∀ i, 0 < g i ∧ 2 * g i < 4 * K + 1 ∧ (hi i - lo i).toNat ≤ 2 * K * (g i * q i)) ∧
      ∀ x : Fin d → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ (q i : ℤ)) →
        z + (fun i => (g i : ℤ) * x i) ∈ kFold (d * (2 * (4 * K + 1) + 1)) A := by
  classical
  have hex (i : Fin d) := exists_axis_grid hK hc hA hdense i (hwide i)
  choose g q z hg hgK hwidth hfill using hex
  refine ⟨g, q, ∑ i, z i, fun i => ⟨hg i, hgK i, hwidth i⟩, ?_⟩
  intro x hx
  rw [fold_mul]
  refine ⟨fun i => z i + Pi.single i ((g i : ℤ) * x i), fun i => hfill i (x i) (hx i).1 (hx i).2, ?_⟩
  rw [Finset.sum_add_distrib]
  congr 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]


private def gridScale {d : ℕ} (g : Fin d → ℕ) : (Fin d → ℤ) →+ (Fin d → ℤ) where
  toFun x i := (g i : ℤ) * x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [mul_add]

private def gridReduction {d : ℕ} (g : Fin d → ℕ) : (Fin d → ℤ) →+ (∀ i, ZMod (g i)) where
  toFun x i := x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

private lemma fold_subset_addSubgroup {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    {A : Set G} (hA : A ⊆ (H : Set G)) (n : ℕ) : kFold n A ⊆ H := by
  rintro _ ⟨f, hf, rfl⟩
  exact H.sum_mem (fun i _ => hA (hf i))

/-- A bounded number of summands finds any residue class in the subgroup generated
by the set. The ambient modulus is allowed to differ by coordinate. -/
theorem exists_matching_grid_residue {d M : ℕ} {g : Fin d → ℕ}
    (hg : ∀ i, 0 < g i) (hgM : ∀ i, g i ≤ M) {A : Set (Fin d → ℤ)} (h0 : 0 ∈ A)
    {x : Fin d → ℤ} (hx : x ∈ AddSubgroup.closure A) :
    ∃ y ∈ kFold (M ^ d) A, ∀ i, (g i : ℤ) ∣ x i - y i := by
  classical
  letI (i : Fin d) : NeZero (g i) := ⟨(hg i).ne'⟩
  let G := ∀ i, ZMod (g i)
  let π := gridReduction g
  let B : Set G := π '' A
  let S := AddSubgroup.closure B
  let B' := S.subtype ⁻¹' B
  letI : Fintype S := Fintype.ofFinite S
  have hB : S.subtype '' B' = B := by
    ext p; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hz; exact ⟨⟨p, AddSubgroup.subset_closure hz⟩, hz, rfl⟩
  have hgen : AddSubgroup.closure B' = ⊤ := by
    have hmap : (AddSubgroup.closure B').map S.subtype = S := by rw [S.subtype.map_closure, hB]
    apply top_unique
    intro p _
    have hp : (p : G) ∈ (AddSubgroup.closure B').map S.subtype := by rw [hmap]; exact p.property
    obtain ⟨q, hq, he⟩ := AddSubgroup.mem_map.mp hp
    exact Subtype.ext he ▸ hq
  have hB0 : (0 : S) ∈ B' := by
    change (0 : G) ∈ B
    exact ⟨0, h0, map_zero π⟩
  have hSπ : π x ∈ S := by
    change π x ∈ AddSubgroup.closure (π '' A)
    rw [← π.map_closure]
    exact ⟨x, hx, rfl⟩
  have hf := finite_group_fill_of_generating B' hB0 hgen
  have hp : (⟨π x, hSπ⟩ : S) ∈ kFold (Fintype.card S) B' := by rw [hf]; trivial
  have hfoldB : S.subtype '' kFold (Fintype.card S) B' = kFold (Fintype.card S) B := by
    rw [fold_eq_nsmul, Set.image_nsmul, hB, ← fold_eq_nsmul]
  have hfoldA : π '' kFold (Fintype.card S) A = kFold (Fintype.card S) B := by
    rw [fold_eq_nsmul, Set.image_nsmul, ← fold_eq_nsmul]
  have hh : π x ∈ π '' kFold (Fintype.card S) A := by
    rw [hfoldA, ← hfoldB]
    exact ⟨⟨π x, hSπ⟩, hp, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hh
  have hcard : Fintype.card S ≤ M ^ d := by
    calc
      _ ≤ Fintype.card G := Fintype.card_le_of_injective S.subtype Subtype.val_injective
      _ = ∏ i, g i := by
        change Fintype.card (∀ i, ZMod (g i)) = _
        rw [Fintype.card_pi]
        exact Finset.prod_congr rfl (fun i _ => ZMod.card _)
      _ ≤ ∏ _ : Fin d, M := Finset.prod_le_prod' (fun i _ => hgM i)
      _ = _ := by simp
  refine ⟨y, fold_mono_count h0 hcard hy, ?_⟩
  intro i
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) (g i)).mp (congrFun hxy i)

private theorem grid_dilate_in_fold {d k : ℕ} {g q : Fin d → ℕ} {A : Set (Fin d → ℤ)} {z : Fin d → ℤ}
    (hgrid : ∀ x : Fin d → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ (q i : ℤ)) →
      z + gridScale g x ∈ kFold k A) (m : ℕ) {x : Fin d → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ (m : ℤ) * q i) :
    m • z + gridScale g x ∈ kFold (m * k) A := by
  classical
  have hbase (i : Fin d) : (0 : ℤ) ≤ (q i : ℤ) := by positivity
  have hmx (i : Fin d) : (m : ℤ) * (0 : ℤ) ≤ x i ∧ x i ≤ (m : ℤ) * q i := by
    simpa only [mul_zero] using hx i
  obtain ⟨f, hf, rfl⟩ := integerBox_decompose (lo := 0) (hi := fun i => (q i : ℤ)) hbase m x hmx
  rw [fold_mul]
  refine ⟨fun i => z + gridScale g (f i), fun i => hgrid (f i) (hf i), ?_⟩
  rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private theorem fold_coordinate_abs_le {d : ℕ} {A : Set (Fin d → ℤ)} {W : Fin d → ℤ}
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ W i) {n : ℕ} {x : Fin d → ℤ}
    (hx : x ∈ kFold n A) (i : Fin d) : |x i| ≤ (n : ℤ) * W i := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ j : Fin n, |f j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, W i := Finset.sum_le_sum fun j _ => hA _ (hf j) i
    _ = _ := by simp [nsmul_eq_mul]

/-- Expand an axial grid and use the remaining residue classes to cover all
points of the generated subgroup in a specified centered box. -/
theorem grid_fills_generated_box {d K C k : ℕ} {g q W : Fin d → ℕ}
    {A : Set (Fin d → ℤ)} (h0 : 0 ∈ A)
    (hA : ∀ x ∈ A, ∀ i, |x i| ≤ (W i : ℤ))
    (hg : ∀ i, 0 < g i ∧ g i ≤ 4 * K + 1)
    (hwidth : ∀ i, W i ≤ 2 * K * (g i * q i))
    {z : Fin d → ℤ}
    (hgrid : ∀ v : Fin d → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (q i : ℤ)) →
      z + gridScale g v ∈ kFold k A) :
    let ell := (4 * K + 1) ^ d
    let R := 2 * K * (C + ell)
    ∃ z' : Fin d → ℤ, ∀ x ∈ AddSubgroup.closure A,
      (∀ i, |x i| ≤ ((C * W i : ℕ) : ℤ)) → z' + x ∈ kFold ((2 * R) * k + ell) A := by
  classical
  let ell := (4 * K + 1) ^ d
  let R := 2 * K * (C + ell)
  let anchor (i : Fin d) : ℤ := (R : ℤ) * q i
  refine ⟨(2 * R) • z + gridScale g anchor, ?_⟩
  intro x hx hxW
  obtain ⟨y, hy, hres⟩ := exists_matching_grid_residue (fun i => (hg i).1) (fun i => (hg i).2) h0 hx
  choose a ha using hres
  have hcoord : gridScale g a = x - y := by
    funext i
    exact (ha i).symm
  have hclose (i : Fin d) : |a i| ≤ (R : ℤ) * q i := by
    have hyW := fold_coordinate_abs_le hA hy i
    have hdiff : |x i - y i| ≤ ((C + ell : ℕ) : ℤ) * W i := by
      calc
        _ ≤ |x i| + |y i| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (x i) (-y i)
        _ ≤ ((C * W i : ℕ) : ℤ) + (ell : ℤ) * W i := add_le_add (hxW i) hyW
        _ = _ := by push_cast; ring
    have hsize : (C + ell) * W i ≤ g i * (R * q i) := by
      calc
        _ ≤ (C + ell) * (2 * K * (g i * q i)) := Nat.mul_le_mul_left _ (hwidth i)
        _ = _ := by dsimp [R]; ring
    have hsizeZ : ((C + ell : ℕ) : ℤ) * W i ≤ (g i : ℤ) * ((R : ℤ) * q i) := by exact_mod_cast hsize
    have hgpos : (0 : ℤ) < g i := by exact_mod_cast (hg i).1
    have hprod := hdiff.trans hsizeZ
    rw [ha i, abs_mul, abs_of_pos hgpos] at hprod
    exact le_of_mul_le_mul_left hprod hgpos
  have hindex (i : Fin d) : 0 ≤ (a + anchor) i ∧ (a + anchor) i ≤ ((2 * R : ℕ) : ℤ) * q i := by
    have h := abs_le.mp (hclose i)
    simp only [Pi.add_apply, anchor]
    push_cast
    constructor <;> linarith
  have hp := grid_dilate_in_fold hgrid (2 * R) hindex
  rw [fold_add]
  refine ⟨(2 * R) • z + gridScale g (a + anchor), hp, y, hy, ?_⟩
  rw [map_add, hcoord]
  abel


private lemma integerBox_coefficients {P : GAP} {lo hi : Fin P.rank → ℤ}
    (hlo : ∀ i, P.lo i = (lo i : ℝ)) (hhi : ∀ i, P.hi i = (hi i : ℝ)) :
    P.dilatedPoints 1 = integerBox lo hi := by
  ext x
  rw [box_coord one_pos, mem_integerBox]
  simp only [one_mul, hlo, hhi, Int.cast_le]

private theorem kernel_eq_zero_in_box_difference {P : GAP} (hproper : P.IsDilateProper 1)
    {lo hi v : Fin P.rank → ℤ} (hbox : P.dilatedPoints 1 = integerBox lo hi)
    (hv : ∀ i, |v i| ≤ hi i - lo i) (hρ : P.ρ v = 0) : v = 0 := by
  let x (i : Fin P.rank) := lo i + max (v i) 0
  let y (i : Fin P.rank) := lo i + max (-(v i)) 0
  have hx : x ∈ P.dilatedPoints 1 := by
    rw [hbox, mem_integerBox]
    intro i
    have h := abs_le.mp (hv i)
    dsimp [x]
    omega
  have hy : y ∈ P.dilatedPoints 1 := by
    rw [hbox, mem_integerBox]
    intro i
    have h := abs_le.mp (hv i)
    dsimp [y]
    omega
  have hxy : x - y = v := by
    funext i
    change lo i + max (v i) 0 - (lo i + max (-(v i)) 0) = v i
    omega
  have hz : P.ρ x = P.ρ y := by
    have hh := congrArg P.ρ hxy
    rw [map_sub, hρ, sub_eq_zero] at hh
    exact hh
  rw [← hxy, hproper hx hy hz, sub_self]

private theorem image_fold_of_image {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (f : G →+ H) (A : Set G) (m : ℕ) : f '' kFold m A = kFold m (f '' A) := by
  rw [fold_eq_nsmul, Set.image_nsmul, ← fold_eq_nsmul]

private theorem fold_closure_eq {G : Type*} [AddCommGroup G] {A : Set G} (h0 : 0 ∈ A)
    {k : ℕ} (hk : 0 < k) : AddSubgroup.closure (kFold k A) = AddSubgroup.closure A := by
  apply le_antisymm
  · exact (AddSubgroup.closure_le _).mpr (fold_subset_addSubgroup AddSubgroup.subset_closure k)
  · apply AddSubgroup.closure_mono
    have hl : kFold 1 A ⊆ kFold k A := fold_mono_count h0 hk
    simpa only [fold_eq_nsmul, one_nsmul] using hl

private theorem axes_of_grid {d k : ℕ} {A : Set (Fin d → ℤ)}
    {g q : Fin d → ℕ} (hq : ∀ i, 0 < q i) {z : Fin d → ℤ}
    (hgrid : ∀ v : Fin d → ℤ, (∀ i, 0 ≤ v i ∧ v i ≤ (q i : ℤ)) →
      z + gridScale g v ∈ kFold k A) :
    ∀ i, Pi.single i (g i : ℤ) ∈ AddSubgroup.closure A := by
  classical
  let H := AddSubgroup.closure A
  have hfold : kFold k A ⊆ (H : Set _) := fold_subset_addSubgroup AddSubgroup.subset_closure _
  have hzero : z ∈ H := by
    have hh := hfold (hgrid 0 (fun i => by simp))
    change z ∈ (H : Set _)
    simpa only [map_zero, add_zero] using hh
  intro i
  have hstep : z + gridScale g (Pi.single i (1 : ℤ)) ∈ H := by
    apply hfold (hgrid _ ?_)
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Pi.single_eq_same, zero_le_one, true_and]
      exact_mod_cast hq i
    · simp [Pi.single_apply, hji]
  have hsingle : gridScale g (Pi.single i (1 : ℤ)) = Pi.single i (g i : ℤ) := by
    funext j
    by_cases hji : j = i <;> simp [gridScale, Pi.single_apply, hji]
  have hsub := H.sub_mem hstep hzero
  rw [add_sub_cancel_left, hsingle] at hsub
  exact hsub

private theorem fold_card_ge_of_lattice_basis {d : ℕ} {A : Set (Fin d → ℤ)}
    (hA : A.Finite) (h0 : 0 ∈ A) {f : (Fin d → ℤ) →+ (Fin d → ℤ)}
    (hf : Function.Injective f) (himage : Set.range f = (AddSubgroup.closure A : Set _)) (t : ℕ) :
    2 ^ d * (kFold t A).ncard ≤ (kFold (2 * t + d) A).ncard := by
  let A' := f ⁻¹' A
  have hAimage : f '' A' = A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hx' : x ∈ Set.range f := by rw [himage]; exact AddSubgroup.subset_closure hx
      obtain ⟨y, hy⟩ := hx'
      exact ⟨y, by change f y ∈ A; rwa [hy], hy⟩
  have hAf : A'.Finite := Set.Finite.of_finite_image (by rwa [hAimage]) hf.injOn
  have hA0 : (0 : Fin d → ℤ) ∈ A' := by change f 0 ∈ A; rwa [map_zero]
  have hgen : AddSubgroup.closure A' = ⊤ := by
    have hm : (AddSubgroup.closure A').map f = AddSubgroup.closure A := by rw [f.map_closure, hAimage]
    apply top_unique
    intro x _
    have hx : f x ∈ (AddSubgroup.closure A').map f := by
      rw [hm, ← SetLike.mem_coe, ← himage]
      exact ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := AddSubgroup.mem_map.mp hx
    exact hf hxy ▸ hy
  have hcard (m : ℕ) : (kFold m A').ncard = (kFold m A).ncard := by
    rw [← hf.injOn.ncard_image, image_fold_of_image, hAimage]
  simpa only [hcard] using fold_card_ge_of_parity hAf hA0 hgen t

private def denseCoefficientBound (K r : ℕ) : ℕ := (4 * K + 2) ^ r

private def denseSeedFoldBound (K r : ℕ) : ℕ :=
  let ell := (4 * K + 1) ^ r
  let R := 2 * K * (denseCoefficientBound K r ^ 2 + ell)
  (2 * R) * (r * (2 * (4 * K + 1) + 1)) + ell

private def denseSeedBudget (K r : ℕ) : ℕ :=
  max (2 * denseCoefficientBound K r ^ 2) (denseSeedFoldBound K r)

/-- Construct the short progression from a dense, thick, proper containing box.
The same subgroup coordinates establish the parity growth inequality. -/
theorem short_seed_of_dense_box {P : GAP} (hP : P.IsCentered) (hproper : P.IsDilateProper 1)
    {r K C k : ℕ} (hr : P.rank ≤ r) (hK : 0 < K) (hC : 0 < C) (hbudget : denseSeedBudget K r ≤ C)
    (hk : 0 < k) {lo hi : Fin P.rank → ℤ}
    (hlo : ∀ i, P.lo i = (lo i : ℝ)) (hhi : ∀ i, P.hi i = (hi i : ℝ))
    (hwide : ∀ i, (2 * K : ℕ) ≤ (hi i - lo i).toNat)
    {X : Set ℤ} (hX : X ⊆ P.dilateSet (1 / (k : ℝ))) (h0 : 0 ∈ X)
    (hdense : P.carrier.ncard ≤ K * (kFold k X).ncard) :
    ∃ Q : GAP, Q.IsCentered ∧ Q.rank = P.rank ∧
      (∃ a b : Fin Q.rank → ℤ, ∀ i, Q.lo i = (a i : ℝ) ∧ Q.hi i = (b i : ℝ)) ∧
      X ⊆ Q.dilateSet (1 / (k : ℝ)) ∧ Q.IsDilateProper (1 / (C : ℝ)) ∧
      (∃ z : ℤ, intTranslate z Q.carrier ⊆ kFold (C * k) X) ∧
      ∀ t : ℕ, 2 * t + P.rank ≤ k →
        2 ^ P.rank * (kFold t X).ncard ≤ (kFold (2 * t + P.rank) X).ncard := by
  classical
  obtain ⟨A, hA, hA0, hAcontract, hAimage, hfold⟩ := exists_coeff_lift hP hproper hk hX h0
  let B := kFold k A
  have hB0 : 0 ∈ B := ⟨fun _ => 0, fun _ => hA0, by simp⟩
  let W (i : Fin P.rank) := (hi i - lo i).toNat
  let H := AddSubgroup.closure B
  have hHA : H = AddSubgroup.closure A := fold_closure_eq hA0 hk
  have hPbox := integerBox_coefficients hlo hhi
  have hB : B ⊆ integerBox lo hi := by rw [← hPbox]; exact (hfold k le_rfl).1
  have hc (i : Fin P.rank) : lo i ≤ 0 ∧ 0 ≤ hi i := by
    have h := hP.2 i
    rw [hlo i, hhi i] at h
    exact_mod_cast h
  have hWZ (i : Fin P.rank) : (W i : ℤ) = hi i - lo i :=
    Int.toNat_of_nonneg (by linarith [(hc i).1, (hc i).2])
  have hcar : P.carrier = P.ρ '' P.dilatedPoints 1 := by simp [GAP.carrier, hP.1]
  have hvol : (integerBox lo hi).ncard = P.carrier.ncard := by
    rw [hcar, hproper.ncard_image, hPbox]
  have hBdense : (integerBox lo hi).ncard ≤ K * B.ncard := by
    rw [hvol, show B.ncard = (kFold k X).ncard from (hfold k le_rfl).2.2]
    exact hdense
  obtain ⟨g, q, z, hsteps, hgrid⟩ := exists_rectangular_grid hK hc hB hBdense hwide
  have hq (i : Fin P.rank) : 0 < q i := by
    by_contra! h
    have hqz : q i = 0 := by omega
    have hh := (hsteps i).2.2
    rw [hqz, mul_zero, mul_zero] at hh
    have hw := hwide i
    omega
  have haxis := axes_of_grid hq (show ∀ v : Fin P.rank → ℤ,
    (∀ i, 0 ≤ v i ∧ v i ≤ (q i : ℤ)) → z + gridScale g v ∈ kFold _ B from hgrid)
  let M := 4 * K + 1
  have hgM (i : Fin P.rank) : g i ≤ M := by have h := (hsteps i).2.1; dsimp [M]; omega
  obtain ⟨p, f, hf, hfrange, hforward, hbackward⟩ :=
    exists_bounded_lattice_coordinates_for_box H
      (fun i => ⟨(g i : ℤ), by exact_mod_cast (hsteps i).1,
        by exact_mod_cast hgM i, haxis i⟩) (fun i => (W i : ℤ))
  have hBa (x : Fin P.rank → ℤ) (hx : x ∈ B) (i : Fin P.rank) : |x i| ≤ (W i : ℤ) := by
    have hh := mem_integerBox.mp (hB hx) i
    rw [hWZ]
    exact abs_le.mpr ⟨by linarith [(hc i).2, hh.1], by linarith [(hc i).1, hh.2]⟩
  let τ := denseCoefficientBound K r
  have hτ : 0 < τ := by dsimp [τ, denseCoefficientBound]; positivity
  have hge : (((M : ℤ) + 1) ^ P.rank) ≤ (τ : ℤ) := by
    have hn : (4 * K + 2) ^ P.rank ≤ (4 * K + 2) ^ r :=
      Nat.pow_le_pow_right (by positivity) hr
    have hcast : (4 * (K : ℤ) + 2) ^ P.rank ≤ (4 * (K : ℤ) + 2) ^ r := by exact_mod_cast hn
    simpa [τ, denseCoefficientBound, M, add_assoc] using hcast
  let b (i : Fin P.rank) : ℤ := (τ : ℤ) * (W (p i) : ℤ)
  let Q : GAP := ⟨P.rank, 0, fun i => (-b i : ℤ), fun i => b i, P.ρ.comp f⟩
  have hb0 (i : Fin P.rank) : 0 ≤ b i := by dsimp [b]; positivity
  have hQ : Q.IsCentered := by
    refine ⟨rfl, fun i => ?_⟩
    change ((-b i : ℤ) : ℝ) ≤ 0 ∧ 0 ≤ (b i : ℝ)
    exact_mod_cast And.intro (neg_nonpos.mpr (hb0 i)) (hb0 i)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hCZ : (0 : ℤ) < C := by exact_mod_cast hC
  refine ⟨Q, hQ, rfl, ⟨fun i => -b i, b, fun i => ⟨rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ P.ρ '' A := by rwa [hAimage]
    obtain ⟨a, ha, rfl⟩ := hx'
    have haR : a ∈ Set.range f := by rw [hfrange, hHA]; exact AddSubgroup.subset_closure ha
    obtain ⟨v, hv⟩ := haR
    have hka : k • a ∈ B := ⟨fun _ => a, fun _ => ha, by simp⟩
    obtain ⟨w, hw, hwb⟩ := hbackward (k • a) (AddSubgroup.subset_closure hka) (hBa _ hka)
    have hkw : k • v = w := hf (by rw [map_nsmul, hv, hw])
    have hV (i : Fin P.rank) : |((k : ℤ) * v i)| ≤ b i := by
      have hi := (hwb i).trans (mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg _))
      rw [← hkw, Pi.smul_apply, nsmul_eq_mul] at hi
      exact hi
    refine ⟨v, (box_coord (one_div_pos.mpr hkR)).mpr ?_, by exact congrArg P.ρ hv⟩
    intro i
    change (1 / (k : ℝ)) * ((-b i : ℤ) : ℝ) ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ (1 / (k : ℝ)) * (b i : ℝ)
    rw [one_div_mul_eq_div, one_div_mul_eq_div]
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hV i)
    refine ⟨(div_le_iff₀ hkR).mpr ?_, (le_div_iff₀ hkR).mpr ?_⟩
    · exact_mod_cast (by simpa only [mul_comm] using h₁ : -(b i) ≤ v i * (k : ℤ))
    · exact_mod_cast (by simpa only [mul_comm] using h₂ : v i * (k : ℤ) ≤ b i)
  · intro v hv w hw he
    have hs {x : Fin P.rank → ℤ} (hx : x ∈ Q.dilatedPoints (1 / (C : ℝ))) (i : Fin P.rank) :
        -(b i) ≤ (C : ℤ) * x i ∧ (C : ℤ) * x i ≤ b i := by
      have hi := (box_coord (one_div_pos.mpr hCR)).mp hx i
      change (1 / (C : ℝ)) * ((-b i : ℤ) : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (1 / (C : ℝ)) * (b i : ℝ) at hi
      rw [one_div_mul_eq_div, one_div_mul_eq_div] at hi
      have hl := (div_le_iff₀ hCR).mp hi.1
      have hu := (le_div_iff₀ hCR).mp hi.2
      exact ⟨by exact_mod_cast (by simpa only [mul_comm] using hl : ((-b i : ℤ) : ℝ) ≤ C * x i),
        by exact_mod_cast (by simpa only [mul_comm] using hu : (C : ℝ) * x i ≤ b i)⟩
    have hvw (i : Fin P.rank) : |(((C : ℤ) • (v - w)) i)| ≤ (2 * (τ : ℤ)) * (W (p i) : ℤ) := by
      have hmul : (((C : ℤ) • (v - w)) i) = (C : ℤ) * (v i - w i) := by
        rw [Pi.smul_apply, Pi.sub_apply]
        exact zsmul_eq_mul _ _
      rw [hmul, abs_le, mul_sub]
      have h₁ := hs hv i
      have h₂ := hs hw i
      dsimp [b] at h₁ h₂
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have hnorm (i : Fin P.rank) : |f (v - w) i| ≤ hi i - lo i := by
      rw [← hWZ]
      have h := hforward (2 * (τ : ℤ)) (by positivity) ((C : ℤ) • (v - w)) hvw i
      have hmul : (((C : ℤ) • f (v - w)) i) = (C : ℤ) * f (v - w) i := by
        rw [Pi.smul_apply]
        exact zsmul_eq_mul _ _
      rw [map_zsmul, hmul, abs_mul, abs_of_pos hCZ] at h
      have hd : 2 * τ ^ 2 ≤ C := (le_max_left _ _).trans hbudget
      have hdZ : (2 : ℤ) * (τ : ℤ)^2 ≤ (C : ℤ) := by exact_mod_cast hd
      apply le_of_mul_le_mul_left _ hCZ
      calc
        _ ≤ ((M : ℤ) + 1)^P.rank * (2 * (τ : ℤ) * (W i : ℤ)) := h
        _ ≤ (τ : ℤ) * (2 * (τ : ℤ) * (W i : ℤ)) := mul_le_mul_of_nonneg_right hge (by positivity)
        _ = (2 * (τ : ℤ)^2) * (W i : ℤ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hdZ (by positivity)
    have hρ : P.ρ (f (v - w)) = 0 := by
      change P.ρ (f v) = P.ρ (f w) at he
      rw [map_sub f, map_sub P.ρ, he, sub_self]
    have hzero := kernel_eq_zero_in_box_difference hproper hPbox hnorm hρ
    exact sub_eq_zero.mp (hf (hzero.trans (map_zero f).symm))
  · let U := (4 * K + 1) ^ P.rank
    let R := 2 * K * (τ ^ 2 + U)
    let m := (2 * R) * (P.rank * (2 * (4 * K + 1) + 1)) + U
    have hm : m ≤ C := by
      apply le_trans _ ((le_max_right _ _).trans hbudget)
      have hU : U ≤ (4 * K + 1) ^ r := Nat.pow_le_pow_right (by positivity) hr
      dsimp [m, R, denseSeedFoldBound, τ]
      gcongr
    obtain ⟨z0, hz0⟩ := grid_fills_generated_box (C := τ ^ 2) hB0 hBa
      (fun i => ⟨(hsteps i).1, hgM i⟩) (fun i => (hsteps i).2.2) hgrid
    refine ⟨P.ρ z0, ?_⟩
    rintro x ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hvB (i : Fin P.rank) : |v i| ≤ (τ : ℤ) * W (p i) := by
      have hi := (box_coord one_pos).mp hv i
      simp only [one_mul] at hi
      change ((-b i : ℤ) : ℝ) ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ (b i : ℝ) at hi
      apply abs_le.mpr
      exact_mod_cast hi
    have hfv (i : Fin P.rank) : |f v i| ≤ ((τ ^ 2 * W i : ℕ) : ℤ) := by
      have h := (hforward _ (Int.natCast_nonneg τ) v hvB) i
      calc
        _ ≤ (((M : ℤ) + 1)^P.rank) * ((τ : ℤ) * (W i : ℤ)) := h
        _ ≤ (τ : ℤ) * ((τ : ℤ) * (W i : ℤ)) := mul_le_mul_of_nonneg_right hge (by positivity)
        _ = _ := by push_cast; ring
    have hvH : f v ∈ H := by rw [← SetLike.mem_coe, ← hfrange]; exact ⟨v, rfl⟩
    have hz : z0 + f v ∈ kFold C B := fold_mono_count hB0 hm (hz0 (f v) hvH hfv)
    have hmap : P.ρ '' kFold C B = kFold (C * k) X := by
      rw [image_fold_of_image, show P.ρ '' B = kFold k X from (hfold k le_rfl).2.1, ← fold_mul]
    rw [← hmap]
    exact ⟨z0 + f v, hz, by simp [Q, map_add, hQ.1]⟩
  · intro t ht
    have ht' : t ≤ k := by omega
    have hp := fold_card_ge_of_lattice_basis hA hA0 hf (by rwa [← hHA]) t
    rwa [(hfold t ht').2.2, (hfold _ ht).2.2] at hp

end AlmostLinSubsetSum.Main

namespace AlmostLinSubsetSum.Main

/-- Recenter a two-proper Chang progression at an existing representative of zero. -/
theorem centeredGAP_of_chang (P : ChangFreimanRuzsa.GAP ℤ)
    (hproper : (P + P).Proper) (h0 : (0 : ℤ) ∈ P.toFinset) :
    ∃ Q : GAP, Q.IsCentered ∧ Q.rank = P.dim ∧ Q.IsDilateProper 2 ∧
      Q.carrier = (P.toFinset : Set ℤ) ∧
      ∃ lo hi : Fin Q.rank → ℤ, ∀ i, Q.lo i = (lo i : ℝ) ∧ Q.hi i = (hi i : ℝ) := by
  classical
  obtain ⟨u, hu, hu0⟩ := P.mem_toFinset_iff.mp h0
  have huρ : P.origin + (ChangFreimanRuzsa.stepHom P) (fun j => (u j : ℤ)) = 0 := by
    simpa only [ChangFreimanRuzsa.stepHom, ChangFreimanRuzsa.stepsHom_natCast] using hu0
  let lo (i : Fin P.dim) : ℤ := -(u i : ℤ)
  let hi (i : Fin P.dim) : ℤ := (P.length i : ℤ) - 1 - (u i : ℤ)
  let Q : GAP := ⟨P.dim, 0, fun i => lo i, fun i => hi i, (ChangFreimanRuzsa.stepHom P)⟩
  have hQ : Q.IsCentered := by
    refine ⟨rfl, fun i => ?_⟩
    have hui := hu i
    have hhi : 0 ≤ hi i := by dsimp [hi]; omega
    constructor
    · change (lo i : ℝ) ≤ 0
      exact_mod_cast (neg_nonpos.mpr (Int.natCast_nonneg (u i)))
    · change 0 ≤ (hi i : ℝ)
      exact_mod_cast hhi
  refine ⟨Q, hQ, rfl, ?_, ?_, lo, hi, fun _ => ⟨rfl, rfl⟩⟩
  · intro x hx y hy hxy
    have hbound {w : Fin Q.rank → ℤ} (hw : w ∈ Q.dilatedPoints 2) (i : Fin P.dim) :
        0 ≤ w i + 2 * (u i : ℤ) ∧ w i + 2 * (u i : ℤ) < (2 * P.length i - 1 : ℕ) := by
      have hwi := (box_coord (by norm_num : (0 : ℝ) < 2)).mp hw i
      change 2 * (lo i : ℝ) ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 2 * (hi i : ℝ) at hwi
      have hwi₁ : 2 * lo i ≤ w i := by exact_mod_cast hwi.1
      have hwi₂ : w i ≤ 2 * hi i := by exact_mod_cast hwi.2
      have hpi := P.length_pos i
      dsimp [lo, hi] at hwi₁ hwi₂
      omega
    let lift (w : Fin Q.rank → ℤ) (hw : w ∈ Q.dilatedPoints 2) (i : Fin P.dim) :
        Fin (2 * P.length i - 1) :=
      ⟨(w i + 2 * (u i : ℤ)).toNat, by have hh := hbound hw i; omega⟩
    have hlift (w : Fin Q.rank → ℤ) (hw : w ∈ Q.dilatedPoints 2) (i : Fin P.dim) :
        ((lift w hw i).val : ℤ) = w i + 2 * (u i : ℤ) := Int.toNat_of_nonneg (hbound hw i).1
    have hmap (w : Fin Q.rank → ℤ) (hw : w ∈ Q.dilatedPoints 2) :
        ChangFreimanRuzsa.gapMap (P.origin + P.origin) P.step
          (fun i => 2 * P.length i - 1) (lift w hw) =
          (P.origin + P.origin) + (Q.ρ w + (ChangFreimanRuzsa.stepHom P) (fun i => 2 * (u i : ℤ))) := by
      unfold ChangFreimanRuzsa.gapMap
      congr 1
      change _ = (ChangFreimanRuzsa.stepHom P) w + (ChangFreimanRuzsa.stepHom P) (fun i => 2 * (u i : ℤ))
      rw [← map_add]
      calc
        _ = (ChangFreimanRuzsa.stepHom P) (fun i => ((lift w hw i).val : ℤ)) := by
          simp only [ChangFreimanRuzsa.stepHom, ChangFreimanRuzsa.stepsHom_natCast]
        _ = _ := congrArg (ChangFreimanRuzsa.stepHom P) (funext fun i => hlift w hw i)
    have hEq : lift x hx = lift y hy := (P.proper_add_self_iff_injective.mp hproper) (by
      rw [hmap x hx, hmap y hy, hxy])
    funext i
    have he := congrArg (fun w => ((w i).val : ℤ)) hEq
    rw [hlift x hx i, hlift y hy i] at he
    omega
  · ext x
    constructor
    · rintro ⟨w, hw, he⟩
      have hc (i : Fin P.dim) : 0 ≤ w i + (u i : ℤ) ∧ w i + (u i : ℤ) < (P.length i : ℤ) := by
        have hwi := (box_coord (by norm_num : (0 : ℝ) < 1)).mp hw i
        simp only [one_mul] at hwi
        change (lo i : ℝ) ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ (hi i : ℝ) at hwi
        have hwi₁ : lo i ≤ w i := by exact_mod_cast hwi.1
        have hwi₂ : w i ≤ hi i := by exact_mod_cast hwi.2
        dsimp [lo, hi] at hwi₁ hwi₂
        omega
      let c (i : Fin P.dim) := (w i + (u i : ℤ)).toNat
      have hcoe (i : Fin P.dim) : (c i : ℤ) = w i + (u i : ℤ) := Int.toNat_of_nonneg (hc i).1
      apply P.mem_toFinset_iff.mpr
      refine ⟨c, fun i => Int.ofNat_lt.mp ((hcoe i).trans_lt (hc i).2), ?_⟩
      change 0 + (ChangFreimanRuzsa.stepHom P) w = x at he
      calc
        _ = P.origin + (ChangFreimanRuzsa.stepHom P) (fun i => (c i : ℤ)) := by
          simp only [ChangFreimanRuzsa.stepHom, ChangFreimanRuzsa.stepsHom_natCast]
        _ = P.origin + ((ChangFreimanRuzsa.stepHom P) w + (ChangFreimanRuzsa.stepHom P) (fun i => (u i : ℤ))) := by
          rw [← map_add]
          congr 1
          exact congrArg (ChangFreimanRuzsa.stepHom P) (funext hcoe)
        _ = 0 + (ChangFreimanRuzsa.stepHom P) w := by rw [← huρ]; ring
        _ = x := he
    · intro hx
      obtain ⟨c, hc, hcx⟩ := P.mem_toFinset_iff.mp hx
      let w (i : Fin P.dim) : ℤ := (c i : ℤ) - (u i : ℤ)
      refine ⟨w, (box_coord (by norm_num : (0 : ℝ) < 1)).mpr (fun i => ?_), ?_⟩
      · change 1 * (lo i : ℝ) ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 1 * (hi i : ℝ)
        simp only [one_mul]
        have hci := hc i
        exact ⟨by exact_mod_cast (show lo i ≤ w i by dsimp [lo, w]; omega),
          by exact_mod_cast (show w i ≤ hi i by dsimp [w, hi]; omega)⟩
      · have hcρ : P.origin + (ChangFreimanRuzsa.stepHom P) (fun i => (c i : ℤ)) = x := by
          simpa only [ChangFreimanRuzsa.stepHom, ChangFreimanRuzsa.stepsHom_natCast] using hcx
        change 0 + (ChangFreimanRuzsa.stepHom P) w = x
        change 0 + (ChangFreimanRuzsa.stepHom P) ((fun i => (c i : ℤ)) - (fun i => (u i : ℤ))) = x
        rw [map_sub]
        linarith

end AlmostLinSubsetSum.Main

#print axioms AlmostLinSubsetSum.Main.centeredGAP_of_chang
#print axioms AlmostLinSubsetSum.Main.fold_card_ge_of_parity
#print axioms AlmostLinSubsetSum.Main.nsmul_eq_univ_of_generation_density
#print axioms AlmostLinSubsetSum.Main.interval_subset_fold_of_density
#print axioms AlmostLinSubsetSum.Main.intervalGrid_subset_fold_of_density
#print axioms AlmostLinSubsetSum.Main.shortBlocks_of_variableBlockSeeds
#print axioms AlmostLinSubsetSum.Main.exists_shifted_dyadic_growth
#print axioms AlmostLinSubsetSum.Main.exists_thick_box
#print axioms AlmostLinSubsetSum.Main.exists_coeff_lift
#print axioms AlmostLinSubsetSum.Main.exists_dense_axis_fiber
#print axioms AlmostLinSubsetSum.Main.exists_bounded_lattice_coordinates
#print axioms AlmostLinSubsetSum.Main.exists_rectangular_grid
#print axioms AlmostLinSubsetSum.Main.grid_fills_generated_box
#print axioms AlmostLinSubsetSum.Main.short_seed_of_dense_box
namespace AlmostLinSubsetSum.Main
open scoped Pointwise

private theorem fold_ncard_le_pow_of_doubling {A : Set ℤ} (hA : A.Finite) (h0 : 0 ∈ A)
    {K : ℕ} (hK : (A + A).ncard ≤ K * A.ncard) (m : ℕ) :
    (kFold m A).ncard ≤ K ^ m * A.ncard := by
  classical
  let S := hA.toFinset
  have hS : (S : Set ℤ) = A := hA.coe_toFinset
  have hS' : S.Nonempty := ⟨0, hA.mem_toFinset.mpr h0⟩
  have hSpos : (0 : ℚ≥0) < S.card := by exact_mod_cast hS'.card_pos
  have hh : (S + S).card ≤ K * S.card := by
    have he : ((S + S : Finset ℤ) : Set ℤ) = A + A := by rw [Finset.coe_add, hS]
    rw [← he, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card A hA] at hK
    exact hK
  have hratio : ((S + S).card : ℚ≥0) / S.card ≤ K := (div_le_iff₀ hSpos).mpr (by exact_mod_cast hh)
  have hPL := Finset.pluennecke_ruzsa_inequality_nsmul_add hS' S m
  have hcast : ((m • S).card : ℚ≥0) ≤ ((K : ℚ≥0) ^ m) * S.card :=
    hPL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _) (by positivity))
  rw [fold_eq_nsmul, ← hS, ← Finset.coe_nsmul, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact_mod_cast hcast

private theorem centered_proper_container_chang {S : Set ℤ} (hS : S.Finite) (h0 : 0 ∈ S)
    {κ : ℕ} (hκ : 2 ≤ κ) (hS2 : (S + S).ncard ≤ κ * S.ncard)
    {K : ℕ} (hK : Real.exp (ChangFreimanRuzsa.intExponent κ) ≤ (K : ℝ)) :
    ∃ P : GAP, P.IsCentered ∧ P.rank ≤ ⌈ChangFreimanRuzsa.containerExponent (2 * (κ : ℝ))⌉₊ ∧
      P.IsDilateProper 2 ∧ S ⊆ P.carrier ∧
      P.carrier.ncard ≤ K * S.ncard ∧
      ∃ lo hi : Fin P.rank → ℤ, ∀ i, P.lo i = (lo i : ℝ) ∧ P.hi i = (hi i : ℝ) := by
  classical
  let A := hS.toFinset
  have hh : (A : Set ℤ) = S := hS.coe_toFinset
  have ha0 : (0 : ℤ) ∈ A := hS.mem_toFinset.mpr h0
  have hcard : ((A + A).card : ℝ) ≤ (κ : ℝ) * A.card := by
    have he : ((A + A : Finset ℤ) : Set ℤ) = S + S := by rw [Finset.coe_add, hh]
    rw [← he, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card S hS] at hS2
    exact_mod_cast hS2
  obtain ⟨P, hP, hAP, hr, hsize⟩ := ChangFreimanRuzsa.exists_twoProperGAP_of_small_sumset
    A ⟨0, ha0⟩ (by exact_mod_cast hκ) hcard
  obtain ⟨Q, hQ, hrQ, h2, hQcar, hend⟩ := centeredGAP_of_chang P hP (hAP ha0)
  refine ⟨Q, hQ, ?_, h2, ?_, ?_, hend⟩
  · rw [hrQ]
    exact_mod_cast hr.trans (Nat.le_ceil _)
  · rw [hQcar, ← hh]
    exact hAP
  · rw [hQcar, ← hh, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hle : (P.toFinset.card : ℝ) ≤ (K : ℝ) * A.card :=
      hsize.trans (mul_le_mul_of_nonneg_right hK (by positivity))
    exact_mod_cast hle

/-- The shifted-scale short block witnesses for the long sumset theorem. -/
theorem longSumsetVariableBlockSeeds : LongSumsetVariableBlockSeeds := by
  intro β hβ
  let D := 2 ^ (β + 3)
  let κ := D ^ 6
  let r := ⌈ChangFreimanRuzsa.containerExponent (2 * (κ : ℝ))⌉₊
  let K := ⌈Real.exp (ChangFreimanRuzsa.intExponent κ)⌉₊ + 1
  let B := denseSeedBudget K r
  let C := 4 ^ B
  let cut := 2 * B + 1
  let T := 2 * r + 2 * K + 1
  have hK : 0 < K := Nat.succ_pos _
  have hC : 0 < C := by positivity
  have hκ : 2 ≤ κ := by
    have hD : 2 ≤ D := by
      simpa only [D, pow_one] using Nat.pow_le_pow_right
        (by decide : 0 < (2 : ℕ)) (show 1 ≤ β + 3 by omega)
    have hD' : D ≤ D ^ 6 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < D by positivity)
        (show (1 : ℕ) ≤ 6 by decide)
    exact hD.trans hD'
  have hCbudget : denseSeedBudget K r ≤ C := by
    change B ≤ 4 ^ B
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have hKexact : Real.exp (ChangFreimanRuzsa.intExponent κ) ≤ (K : ℝ) := by
    exact Nat.le_ceil _ |>.trans (by dsimp [K]; push_cast; linarith)
  obtain ⟨smin, hscale⟩ := exists_shifted_dyadic_growth β cut T r
  refine ⟨r, B, smin ^ β, 2 ^ (cut + 3), by positivity, ?_⟩
  intro n X hn hX hzero s hs hsn hns
  have hsmin : smin ≤ s := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by omega : β ≠ 0)).not_ge (hn.trans hns)
  obtain ⟨d, y, hd, hTy, hy, hslow, hgrowth⟩ := hscale n s X hsmin hsn hns hX hzero
  let horizon := Nat.log 2 s - cut
  let t := 2 ^ y - r
  let k := 2 ^ (y + 1) - r
  have hlog : cut + horizon = Nat.log 2 s := by dsimp [horizon] at hy ⊢; omega
  have htwo : 2 * r + 2 * K ≤ 2 ^ y := by
    have hTle : T ≤ 2 ^ T := Nat.lt_two_pow_self.le
    exact (Nat.le_succ _).trans (hTle.trans (Nat.pow_le_pow_right (by decide) hTy))
  have htr : r ≤ t := by dsimp [t]; omega
  have htk : k = 2 * t + r := by
    dsimp [k, t]
    rw [pow_succ]
    omega
  have hwork : 2 * K ≤ k := by rw [htk]; dsimp [t]; omega
  have hk : 0 < k := (Nat.mul_pos (by decide) hK).trans_le hwork
  have hplus : k + r = 2 ^ (y + 1) := Nat.sub_add_cancel (by rw [pow_succ]; omega)
  have hrk : r ≤ k := by rw [htk]; omega
  have hcaps : 2 * (C * k) ≤ s := by
    have hy' : cut + (y + 1) ≤ Nat.log 2 s := by omega
    calc
      _ ≤ 2 ^ cut * 2 ^ (y + 1) := by
        have hCcut : 2 * C = 2 ^ cut := by
          dsimp [C, cut]
          rw [pow_succ, pow_mul]
          ring
        rw [← hCcut, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (cut + (y + 1)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_of_le_log hs.ne' hy'
  let A := kFold t X
  let S := kFold k X
  have hAf : A.Finite := (Set.finite_Icc _ _).subset (kFold_sits_in_interval hX)
  have hSf : S.Finite := (Set.finite_Icc _ _).subset (kFold_sits_in_interval hX)
  have hA0 : 0 ∈ A := ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hS0 : 0 ∈ S := ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hslow' : 2 * S.ncard ≤ 3 * 2 ^ d * A.ncard := hslow
  have hth : 3 * 2 ^ d ≤ 2 * D := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd
    have hm := Nat.mul_le_mul_left 3 h
    dsimp [D]
    rw [show β + 3 = β + 2 + 1 by omega, pow_succ]
    omega
  have hSslow : S.ncard ≤ D * A.ncard := by
    apply (Nat.mul_le_mul_left_iff (by decide : 0 < (2 : ℕ))).mp
    exact hslow'.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hth)
  have hAd : (A + A).ncard ≤ D * A.ncard := by
    have hsub : A + A ⊆ S := by
      dsimp [A, S]
      rw [← fold_add]
      exact fold_mono_count hzero (by omega)
    exact (Set.ncard_le_ncard hsub hSf).trans hSslow
  have hS2 : (S + S).ncard ≤ κ * S.ncard := by
    have hsub : S + S ⊆ kFold 6 A := by
      dsimp [A, S]
      rw [← fold_mul, ← fold_add]
      exact fold_mono_count hzero (by omega)
    have hcard := Set.ncard_le_ncard hsub (finite_fold_of_finite hAf 6)
    have hAcard : A.ncard ≤ S.ncard := Set.ncard_le_ncard (fold_mono_count hzero (by omega)) hSf
    exact hcard.trans ((fold_ncard_le_pow_of_doubling hAf hA0 hAd 6).trans (Nat.mul_le_mul_left _ hAcard))
  obtain ⟨P, hP, hrP, hP2, hPS, hPsize, hPends⟩ := centered_proper_container_chang hSf hS0 hκ hS2 hKexact
  have hcover := subset_contracted_of_repeatedSumset_subset hP hP2 hk hzero hPS
  obtain ⟨P', hP', hrP', hP'2, hP'P, hX', hwide, hEnds⟩ := exists_thick_box hP hP2 hk hcover
  obtain ⟨lo, hi, hEnds⟩ := hEnds hPends
  have hP'1 : P'.IsDilateProper 1 := hP'2.mono (dilatedPoints_mono hP' one_pos (by norm_num))
  have hwide' (i : Fin P'.rank) : (2 * K : ℕ) ≤ (hi i - lo i).toNat := by
    have h := hwide i
    rw [(hEnds i).1, (hEnds i).2] at h
    have hZ : (k : ℤ) ≤ hi i - lo i := by exact_mod_cast h
    omega
  have hP'dense : P'.carrier.ncard ≤ K * S.ncard := by
    have hfin : P.carrier.Finite := by
      rw [show P.carrier = P.dilateSet 1 by simp [GAP.carrier, GAP.dilateSet, hP.1]]
      exact dilateSet_finite P one_pos
    exact (Set.ncard_le_ncard hP'P hfin).trans hPsize
  obtain ⟨Q, hQ, hrQ, hQends, hQcover, hQproper, hQfold, hRankGrowth⟩ :=
    short_seed_of_dense_box hP' hP'1 (hrP'.trans hrP) hK hC hCbudget hk
      (fun i => (hEnds i).1) (fun i => (hEnds i).2) hwide' hX' hzero hP'dense
  have hrQr : Q.rank ≤ r := hrQ.trans_le (hrP'.trans hrP)
  have hrQd : Q.rank ≤ d := by
    have hstep := hRankGrowth t (by rw [htk, ← hrQ]; omega)
    rw [← hrQ] at hstep
    have hmid : (kFold (2 * t + Q.rank) X).ncard ≤ S.ncard :=
      Set.ncard_le_ncard (fold_mono_count hzero (by omega)) hSf
    have hpos : 0 < A.ncard := (Set.ncard_pos hAf).mpr ⟨0, hA0⟩
    have h := (Nat.mul_le_mul_left 2 (hstep.trans hmid)).trans hslow'
    rw [← mul_assoc] at h
    have hpow := (Nat.mul_le_mul_right_iff hpos).mp h
    by_contra! hlarge
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show d + 1 ≤ Q.rank by omega)
    rw [pow_succ] at h₂
    have hp : 0 < 2 ^ d := by positivity
    omega
  let start := y + 1 + 2 * B
  let limit := (horizon - start) / 2
  let length := fun i => 2 ^ (start + 2 * i) - r
  refine ⟨Q, k, limit, length, hQ, hrQr, hk, hcaps, ?_, hQends, hQcover, ?_, hQfold, ?_, ?_⟩
  · exact shifted_horizon_bound hlog k hplus hrk
  · simpa [C] using hQproper
  · intro i _
    exact shifted_length_bounds k hplus hrk i
  · intro i hi hQr
    let j := start + 2 * i
    have hjT : T ≤ j := by dsimp [j, start]; omega
    have hjh : j + 1 < horizon := by dsimp [j, limit] at *; omega
    have hdp : 0 < d := hQr.trans_le hrQd
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show Q.rank - 1 ≤ d - 1 by omega)
    have hp₁ := hgrowth j hjT (by omega) hdp
    have hp₂ := hgrowth (j + 1) (by omega) hjh hdp
    have h₁ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hp)).trans hp₁.le
    have h₂ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hp)).trans hp₂.le
    have he : start + 2 * (i + 1) = j + 1 + 1 := by dsimp [j]; omega
    simpa only [length, he, shiftedFoldCard] using shiftedPairGrowth h₁ h₂

end AlmostLinSubsetSum.Main

open AlmostLinSubsetSum.Main

theorem solution :
    ∀ α : ℝ, 0 < α →
    ∃ rα : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ s₀ : ℕ,
    ∀ (L : ℕ) (X : Set ℤ), X ⊆ Set.Icc (0 : ℤ) L → (0 : ℤ) ∈ X →
    ∀ s : ℕ, s₀ ≤ s → (L : ℝ) ^ α ≤ (s : ℝ) →
      ∃ P : GAP, P.IsCentered ∧ P.rank ≤ rα ∧ X ⊆ P.carrier ∧
        P.IsDilateProper (c' * s) ∧
        ∃ z : ℤ, intTranslate z (P.dilateSet (c' * s)) ⊆ kFold s X :=
  theorem_9_A_from_shortBlocks (shortBlocks_of_variableBlockSeeds longSumsetVariableBlockSeeds)

#print axioms solution

