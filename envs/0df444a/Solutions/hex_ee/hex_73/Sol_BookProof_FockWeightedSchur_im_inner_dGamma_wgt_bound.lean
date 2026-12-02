-- Prove2me | solution 1 for BookProof.FockWeightedSchur.im_inner_dGamma_wgt_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:21:04.498744+00:00
-- url     : https://prove2.me/submissions/6ac5644f-93f4-4d18-83f1-25c2ea9fb3e5

/-
Source attribution and modification notice
Copyright 2026 Leonardo Pedro
Source: https://github.com/leonardopedro/timepiece
Commit: 61595bc
Original file: BookProof/ChapterFockWeightedSchurEsa.lean
License: Apache-2.0
Modifications: canonical Prove2Me definition imports replace the original repository
imports; the required fully proved helper closure is retained; a final explicitly typed solution wrapper exposes the unchanged
theorem statement for verification.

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


   Copyright 2026 Leonardo Pedro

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

/- Complete proof closure adapted from leonardopedro/timepiece,
commit 61595bc, BookProof/ChapterFockWeightedSchurEsa.lean.
Original definitions are imported unchanged. Every locally required helper
is included with its full proof; no target theorem module is imported. -/
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted

namespace BookProof.FockWeightedSchur
open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
noncomputable section
variable {w : ℕ → ℝ} {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

theorem wdeg_eq_sum {α : Conf} {S : Finset ℕ} (h : α.support ⊆ S) :
    wdeg w α = ∑ k ∈ S, w k ^ 2 * α k :=
  Finsupp.sum_of_support_subset α h _ (by simp)

theorem wdeg_up (j : ℕ) (α : Conf) : wdeg w (up j α) = wdeg w α + w j ^ 2 := by
  classical
  have h1 : (up j α).support ⊆ insert j α.support := support_up j α
  have h2 : α.support ⊆ insert j α.support := Finset.subset_insert _ _
  rw [wdeg_eq_sum h1, wdeg_eq_sum h2]
  have hcongr : ∀ i ∈ insert j α.support,
      w i ^ 2 * (((up j α) i : ℕ) : ℝ)
        = w i ^ 2 * ((α i : ℕ) : ℝ) + (if i = j then w j ^ 2 else 0) := by
    intro i _
    rw [up_apply' j α i]
    by_cases h : i = j
    · subst h; push_cast; simp; ring
    · simp [h]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib]
  congr 1
  simp

theorem wSym_up (j : ℕ) (α : Conf) : wSym w (up j α) = wSym w α + w j ^ 2 := by
  simp only [wSym, wdeg_up]; ring

theorem wgt_apply (u : FockAlg) (α : Conf) : wgt w u α = (wSym w α : ℂ) * u α := rfl

theorem support_wgt_subset (u : FockAlg) : (wgt w u).support ⊆ u.support :=
  Finsupp.support_onFinset_subset

theorem annA_wgt (j : ℕ) (u : FockAlg) :
    annA j (wgt w u) = wgt w (annA j u) + ((w j ^ 2 : ℝ) : ℂ) • annA j u := by
  refine Finsupp.ext fun α => ?_
  rw [annA_apply, wgt_apply, Finsupp.add_apply, wgt_apply, annA_apply, Finsupp.smul_apply,
    annA_apply, smul_eq_mul, wSym_up]
  push_cast
  ring

theorem inner_wgt_symm (u v : FockAlg) :
    (inner ℂ (toLp (wgt w u)) (toLp v) : ℂ) = inner ℂ (toLp u) (toLp (wgt w v)) := by
  classical
  have hsu : (wgt w u).support ⊆ u.support ∪ v.support :=
    (support_wgt_subset u).trans Finset.subset_union_left
  have hsv : u.support ⊆ u.support ∪ v.support := Finset.subset_union_left
  rw [inner_toLp_of_subset hsu v, inner_toLp_of_subset hsv (wgt w v)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [wgt_apply, wgt_apply, map_mul, Complex.conj_ofReal]
  ring

theorem re_inner_wgt (u : FockAlg) :
    (inner ℂ (toLp u) (toLp (wgt w u)) : ℂ).re = ∑ α ∈ u.support, wSym w α * ‖u α‖ ^ 2 := by
  classical
  rw [inner_toLp u (wgt w u)]
  have hterm : ∀ α : Conf, (starRingEnd ℂ) (u α) * (wgt w u) α
      = ((wSym w α * ‖u α‖ ^ 2 : ℝ) : ℂ) := by
    intro α
    rw [wgt_apply]
    have : (starRingEnd ℂ) (u α) * u α = ((‖u α‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    rw [show (starRingEnd ℂ) (u α) * ((wSym w α : ℂ) * u α)
        = (wSym w α : ℂ) * ((starRingEnd ℂ) (u α) * u α) from by ring, this]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun α _ => hterm α), ← Complex.ofReal_sum, Complex.ofReal_re]

theorem sum_wsq_normSq_annA {u : FockAlg} {L : Finset ℕ} (hL : modes u ⊆ L) :
    ∑ k ∈ L, w k ^ 2 * ‖toLp (annA k u)‖ ^ 2 = ∑ α ∈ u.support, wdeg w α * ‖u α‖ ^ 2 := by
  classical
  rw [Finset.sum_congr rfl (fun k _ => by rw [normSq_annA k u, Finset.mul_sum]),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsub : α.support ⊆ L := fun i hi => hL (support_subset_modes hα hi)
  rw [wdeg_eq_sum hsub, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem sum_le_of_vanishing {f : ℕ → ℝ} {S L : Finset ℕ} (hf : ∀ j, 0 ≤ f j)
    (hz : ∀ j, j ∉ S → f j = 0) : ∑ j ∈ L, f j ≤ ∑ j ∈ S, f j := by
  classical
  have h1 : ∑ j ∈ L, f j = ∑ j ∈ L ∩ S, f j := by
    refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
    intro j hj hjn
    exact hz j fun hs => hjn (Finset.mem_inter.mpr ⟨hj, hs⟩)
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ => hf j

theorem w_pos (hw : ∀ k, 1 ≤ w k) (k : ℕ) : 0 < w k := lt_of_lt_of_le zero_lt_one (hw k)

theorem wcomm_nonneg (hw : ∀ k, 1 ≤ w k) (hB : WCommBound w col B) : 0 ≤ B :=
  le_trans (Finset.sum_nonneg (s := (col 0).support)
    (f := fun j => ‖(col 0) j‖ * |w j ^ 2 - w 0 ^ 2| / (w 0 * w j)) fun j _ => by
      have : 0 < w 0 * w j := mul_pos (w_pos hw 0) (w_pos hw j)
      positivity) (hB 0)

theorem wcomm_row_le (hw : ∀ k, 1 ≤ w k) (hB : WCommBound w col B) (k : ℕ) (L : Finset ℕ) :
    ∑ j ∈ L, ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j) ≤ B := by
  classical
  refine le_trans (sum_le_of_vanishing (S := (col k).support) (fun j => ?_) ?_) (hB k)
  · have : 0 < w k * w j := mul_pos (w_pos hw k) (w_pos hw j)
    positivity
  · intro j hj
    rw [Finsupp.notMem_support_iff.mp hj]
    simp

theorem wcomm_col_le (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col) (hB : WCommBound w col B)
    (j : ℕ) (L : Finset ℕ) :
    ∑ k ∈ L, ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j) ≤ B := by
  classical
  have hterm : ∀ k, ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j)
      = ‖(col j) k‖ * |w k ^ 2 - w j ^ 2| / (w j * w k) := by
    intro k
    have h1 : ‖(col k) j‖ = ‖(col j) k‖ := by rw [hherm j k]; simp
    rw [h1, abs_sub_comm, mul_comm (w k) (w j)]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  exact wcomm_row_le hw hB j L

theorem im_inner_dGamma_wgt_bound (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col)
    (hBg : WCommBound w col B) (u : FockAlg) :
    |(-2 : ℝ) * (inner ℂ (toLp (dGamma col u)) (toLp (wgt w u)) : ℂ).im|
      ≤ B * (inner ℂ (toLp u) (toLp (wgt w u)) : ℂ).re := by
  classical
  set N : FockAlg := wgt w u with hNdef
  set L : Finset ℕ := closureModes col u N with hLdef
  set z : ℂ := inner ℂ (toLp (dGamma col u)) (toLp N) with hzdef
  set f : ℕ → ℕ → ℂ := fun k j => (starRingEnd ℂ) ((col k) j)
    * inner ℂ (toLp (annA k u)) (toLp (wgt w (annA j u))) with hfdef
  set g : ℕ → ℕ → ℂ := fun k j => (starRingEnd ℂ) ((col k) j) * ((w j ^ 2 : ℝ) : ℂ)
    * inner ℂ (toLp (annA k u)) (toLp (annA j u)) with hgdef
  set p : ℕ → ℕ → ℂ := fun k j => (starRingEnd ℂ) ((col k) j) * ((w k ^ 2 : ℝ) : ℂ)
    * inner ℂ (toLp (annA k u)) (toLp (annA j u)) with hpdef
  have hexp : z = ∑ k ∈ L, ∑ j ∈ L, (starRingEnd ℂ) ((col k) j)
      * inner ℂ (toLp (annA k u)) (toLp (annA j N)) :=
    inner_dGamma_left col u N (modes_left_subset_closure col u N)
      (col_support_subset_closure col u N)
  have hterm : ∀ k j, (starRingEnd ℂ) ((col k) j)
      * (inner ℂ (toLp (annA k u)) (toLp (annA j N)) : ℂ) = f k j + g k j := by
    intro k j
    have hsplit : toLp (annA j N)
        = toLp (wgt w (annA j u)) + ((w j ^ 2 : ℝ) : ℂ) • toLp (annA j u) := by
      rw [hNdef, annA_wgt j u, ← toLpL_apply, map_add, map_smul, toLpL_apply, toLpL_apply]
    rw [hsplit, inner_add_right, inner_smul_right, hfdef, hgdef]
    ring
  set P : ℂ := ∑ k ∈ L, ∑ j ∈ L, f k j with hPdef
  set Q : ℂ := ∑ k ∈ L, ∑ j ∈ L, g k j with hQdef
  set R : ℂ := ∑ k ∈ L, ∑ j ∈ L, p k j with hRdef
  have hzPQ : z = P + Q := by
    rw [hexp, Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => hterm k j)),
      hPdef, hQdef]
    simp only [Finset.sum_add_distrib]
  have hconjf : ∀ k j, (starRingEnd ℂ) (f k j) = f j k := by
    intro k j
    have h1 : (starRingEnd ℂ) ((starRingEnd ℂ) ((col k) j)) = (col k) j := by simp
    have h2 : (starRingEnd ℂ) (inner ℂ (toLp (annA k u)) (toLp (wgt w (annA j u))) : ℂ)
        = inner ℂ (toLp (wgt w (annA j u))) (toLp (annA k u)) := inner_conj_symm _ _
    have h3 : (inner ℂ (toLp (wgt w (annA j u))) (toLp (annA k u)) : ℂ)
        = inner ℂ (toLp (annA j u)) (toLp (wgt w (annA k u))) := inner_wgt_symm _ _
    have h4 : (starRingEnd ℂ) ((col j) k) = (col k) j := by rw [hherm j k]; simp
    simp only [hfdef]
    rw [map_mul, h1, h2, h3, h4]
  have hconjg : ∀ k j, (starRingEnd ℂ) (g k j) = p j k := by
    intro k j
    have h1 : (starRingEnd ℂ) ((starRingEnd ℂ) ((col k) j)) = (col k) j := by simp
    have h2 : (starRingEnd ℂ) (inner ℂ (toLp (annA k u)) (toLp (annA j u)) : ℂ)
        = inner ℂ (toLp (annA j u)) (toLp (annA k u)) := inner_conj_symm _ _
    have h4 : (starRingEnd ℂ) ((col j) k) = (col k) j := by rw [hherm j k]; simp
    simp only [hgdef, hpdef]
    rw [map_mul, map_mul, h1, Complex.conj_ofReal, h2, h4]
  have hconjP : (starRingEnd ℂ) P = P := by
    simp only [hPdef, map_sum]
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => hconjf k j))]
    exact Finset.sum_comm
  have hconjQ : (starRingEnd ℂ) Q = R := by
    simp only [hQdef, hRdef, map_sum]
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => hconjg k j))]
    exact Finset.sum_comm
  have hdiff : z - (starRingEnd ℂ) z = Q - R := by
    rw [hzPQ, map_add, hconjP, hconjQ]
    ring
  have hQR : Q - R = ∑ k ∈ L, ∑ j ∈ L, (starRingEnd ℂ) ((col k) j)
      * ((w j ^ 2 - w k ^ 2 : ℝ) : ℂ) * inner ℂ (toLp (annA k u)) (toLp (annA j u)) := by
    rw [hQdef, hRdef, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hgdef, hpdef]
    push_cast
    ring
  -- the Schur estimate of the surviving term
  set x : ℕ → ℝ := fun k => ‖toLp (annA k u)‖ with hxdef
  have hnorm : ‖Q - R‖ ≤ ∑ k ∈ L, ∑ j ∈ L,
      (‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j)) * ((w k * x k) * (w j * x j)) := by
    rw [hQR]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
    have hwk : w k ≠ 0 := (w_pos hw k).ne'
    have hwj : w j ≠ 0 := (w_pos hw j).ne'
    have hstep : ‖(starRingEnd ℂ) ((col k) j) * ((w j ^ 2 - w k ^ 2 : ℝ) : ℂ)
        * inner ℂ (toLp (annA k u)) (toLp (annA j u))‖
        ≤ ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| * (x k * x j) := by
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
        (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    refine le_trans hstep (le_of_eq ?_)
    field_simp
  have hB0 : 0 ≤ B := wcomm_nonneg hw hBg
  have hschur := schur_test (L := L)
    (m := fun k j => ‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j))
    (x := fun k => w k * x k) (y := fun j => w j * x j) (K := B)
    (fun k j => by
      have : 0 < w k * w j := mul_pos (w_pos hw k) (w_pos hw j)
      positivity)
    (fun k => mul_nonneg (w_pos hw k).le (norm_nonneg _))
    (fun j => mul_nonneg (w_pos hw j).le (norm_nonneg _)) hB0
    (fun k => wcomm_row_le hw hBg k L) (fun j => wcomm_col_le hw hherm hBg j L)
  set S : ℝ := ∑ k ∈ L, (w k * x k) ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsqrtS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  rw [hsqrtS] at hschur
  have hSval : S = ∑ α ∈ u.support, wdeg w α * ‖u α‖ ^ 2 := by
    have hid := sum_wsq_normSq_annA (w := w) (u := u) (L := L)
      (modes_left_subset_closure col u N)
    rw [hSdef, ← hid]
    exact Finset.sum_congr rfl fun k _ => by rw [hxdef]; ring
  have hSle : S ≤ (inner ℂ (toLp u) (toLp N) : ℂ).re := by
    rw [hSval, hNdef, re_inner_wgt]
    refine Finset.sum_le_sum fun α _ => ?_
    have : wdeg w α ≤ wSym w α := by simp only [wSym]; linarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have habs : |(-2 : ℝ) * z.im| = ‖z - (starRingEnd ℂ) z‖ := by
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_mul]
    norm_num
  calc |(-2 : ℝ) * z.im| = ‖Q - R‖ := by rw [habs, hdiff]
    _ ≤ ∑ k ∈ L, ∑ j ∈ L, (‖(col k) j‖ * |w j ^ 2 - w k ^ 2| / (w k * w j))
          * ((w k * x k) * (w j * x j)) := hnorm
    _ ≤ B * S := hschur
    _ ≤ B * (inner ℂ (toLp u) (toLp N) : ℂ).re := mul_le_mul_of_nonneg_left hSle hB0

end
end BookProof.FockWeightedSchur


-- Final checked solution wrapper
open BookProof.FockWeightedSchur
open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
noncomputable section
variable {w : ℕ → ℝ} {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

theorem solution (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col)
    (hBg : WCommBound w col B) (u : FockAlg) :
    |(-2 : ℝ) * (inner ℂ (toLp (dGamma col u)) (toLp (wgt w u)) : ℂ).im|
      ≤ B * (inner ℂ (toLp u) (toLp (wgt w u)) : ℂ).re  := by
  exact BookProof.FockWeightedSchur.im_inner_dGamma_wgt_bound (w := w) (col := col) (B := B) hw hherm hBg u

end
