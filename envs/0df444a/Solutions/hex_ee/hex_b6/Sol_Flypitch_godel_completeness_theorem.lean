-- Prove2me | solution 1 for Flypitch.godel_completeness_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T21:59:53.313326+00:00
-- url     : https://prove2.me/submissions/6d1ea3a4-0ab6-4966-848b-51064af67d83

import Definitions.hex_57.hex_c8.Def_CH_Cohen_Library10

namespace Fol
open scoped Fol
open Lhom
universe u
variable {L : Language.{u}}
lemma p2m_realize_formula_subst0 {S : Structure L} {l} (v : ℕ → S) (f : @preformula L l)
    (s : term L) (xs : DVec S l) :
    realize_formula (subst_realize v (realize_term v s DVec.nil) 0) f xs ↔
    realize_formula v (subst_formula f s 0) xs := by
  have h := realize_formula_subst v 0 f s
  simp only [lift_term_zero] at h
  exact h xs

lemma p2m_realize_formula_subst_lift {S : Structure L} :
    ∀ {l} (v : ℕ → S) (x : S) (m : ℕ) (f : @preformula L l) (xs : DVec S l),
    realize_formula (subst_realize v x m) (lift_formula_at f 1 m) xs = realize_formula v f xs
  | _, _, _, _, preformula.falsum, _ => rfl
  | _, v, x, m, preformula.equal t₁ t₂, _ => by
      simp [realize_formula, realize_term_subst_lift]
  | _, _, _, _, preformula.rel _, _ => rfl
  | _, v, x, m, preformula.apprel f t, xs => by
      simp only [realize_formula, lift_formula_at, realize_term_subst_lift]
      exact p2m_realize_formula_subst_lift v x m f _
  | _, v, x, m, preformula.imp f₁ f₂, xs => by
      simp only [realize_formula, lift_formula_at]
      exact propext (Iff.imp
        (Iff.of_eq (p2m_realize_formula_subst_lift v x m f₁ xs))
        (Iff.of_eq (p2m_realize_formula_subst_lift v x m f₂ xs)))
  | _, v, x, m, preformula.all f, _ => by
      simp only [realize_formula, lift_formula_at]
      apply propext
      apply forall_congr'
      intro x'
      rw [propext (realize_formula_congr (fun k => subst_realize2_0 v x' x m k) (lift_formula_at f 1 (m + 1)) DVec.nil)]
      exact Iff.of_eq (p2m_realize_formula_subst_lift (subst_realize v x' 0) x (m + 1) f DVec.nil)


lemma p2m_realize_sentence_iff {S : Structure L} (v : ℕ → S) (f : sentence L) :
    realize_sentence S f ↔ realize_formula v f.fst DVec.nil := by
  apply realize_bounded_formula_iff
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)


lemma p2m_formula_soundness {Γ : Set (formula L)} {A : formula L} (H : Γ ⊢ A) : Γ ⊨ A := by
  intro S
  induction H with
  | axm h => intro v hΓ; exact hΓ _ h
  | impI _ ih =>
    intro v hΓ ha
    apply ih
    intro f hf
    rcases hf with rfl | hf
    · exact ha
    · exact hΓ f hf
  | impE A _ _ ih₁ ih₂ => intro v hΓ; exact ih₁ v hΓ (ih₂ v hΓ)
  | falsumE _ ih =>
    intro v hΓ
    by_contra ha
    apply ih v
    intro f hf
    rcases hf with rfl | hf
    · exact ha
    · exact hΓ f hf
  | allI _ ih =>
    intro v hΓ x
    apply ih
    intro f hf
    rcases hf with ⟨f', hf', rfl⟩
    rw [p2m_realize_formula_subst_lift v x 0 f']
    exact hΓ f' hf'
  | allE₂ A t _ ih =>
    intro v hΓ
    rw [← p2m_realize_formula_subst0]
    exact ih v hΓ (realize_term v t DVec.nil)
  | ref => intro v _; simp [realize_formula]
  | subst₂ s t f _ _ ih₁ ih₂ =>
    intro v hΓ
    have h' := ih₁ v hΓ
    simp only [realize_formula] at h'
    rw [← p2m_realize_formula_subst0, ← h', p2m_realize_formula_subst0]
    exact ih₂ v hΓ


lemma p2m_all_realize_sentence_of_subset {S : Structure L} {T₁ T₂ : SentTheory L}
    (H : S ⊨ₜ T₂) (h_sub : T₁ ⊆ T₂) : S ⊨ₜ T₁ :=
  fun _ hf => H (h_sub hf)


lemma p2m_ssatisfied_of_satisfied {T : SentTheory L} {f : sentence L}
    (H : T.fst ⊨ f.fst) : ssatisfied T f := by
  intro S hS hT
  obtain ⟨s⟩ := hS
  rw [p2m_realize_sentence_iff (fun _ => s)]
  apply H
  intro f' hf'
  rcases hf' with ⟨f'', hf'', rfl⟩
  rw [← p2m_realize_sentence_iff]
  exact hT hf''


lemma p2m_ssatisfied_soundness {T : SentTheory L} {A : sentence L} (H : T ⊢ₛ' A) :
    ssatisfied T A :=
  p2m_ssatisfied_of_satisfied (p2m_formula_soundness (Nonempty.some H))


lemma p2m_satisfied_of_provable (T : SentTheory L) (ψ : sentence L) (h : T ⊢ₛ' ψ) :
    ssatisfied T ψ :=
  p2m_ssatisfied_soundness h


theorem p2m_model_existence (T : SentTheory L) :
    T.is_consistent ↔ ∃ M : Structure L, Nonempty M.carrier ∧ all_realize_sentence M T := by
  constructor
  · intro hT
    -- Build the term model of the complete henkinization, then reduct back to L
    let M' := term_model (completion_of_henkinization_complete hT)
                         (completion_of_henkinization_is_henkin hT)
    let M : Structure L := Lhom.reduct (henkin_language_canonical_map 0) M'
    refine ⟨M, ?_, ?_⟩
    · -- nonemptiness: term_model' T = Quotient (closed_term L) (term_setoid T) is nonempty
      -- We get a constant from has_enough_constants: use bd_const c as a witness
      rw [show M.carrier = M'.carrier from Lhom.reduct_coe M']
      show Nonempty (term_model' (completion_of_henkinization hT))
      obtain ⟨C, _⟩ := completion_of_henkinization_is_henkin hT
      exact ⟨@Quotient.mk'' _ (term_setoid _) (bd_const (C bd_falsum))⟩
    · -- T satisfaction
      exact reduct_of_complete_henkinization_models_T hT
  · intro h_ex
    -- A model of T yields consistency: any proof of ⊥ from T would be unsound
    obtain ⟨M, H_nonempty, H_sat⟩ := h_ex
    intro h_prov
    have : ssatisfied T (bd_falsum : sentence L) := p2m_ssatisfied_soundness h_prov
    exact (this H_nonempty H_sat).elim

/-!
## p2m_nonempty_model_of_consis
A consistent theory has a nonempty model.
-/

noncomputable def p2m_nonempty_model_of_consis {T : SentTheory L} (hT : T.is_consistent) :
    Σ' M : Structure L, Nonempty M.carrier ∧ all_realize_sentence M T := by
  have := (p2m_model_existence T).mp hT
  exact ⟨this.choose, this.choose_spec.1, this.choose_spec.2⟩

/-!
## p2m_completeness
The Gödel p2m_completeness theorem: T ⊢ₛ' ψ ↔ ssatisfied T ψ.
-/

theorem p2m_completeness (T : SentTheory L) (ψ : sentence L) : (T ⊢ₛ' ψ) ↔ ssatisfied T ψ := by
  constructor
  · exact p2m_satisfied_of_provable T ψ
  · intro H
    -- If ψ is not provable, then insert (bd_not ψ) T is consistent
    by_contra h_not_prov
    have h_consis : (insert (bd_not ψ) T).is_consistent :=
      consis_not_of_not_provable h_not_prov
    -- Get a nonempty model of insert (bd_not ψ) T
    obtain ⟨M, H_nonempty, H_sat⟩ := p2m_nonempty_model_of_consis h_consis
    -- M satisfies T (as a subset)
    have H_T : all_realize_sentence M T :=
      p2m_all_realize_sentence_of_subset H_sat (Set.subset_insert _ _)
    -- M satisfies ψ (from the semantic entailment hypothesis)
    have H_ψ : M ⊨ₘ ψ := H H_nonempty H_T
    -- M satisfies bd_not ψ
    have H_nψ : M ⊨ₘ (bd_not ψ : sentence L) :=
      H_sat (Set.mem_insert _ _)
    -- Contradiction: ψ and ¬ψ both hold
    simp only [realize_sentence_not] at H_nψ
    exact H_nψ H_ψ


end Fol
open Fol
namespace Flypitch
theorem _root_.solution {L : Language} (T : SentTheory L) (ψ : sentence L) :
    (T ⊢ₛ' ψ) ↔ ssatisfied T ψ := by
  exact Fol.p2m_completeness T ψ

end Flypitch

/-
Copyright (c) 2019 The Flypitch Project. Authors: Jesse Han and Floris van Doorn. Lean 4 port: Ian Klatzco, Claude. https://github.com/ianklatzco/flypitch/tree/ad649f89e9f3107b7e2ea97a58b2eafdfc80b815/flypitch4/Flypitch4. Adaptation: inline the listed helper lemmas and use the platform's Henkin definitions.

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
