-- Prove2me | solution 1 for NumberField.exists_ne_zero_mem_ker_absMulHeight_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T06:52:00.365001+00:00
-- url     : https://prove2.me/submissions/3b98a4de-660f-4fb5-a428-29aacdfc2c5f

import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data

set_option autoImplicit false

/-
Parts adapted from Ralf Stephan, Subspace Theorems.
Copyright (c) 2026 Ralf Stephan.
https://github.com/rwst/Subspace-Theorems/tree/c98e05fbc89b07c4fca5f45e9a1d0bf7ac97c0ba
Adapted to Lean 4.33.1 and Mathlib 0df444a. Modules are combined and
supporting results are selected following the elaborated dependencies.
The upstream license follows.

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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

namespace Height
open AdmissibleAbsValues Real Function

private lemma finiteAbsoluteSupport {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  fun_prop (disch := exact hx)

end Height

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Arakelov.lean
section




section

namespace NumberField

open Finset Function Height Real

variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']


noncomputable def arakelovMulHeight (x : ι → K) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 1 else
    (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)

lemma arakelovMulHeight_eq {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight x =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  simp [arakelovMulHeight, hx]

@[simp]
lemma arakelovMulHeight_zero : arakelovMulHeight (0 : ι → K) = 1 := by
  simp [arakelovMulHeight]








private lemma sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ 2) ^ ((n : ℝ) / 2) = a ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring



section Smul

variable {κ : Type*}

omit [NumberField K] in
private lemma iSup_smul_eq {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    [NonnegHomClass F K ℝ] (v : F) (c : K) (x : κ → K) :
    ⨆ i, v ((c • x) i) = v c * ⨆ i, v (x i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (apply_nonneg v c)]


private lemma prod_infinitePlace_mul_finprod_iSup_smul [Finite κ] {x : κ → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (∏ v : InfinitePlace K, v c ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v ((c • x) i) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have hA : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact prod_pos fun v _ ↦ pow_pos
      ((v.pos_iff.mpr hi).trans_le (Finite.le_ciSup_of_le i le_rfl)) _
  have h := Height.mulHeight_smul_eq_mulHeight x hc
  rw [NumberField.mulHeight_eq hcx, NumberField.mulHeight_eq hx] at h
  simp only [iSup_smul_eq, mul_pow, prod_mul_distrib] at h ⊢
  exact mul_left_cancel₀ hA.ne' (by linear_combination h)


lemma arakelovMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovMulHeight (c • x) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have harch (v : InfinitePlace K) :
      (∑ i, v ((c • x) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = v c ^ v.mult * (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
    have hsum : ∑ i, v ((c • x) i) ^ 2 = v c ^ 2 * ∑ i, v (x i) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [mul_pow]
    rw [hsum, Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_div_two (apply_nonneg v c) v.mult]
  rw [arakelovMulHeight_eq hcx, arakelovMulHeight_eq hx]
  simp only [harch, prod_mul_distrib]
  rw [mul_right_comm, prod_infinitePlace_mul_finprod_iSup_smul hx hc, mul_comm]







end Smul




lemma one_le_arakelovMulHeight (x : ι → K) : 1 ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have hx' : (x i)⁻¹ • x ≠ 0 := by simp [hi, hx]
  have hi' : ((x i)⁻¹ • x) i = 1 := by simp [hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), arakelovMulHeight_eq hx']
  refine one_le_mul_of_one_le_of_one_le (Finset.one_le_prod fun v _ ↦ ?_)
    (one_le_finprod fun v ↦ Finite.le_ciSup_of_le i (by simp [hi']))
  have h1 : (1 : ℝ) ≤ ∑ j, v (((x i)⁻¹ • x) j) ^ 2 :=
    le_trans (le_of_eq (by simp [hi']))
      (single_le_sum (f := fun j ↦ v (((x i)⁻¹ • x) j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i))
  exact Real.one_le_rpow h1 (by positivity)

lemma arakelovMulHeight_pos (x : ι → K) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x






lemma arakelovMulHeight_comp_equiv (e : ι ≃ ι') (x : ι' → K) :
    arakelovMulHeight (x ∘ e) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : x ∘ e ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact ne_iff.mpr ⟨e.symm i, by simpa using hi⟩
  have hsum (v : InfinitePlace K) : ∑ i, v (x (e i)) ^ 2 = ∑ i, v (x i) ^ 2 :=
    e.sum_comp fun i ↦ v (x i) ^ 2
  have hsup (v : FinitePlace K) : ⨆ i, v (x (e i)) = ⨆ i, v (x i) :=
    e.iSup_congr (congrFun rfl)
  rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hx']
  simp only [comp_apply, hsum, hsup]

















section Comparison



omit [NumberField K] in

private lemma sum_pow_two_le_card_mul (v : InfinitePlace K) (x : ι → K) :
    ∑ i, v (x i) ^ 2 ≤ (Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  rw [← card_univ, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
  gcongr
  exact Finite.le_ciSup_of_le i le_rfl



omit [NumberField K] in
private lemma sum_rpow_le_card_rpow_mul (v : InfinitePlace K) (x : ι → K) :
    (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  have hc : ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult
      = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) := by
    rw [← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) v.mult,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ((Fintype.card ι : ℝ) * (⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_pow_two_le_card_mul v x)
          (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (v.mult / 2 : ℝ) * ((⨆ i, v (x i)) ^ 2) ^ (v.mult / 2 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult := by
        rw [hc, sq_rpow_div_two h0 v.mult]




private lemma prod_sum_rpow_le (x : ι → K) :
    ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
        ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
  calc ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)
      ≤ ∏ v : InfinitePlace K,
          ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult * (⨆ i, v (x i)) ^ v.mult :=
        Finset.prod_le_prod (fun v _ ↦ by positivity) fun v _ ↦ sum_rpow_le_card_rpow_mul v x
    _ = (∏ v : InfinitePlace K, ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) ^ v.mult) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := prod_mul_distrib
    _ = (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) *
          ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
        congr 1
        rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ ((1 : ℝ) / 2)) (Module.finrank ℚ K),
          ← Real.rpow_mul (by positivity), totalWeight_eq_finrank]
        congr 1
        ring

omit [Fintype ι] in
private lemma finprod_finitePlace_nonneg (x : ι → K) :
    (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
  finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)




lemma arakelovMulHeight_le_mulHeight [Nonempty ι] (x : ι → K) :
    arakelovMulHeight x ≤
      (Fintype.card ι : ℝ) ^ ((totalWeight K : ℝ) / 2) * Height.mulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [arakelovMulHeight_zero, Height.mulHeight_zero, mul_one]
    exact Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) (by positivity)
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prod_sum_rpow_le x) (finprod_finitePlace_nonneg x)









end Comparison



















































end NumberField



namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

private lemma arakelovMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovMulHeight a.val = NumberField.arakelovMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ arakelovMulHeight_smul_eq _ ht



-- We do not expose the bodies of these definitions so that we can keep the "_aux" lemmas
-- above private.


noncomputable def arakelovMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovMulHeight r.val) arakelovMulHeight_aux



lemma arakelovMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight (mk K x hx) = NumberField.arakelovMulHeight x := by
  rfl





lemma one_le_arakelovMulHeight (x : Projectivization K (ι → K)) : 1 ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.one_le_arakelovMulHeight _

lemma arakelovMulHeight_pos (x : Projectivization K (ι → K)) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x



















end Projectivization



namespace Mathlib.Meta.Positivity

open Lean.Meta Qq













end Mathlib.Meta.Positivity





















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Extension.lean
section




section

namespace NumberField

open Finset Function Height InfinitePlace Module

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Finite ι]



section Archimedean

private lemma prod_embeddings_eq {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) = ∏ w : InfinitePlace K, f w ^ w.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ ↦ f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_mk_eq]

open scoped Classical in

private lemma card_filter_comp_eq (ψ : K →+* ℂ) :
    #{φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ} = finrank K L := by
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ ↦ ?_) AlgHom.coe_ringHom_injective.injOn
    (fun φ hφ ↦ ?_)).symm
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    ext r
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hφ
    exact ⟨⟨φ, fun r ↦ by simp [RingHom.algebraMap_toAlgebra, ← hφ]⟩, mem_univ _, rfl⟩

open scoped Classical in
private lemma prod_comp_eq_prod_pow (F : (K →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, F (φ.comp (algebraMap K L)) = (∏ ψ : K →+* ℂ, F ψ) ^ finrank K L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L))
    (fun φ ↦ F (φ.comp (algebraMap K L))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_comp_eq]


theorem prod_infinitePlace_pow_mult_eq (f : InfinitePlace K → ℝ) (g : InfinitePlace L → ℝ)
    (h : ∀ φ : L →+* ℂ, g (InfinitePlace.mk φ) = f (InfinitePlace.mk (φ.comp (algebraMap K L)))) :
    ∏ w : InfinitePlace L, g w ^ w.mult = (∏ v : InfinitePlace K, f v ^ v.mult) ^ finrank K L := by
  rw [← prod_embeddings_eq (K := L) g, ← prod_embeddings_eq (K := K) f,
    ← prod_comp_eq_prod_pow (fun ψ ↦ f (InfinitePlace.mk ψ))]
  exact Finset.prod_congr rfl fun φ _ ↦ h φ

omit [Finite ι] in
private lemma prod_infinitePlace_algebraMap (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L :=
  prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ iSup_congr fun i ↦ by simp [InfinitePlace.apply]

end Archimedean



section NonArchimedean

private lemma absNorm_map_eq (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ finrank K L := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_algebraMap, map_pow,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

omit [NumberField K] [NumberField L] in
private lemma coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) = algebraMap K L (a : K) :=
  (IsScalarTower.algebraMap_apply K K L a).symm

private lemma finprod_finitePlace_algebraMap_int {y : ι → 𝓞 K} (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (y i : K)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (y i : K)) ^ finrank K L := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have hy' : (fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (hinj (h.trans (map_zero _).symm))⟩
  have hspan : Ideal.span (Set.range fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hK := absNorm_mul_finprod_finitePlace_eq_one hy
  have hL := absNorm_mul_finprod_finitePlace_eq_one hy'
  rw [hspan, absNorm_map_eq] at hL
  simp_rw [coe_algebraMap_ringOfIntegers (L := L)] at hL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    have : Ideal.span (Set.range y) ≠ ⊥ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact fun h ↦ hi (by simpa using (Ideal.span_eq_bot.mp h) (y i) ⟨i, rfl⟩)
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr this
  refine mul_left_cancel₀ (pow_ne_zero (finrank K L) hN) ?_
  rw [← mul_pow, hK, one_pow]
  exact_mod_cast hL

end NonArchimedean




private lemma exists_integer_tuple (x : ι → K) :
    ∃ (d : K) (y : ι → 𝓞 K), d ≠ 0 ∧ ∀ i, (y i : K) = d * x i := by
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.univ : Finset ι) x
  refine ⟨algebraMap (𝓞 K) K (b : 𝓞 K), fun i ↦ (hb i (Finset.mem_univ i)).choose, ?_, fun i ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.coe_ne_zero b)
  · have h := (hb i (Finset.mem_univ i)).choose_spec
    rw [show (((hb i (Finset.mem_univ i)).choose : 𝓞 K) : K)
      = algebraMap (𝓞 K) K (hb i (Finset.mem_univ i)).choose from rfl, h, Algebra.smul_def]

private lemma mulHeight_pow_finrank_int (y : ι → 𝓞 K) :
    Height.mulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = Height.mulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [NumberField.mulHeight_eq hz, NumberField.mulHeight_eq hz', mul_pow,
    prod_infinitePlace_algebraMap (L := L), finprod_finitePlace_algebraMap_int hy]


theorem mulHeight_pow_finrank (x : ι → K) :
    Height.mulHeight x ^ finrank K L = Height.mulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := _root_.funext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : Height.mulHeight (fun i ↦ (y i : K)) = Height.mulHeight x :=
    h1 ▸ Height.mulHeight_smul_eq_mulHeight x hd
  have e2 : Height.mulHeight (fun i ↦ algebraMap K L (y i : K))
      = Height.mulHeight (algebraMap K L ∘ x) :=
    h2 ▸ Height.mulHeight_smul_eq_mulHeight _ hd'
  rw [← e1, ← e2]
  exact mulHeight_pow_finrank_int y









































end NumberField

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Absolute.lean
section




section

namespace NumberField

open Function IntermediateField Module



section Def

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]


private lemma numberField_adjoin_range {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    NumberField (adjoin ℚ (Set.range x)) :=
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
  {}








private lemma absMulHeight_def {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i))
    [NumberField (adjoin ℚ (Set.range x))] :
    absMulHeight x =
      Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹ := by
  rw [absMulHeight, dif_pos hx]

open scoped Classical in

lemma absMulHeight_eq_one_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absMulHeight x = 1 := by
  rw [absMulHeight, dif_neg hx]



end Def













section FieldOfDefinition

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]


private lemma rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp



end FieldOfDefinition

section NumberFieldBase

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]


theorem absMulHeight_eq (x : ι → K) :
    absMulHeight x = Height.mulHeight x ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦ Algebra.IsIntegral.isIntegral _
  have := numberField_adjoin_range hint
  have : Module.Finite (adjoin ℚ (Set.range x)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) K) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = x := rfl
  rw [absMulHeight_def hint]
  conv_rhs => rw [← hcomp]
  rw [← mulHeight_pow_finrank, ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) K,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := K)).ne']



end NumberFieldBase


























section Basic

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

lemma one_le_absMulHeight (x : ι → K) : 1 ≤ absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := numberField_adjoin_range hx
    rw [absMulHeight_def hx]
    exact Real.one_le_rpow (Height.one_le_mulHeight _) (by positivity)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

lemma absMulHeight_pos (x : ι → K) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x



















































end Basic

end NumberField



namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]





-- We do not expose the bodies of these definitions so that we can keep the "_aux" lemmas
-- above private.
























end Projectivization



namespace Mathlib.Meta.Positivity

open Lean.Meta Qq









end Mathlib.Meta.Positivity



namespace NumberField

















end NumberField

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Plucker.lean
section




section

open _root_.Module









namespace exteriorPower

























section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]




theorem plucker_apply (k : ℕ) (v : Fin k → (ι → R)) (s : Set.powersetCard ι k) :
    plucker k v s = (Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [plucker, Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp












theorem plucker_eq_smul_iff (k : ℕ) (c : R) (v w : Fin k → (ι → R)) :
    plucker k v = c • plucker k w ↔ ιMulti R k v = c • ιMulti R k w := by
  rw [plucker, plucker, ← map_smul]
  exact (LinearEquiv.injective _).eq_iff


theorem plucker_smul (k : ℕ) (c : Fin k → R) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) :
    plucker k (fun i ↦ c i • v i) s = (∏ i, c i) * plucker k v s := by
  rw [plucker, plucker,
    show ((ιMulti R k) fun i ↦ c i • v i) = (∏ i, c i) • (ιMulti R k) v from
      MultilinearMap.map_smul_univ (ιMulti R k).toMultilinearMap c v]
  simp

variable {K : Type*} [Field K] {k : ℕ} {v : Fin k → (ι → K)}







end Plucker

end exteriorPower

namespace Submodule

open exteriorPower











variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}


private lemma exists_plucker_eq_smul (hV : finrank K V = k) (b b' : Basis (Fin k) K V) :
    ∃ c : K, plucker k (fun i ↦ ((b' i : ι → K))) = c • plucker k fun i ↦ ((b i : ι → K)) := by
  have h1 : finrank K (⋀[K]^k V) = 1 := by rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ιMulti K k ⇑b)
    (ιMulti_ne_zero b.linearIndependent)).1 h1 (ιMulti K k ⇑b')
  refine ⟨c, (plucker_eq_smul_iff ..).2 ?_⟩
  have := congrArg (exteriorPower.map k V.subtype) hc
  rwa [map_smul, map_apply_ιMulti, map_apply_ιMulti, eq_comm] at this




theorem pluckerPoint_eq_mk (hV : finrank K V = k) (b : Basis (Fin k) K V)
    (hb : plucker k (fun i ↦ ((b i : ι → K))) ≠ 0) :
    pluckerPoint V hV = Projectivization.mk K (plucker k fun i ↦ ((b i : ι → K))) hb := by
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hV b (finBasisOfFinrankEq K V hV)
  refine ((Projectivization.mk_eq_mk_iff' K _ _ _ hb).2 ⟨c, hc.symm⟩)


theorem pluckerPoint_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v)
    (hV : finrank K (Submodule.span K (Set.range v)) = k) :
    pluckerPoint (Submodule.span K (Set.range v)) hV =
      Projectivization.mk K (plucker k v) (plucker_ne_zero hv) := by
  have hfun : (fun i ↦ ((Basis.span hv i : ι → K))) = v :=
    _root_.funext fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  rw [pluckerPoint_eq_mk hV (Basis.span hv) (by rw [hfun]; exact plucker_ne_zero hv)]
  simp only [hfun]







end Submodule















end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Subspace.lean
section




section

open _root_.Module



namespace Set.powersetCard



end Set.powersetCard

namespace Projectivization

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]





end Projectivization

namespace Submodule

open exteriorPower









variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}













































section Arakelov

variable [NumberField K]


noncomputable def arakelovMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovMulHeight (V.pluckerPoint rfl)



theorem arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovMulHeight = Projectivization.arakelovMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl







theorem arakelovMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.arakelovMulHeight :=
  Projectivization.arakelovMulHeight_pos _


















theorem arakelovMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovMulHeight = NumberField.arakelovMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.arakelovMulHeight_mk]







end Arakelov















































end Submodule















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Matrix.lean
section




section

open Finset Function Height AdmissibleAbsValues Real

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}





end Height

namespace Matrix

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {m n p m' n' : Type*}































section Basic

variable [Finite m] [Finite n]



theorem mulHeight_pos (A : Matrix m n K) : 0 < mulHeight A := Height.mulHeight_pos _



























end Basic































end Matrix

namespace Matrix

variable {K : Type*} [Field K] [NumberField K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

































end Matrix





























end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/RowSpace.lean
section




section

namespace Matrix

open _root_.Module Submodule exteriorPower



section Minors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl



end Minors












































section Rank

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}




theorem exists_submatrix_row_linearIndependent (A : Matrix (Fin m) ι K) :
    ∃ (R : ℕ) (f : Fin R → Fin m), A.rank = R ∧
      LinearIndependent K (A.submatrix f id).row ∧
      span K (Set.range (A.submatrix f id).row) = span K (Set.range A.row) := by
  classical
  obtain ⟨b, -, -, hsp, hind⟩ :=
    exists_linearIndepOn_extension (K := K) (v := A.row) (linearIndepOn_empty K A.row)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  set s : Finset (Fin m) := b.toFinset with hs
  set R : ℕ := s.card with hR
  set E : Fin R ≃ ↥b :=
    (s.orderIsoOfFin hR.symm).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ Set.mem_toFinset)
    with hE
  have hindB : LinearIndependent K (A.submatrix (fun i ↦ (E i : Fin m)) id).row :=
    hind.comp E E.injective
  have hrange : Set.range (fun i : Fin R ↦ ((E i : Fin m))) = b := by
    rw [show (fun i : Fin R ↦ ((E i : Fin m))) = Subtype.val ∘ E from rfl,
      Set.range_comp, E.range_eq_univ, Set.image_univ, Subtype.range_coe]
  have himg : Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row = A.row '' b := by
    rw [show (A.submatrix (fun i ↦ (E i : Fin m)) id).row
        = A.row ∘ (fun i : Fin R ↦ ((E i : Fin m))) from rfl, Set.range_comp, hrange]
  have hspanB : span K (Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row)
      = span K (Set.range A.row) := by
    rw [himg]
    refine le_antisymm (span_mono ?_) (span_le.2 ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rw [← Set.image_univ]
      exact hsp
  refine ⟨R, fun i ↦ (E i : Fin m), ?_, hindB, hspanB⟩
  rw [rank_eq_finrank_span_row, ← hspanB, finrank_span_eq_card hindB, Fintype.card_fin]



end Rank





















section ArakelovHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}


theorem arakelovMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovMulHeight =
      NumberField.arakelovMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovMulHeight_span_range hA]
  exact congrArg _ (funext (plucker_row_eq_det_submatrix A))







end ArakelovHeight















end Matrix















end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Duality.lean
section




section

open Finset Module Set.powersetCard exteriorPower

namespace Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}





end Height

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*}

section Arakelov

variable [NumberField K] [Fintype ι]


theorem arakelovMulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K}
    (h : ∀ i, y i = x i ∨ y i = -x i) : arakelovMulHeight y = arakelovMulHeight x := by
  have hinf (v : InfinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; exact v.1.map_neg _
  have hfin (v : FinitePlace K) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi]; simp
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [arakelovMulHeight_eq hx, arakelovMulHeight_eq hy]
    congr 1
    · exact Finset.prod_congr rfl fun v _ ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [hinf v i]]
    · exact finprod_congr fun v ↦ iSup_congr (hfin v)



end Arakelov











end NumberField

namespace Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}


private lemma mul_eq_submatrix_mul_submatrix {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]

variable [LinearOrder ι]


private noncomputable def enumEquiv {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private lemma enumEquiv_inl {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    enumEquiv hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a

private lemma enumEquiv_inr {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    enumEquiv hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b


private theorem det_submatrix_inl_eq_mul (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (enumEquiv hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (enumEquiv hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, enumEquiv_inl, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, enumEquiv_inl]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, enumEquiv_inr, hne]
    · simp [hE, enumEquiv_inr, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, mul_eq_submatrix_mul_submatrix C E (enumEquiv hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

end Matrix

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]

omit [Fintype ι] in

private lemma det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp


private lemma isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← mul_eq_submatrix_mul_submatrix, hCD, Matrix.det_one]

omit [Fintype r] in

private lemma linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h


private lemma eq_sum_dotProduct_smul_row {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← mul_eq_submatrix_mul_submatrix, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

end Matrix

namespace Submodule

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}


theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]




private lemma span_le_ker_piEquiv {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv


private lemma exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (_root_.funext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]

variable [LinearOrder ι]

omit [LinearOrder ι] in

private lemma span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := span_le_ker_piEquiv (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.eq_sum_dotProduct_smul_row hCD hcard x] at hmem


theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl

end Submodule

namespace Submodule

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]


private lemma exists_plucker_pair (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩











section Arakelov

variable [NumberField K]


theorem arakelovMulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).arakelovMulHeight =
      V.arakelovMulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, arakelovMulHeight_span_range hv, arakelovMulHeight_span_range hw,
    NumberField.arakelovMulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    NumberField.arakelovMulHeight_smul_eq _ hc, NumberField.arakelovMulHeight_comp_equiv]



end Arakelov











end Submodule

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]


theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm

end Submodule

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}

omit [LinearOrder ι] in

theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ _root_.funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.span_le_ker_piEquiv (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker











section Arakelov

variable [NumberField K]


theorem arakelovMulHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).arakelovMulHeight =
      (Submodule.span K (Set.range A.row)).arakelovMulHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.arakelovMulHeight_comap_piEquiv_dualAnnihilator]



end Arakelov











end Matrix























end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/Extraction.lean
section




section

open _root_.Module Submodule

section Selection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]


theorem exists_linearIndependent_comp_of_lt_finrank_span
    {n : ℕ} (u : Fin n → V) {k : ℕ} (m : Fin k → ℕ)
    (hm : ∀ j : Fin k, j.val < finrank K (span K (u '' {i : Fin n | i.val ≤ m j}))) :
    ∃ s : Fin k → Fin n, LinearIndependent K (u ∘ s) ∧ ∀ j : Fin k, (s j).val ≤ m j := by
  induction k with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨s', hs'ind, hs'le⟩ := ih (m ∘ Fin.castSucc) fun j ↦ hm j.castSucc
    -- Some `u i` with `i ≤ m (last k)` avoids the span of the vectors selected so far, since that
    -- span has dimension at most `k` while the first `m (last k) + 1` vectors span more.
    have hex : ∃ i : Fin n, i.val ≤ m (Fin.last k) ∧ u i ∉ span K (Set.range (u ∘ s')) := by
      by_contra hcon
      push Not at hcon
      have hsub : span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)}) ≤
          span K (Set.range (u ∘ s')) := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hcon i hi
      have hfin : Module.Finite K (span K (Set.range (u ∘ s'))) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h1 : finrank K (span K (u '' {i : Fin n | i.val ≤ m (Fin.last k)})) ≤
          finrank K (span K (Set.range (u ∘ s'))) :=
        Submodule.finrank_mono hsub
      have h2 : finrank K (span K (Set.range (u ∘ s'))) ≤ k := by
        classical
        calc finrank K (span K (Set.range (u ∘ s')))
            ≤ (Set.range (u ∘ s')).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin k) := by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
          _ = k := by simp
      have h3 := hm (Fin.last k)
      rw [Fin.val_last] at h3
      omega
    obtain ⟨i, hile, hinot⟩ := hex
    refine ⟨Fin.snoc s' i, ?_, ?_⟩
    · have hcomp : u ∘ Fin.snoc s' i = Fin.snoc (u ∘ s') (u i) := Fin.comp_snoc u s' i
      rw [hcomp]
      exact linearIndependent_finSnoc.mpr ⟨hs'ind, hinot⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simpa using hile
      | cast j' => simpa using hs'le j'

end Selection

section RestrictScalars

variable {F K E V W : Type*}
variable [Field F] [Field K] [Field E]
variable [Algebra F K] [Algebra F E] [FiniteDimensional F K]
variable [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
variable [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]


theorem LinearIndependent.fintype_card_le_finrank_mul_finrank_span
    (f : V →ₗ[F] W) {ι : Type*} [Fintype ι] {u : ι → V}
    (h : LinearIndependent E (f ∘ u)) :
    Fintype.card ι ≤ finrank F K * finrank K (span K (Set.range u)) := by
  classical
  set S : Submodule K V := span K (Set.range u) with hS
  have : Module.Finite K S := FiniteDimensional.span_of_finite K (Set.finite_range u)
  have : Module.Finite F S := Module.Finite.trans K S
  -- The `F`-linear restriction of `f` to `S`, whose range contains every `f (u i)`.
  let g : S →ₗ[F] W := f.comp ((S.subtype).restrictScalars F)
  let b := Module.finBasis F S
  -- Everything in the image of `g` is an `E`-combination of the `finrank F S` vectors `g (b j)`,
  -- because `F`-scalars act through `E` by the tower `F ⊆ E`.
  have hg : ∀ s : S, g s ∈ span E (Set.range (g ∘ b)) := by
    intro s
    have hsum : g s = ∑ j, b.repr s j • g (b j) := by
      conv_lhs => rw [← b.sum_repr s, map_sum]
      simp only [map_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← algebraMap_smul E (b.repr s j) (g (b j))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hmem : ∀ i, (f ∘ u) i ∈ span E (Set.range (g ∘ b)) := by
    intro i
    have hui : u i ∈ S := subset_span (Set.mem_range_self i)
    simpa [g] using hg ⟨u i, hui⟩
  have h1 : Fintype.card ι = finrank E (span E (Set.range (f ∘ u))) :=
    (finrank_span_eq_card h).symm
  have h2 : span E (Set.range (f ∘ u)) ≤ span E (Set.range (g ∘ b)) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have : Module.Finite E (span E (Set.range (g ∘ b))) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have h3 : finrank E (span E (Set.range (f ∘ u))) ≤ finrank E (span E (Set.range (g ∘ b))) :=
    Submodule.finrank_mono h2
  have h4 : finrank E (span E (Set.range (g ∘ b))) ≤ finrank F S := by
    calc finrank E (span E (Set.range (g ∘ b)))
        ≤ (Set.range (g ∘ b)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin (finrank F S)) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
      _ = finrank F S := by simp
  have h5 : finrank F K * finrank K S = finrank F S := Module.finrank_mul_finrank F K S
  omega


theorem LinearIndependent.exists_linearIndependent_comp_finrank_mul
    (f : V →ₗ[F] W) {k : ℕ} {u : Fin (finrank F K * k) → V}
    (h : LinearIndependent E (f ∘ u)) :
    ∃ s : Fin k → Fin (finrank F K * k), LinearIndependent K (u ∘ s) ∧
      ∀ j : Fin k, (s j).val ≤ finrank F K * j.val := by
  have hd1 : 1 ≤ finrank F K := Module.finrank_pos
  refine exists_linearIndependent_comp_of_lt_finrank_span u (fun j ↦ finrank F K * j.val) ?_
  intro j
  have hjk : j.val + 1 ≤ k := j.isLt
  have hjn : finrank F K * j.val + 1 ≤ finrank F K * k := by
    calc finrank F K * j.val + 1 ≤ finrank F K * j.val + finrank F K := by omega
      _ = finrank F K * (j.val + 1) := by rw [Nat.mul_succ]
      _ ≤ finrank F K * k := Nat.mul_le_mul_left _ hjk
  -- Restrict to the first `d * j + 1` vectors and apply the counting half.
  let e : Fin (finrank F K * j.val + 1) → Fin (finrank F K * k) :=
    fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩
  have he : Function.Injective e := fun a b hab ↦ by simpa [e, Fin.ext_iff] using hab
  have hcount := LinearIndependent.fintype_card_le_finrank_mul_finrank_span (K := K) f
    (h.comp e he)
  have hrange : (Set.range fun i ↦ u (e i)) =
      u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, Nat.lt_succ_iff.mp i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hei : e ⟨i.val, Nat.lt_succ_of_le hi⟩ = i := Fin.ext rfl
      simpa using congrArg u hei
  rw [hrange, Fintype.card_fin] at hcount
  by_contra hcon
  push Not at hcon
  have hmul : finrank F K * finrank K (span K
      (u '' {i : Fin (finrank F K * k) | i.val ≤ finrank F K * j.val})) ≤
      finrank F K * j.val :=
    Nat.mul_le_mul_left _ hcon
  omega

end RestrictScalars

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/AdaptedBasis.lean
section




section

open _root_.Module Set Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ZLattice



omit [NormedSpace ℝ E] in

theorem discreteTopology_of_le {L N : Submodule ℤ E} [DiscreteTopology L] (h : N ≤ L) :
    DiscreteTopology N := by
  refine DiscreteTopology.of_continuous_injective (f := fun x : N ↦ (⟨(x : E), h x.2⟩ : L))
    (continuous_subtype_val.subtype_mk _) fun x y hxy ↦ ?_
  have hxy' : (x : E) = (y : E) := congrArg (fun z : L ↦ (z : E)) hxy
  exact Subtype.ext hxy'


theorem finrank_int_eq_finrank_real [FiniteDimensional ℝ E] {L N : Submodule ℤ E}
    [DiscreteTopology L] (h : N ≤ L) : finrank ℤ N = finrank ℝ (span ℝ (N : Set E)) := by
  have hdisc : DiscreteTopology (span ℤ (N : Set E)) := by
    rw [Submodule.span_eq]
    exact discreteTopology_of_le h
  have h2 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at h2
  exact h2.symm



































end ZLattice

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/QuotientFubini.lean
section




section

open MeasureTheory Measure Module Set

open scoped ENNReal Pointwise

namespace ZLattice

section Lattice

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]


private theorem measurableSet_add_lattice (M : Submodule ℤ G) [Countable M] {A : Set G}
    (hA : MeasurableSet A) : MeasurableSet (A + (M : Set G)) := by
  have h : A + (M : Set G) = ⋃ l : M, (fun x ↦ x - (l : G)) ⁻¹' A := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, l, hl, he⟩ ↦ ⟨⟨l, hl⟩, by simp only [← he]; simpa using ha⟩,
      fun ⟨l, hx⟩ ↦ ⟨x - (l : G), hx, l, l.2, by abel⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun l ↦ hA.preimage (measurable_id.sub_const _)

omit [MeasurableSpace G] [BorelSpace G] in

private theorem preimage_vadd_add_lattice (M : Submodule ℤ G) {Y : Set G} (g : M) :
    (fun x ↦ g +ᵥ x) ⁻¹' (Y + (M : Set G)) = Y + (M : Set G) := by
  ext x
  constructor
  · rintro ⟨a, ha, l, hl, he⟩
    have he' : a + l = (g : G) + x := he
    refine ⟨a, ha, l - (g : G), Submodule.sub_mem _ hl g.2, ?_⟩
    change a + (l - (g : G)) = x
    linear_combination (norm := abel) he'
  · rintro ⟨a, ha, l, hl, rfl⟩
    refine ⟨a, ha, (g : G) + l, Submodule.add_mem _ g.2 hl, ?_⟩
    change a + ((g : G) + l) = (g : G) + (a + l)
    abel

omit [MeasurableSpace G] [BorelSpace G] in

private theorem mem_add_lattice_iff (M : Submodule ℤ G) {A : Set G} {v : G} (hv : v ∈ M) (x : G) :
    v + x ∈ A + (M : Set G) ↔ x ∈ A + (M : Set G) := by
  constructor
  · rintro ⟨a, ha, l, hl, h⟩
    refine ⟨a, ha, l - v, Submodule.sub_mem _ hl hv, ?_⟩
    simp only at h ⊢
    linear_combination (norm := abel) h
  · rintro ⟨a, ha, l, hl, rfl⟩
    exact ⟨a, ha, v + l, Submodule.add_mem _ hv hl, by simp; abel⟩

omit [MeasurableSpace G] [BorelSpace G] in

private theorem existsUnique_of_eq {M N : Submodule ℤ G} (h : M = N) {F : Set G} {x : G}
    (hM : ∃! v : M, (v : G) + x ∈ F) : ∃! v : N, (v : G) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : G), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : G) ∈ M := h ▸ w.2
  have hwu : (⟨(w : G), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : G)) hwu)

end Lattice

section Descent

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]


theorem measure_inter_add_eq_of_separated (μ : Measure E) [μ.IsAddLeftInvariant]
    {Λ L : Submodule ℤ E} [Countable Λ] [Countable L] (hΛL : Λ ≤ L) {FΛ FL : Set E}
    (hΛ : ∀ x : E, ∃! v : Λ, (v : E) + x ∈ FΛ) (hL : ∀ x : E, ∃! v : L, (v : E) + x ∈ FL)
    (hmΛ : MeasurableSet FΛ) (hmL : MeasurableSet FL) (hfin : μ FL ≠ ⊤) {A : Set E}
    (hA : MeasurableSet A) (hsep : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ L → x - y ∈ Λ) :
    μ (FΛ ∩ (A + (Λ : Set E))) = μ (FL ∩ (A + (L : Set E))) := by
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  set SΛ : Set E := A + (Λ : Set E) with hSΛ
  set SL : Set E := A + (L : Set E) with hSL
  have hsub : SΛ ⊆ SL := Set.add_subset_add_left fun l hl ↦ hΛL hl
  have hmSΛ : MeasurableSet SΛ := measurableSet_add_lattice Λ hA
  have hmSL : MeasurableSet SL := measurableSet_add_lattice L hA
  set D : Set E := (FΛ ∩ SΛ) ∪ (FL \ SL) with hD
  have hfd : IsAddFundamentalDomain L D μ := by
    refine IsAddFundamentalDomain.mk' ((hmΛ.inter hmSΛ).union (hmL.diff hmSL)).nullMeasurableSet
      fun x ↦ ?_
    by_cases hx : x ∈ SL
    · have hmemL : ∀ v : L, (v : E) + x ∈ SL := fun v ↦ (mem_add_lattice_iff L v.2 x).2 hx
      have hiff : ∀ y : E, y ∈ SL → (y ∈ D ↔ y ∈ FΛ ∩ SΛ) := fun y hy ↦ by
        simp only [hD, Set.mem_union, Set.mem_sdiff, hy, not_true_eq_false, and_false, or_false]
      have huniq2 : ∀ v v' : L, (v : E) + x ∈ FΛ ∩ SΛ → (v' : E) + x ∈ FΛ ∩ SΛ → v = v' := by
        intro v v' h1 h2
        obtain ⟨a₁, ha₁, c₁, hc₁, he₁⟩ := h1.2
        obtain ⟨a₂, ha₂, c₂, hc₂, he₂⟩ := h2.2
        have he₁' : a₁ + c₁ = (v : E) + x := he₁
        have he₂' : a₂ + c₂ = (v' : E) + x := he₂
        have hd1 : a₁ - a₂ = ((v : E) - (v' : E)) - (c₁ - c₂) := by
          linear_combination (norm := abel) he₁' - he₂'
        have hdiff : a₁ - a₂ ∈ L := by
          rw [hd1]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ v.2 v'.2)
            (hΛL (Submodule.sub_mem _ hc₁ hc₂))
        have hs := hsep a₁ ha₁ a₂ ha₂ hdiff
        have hw : (v : E) - (v' : E) ∈ Λ := by
          have hd2 : (v : E) - (v' : E) = (a₁ - a₂) + (c₁ - c₂) := by
            linear_combination (norm := abel) he₂' - he₁'
          rw [hd2]
          exact Submodule.add_mem _ hs (Submodule.sub_mem _ hc₁ hc₂)
        obtain ⟨u', -, huq⟩ := hΛ ((v' : E) + x)
        have e1 : (⟨(v : E) - (v' : E), hw⟩ : Λ) = u' := by
          refine huq _ ?_
          change ((v : E) - (v' : E)) + ((v' : E) + x) ∈ FΛ
          rw [show ((v : E) - (v' : E)) + ((v' : E) + x) = (v : E) + x from by abel]
          exact h1.1
        have e2 : (0 : Λ) = u' := by
          refine huq _ ?_
          change ((0 : Λ) : E) + ((v' : E) + x) ∈ FΛ
          simpa using h2.1
        have h4 : (v : E) - (v' : E) = 0 := by
          have h5 := congrArg (fun z : Λ ↦ (z : E)) (e1.trans e2.symm)
          simpa using h5
        exact Subtype.ext (sub_eq_zero.1 h4)
      obtain ⟨a, ha, l, hl, hx'⟩ := hx
      have hx'' : a + l = x := hx'
      obtain ⟨u, hu, -⟩ := hΛ a
      have hex : ∃ v : L, (v : E) + x ∈ FΛ ∩ SΛ := by
        refine ⟨⟨(u : E) - l, Submodule.sub_mem _ (hΛL u.2) hl⟩, ?_⟩
        change ((u : E) - l) + x ∈ FΛ ∩ SΛ
        rw [show ((u : E) - l) + x = (u : E) + a from by rw [← hx'']; abel]
        exact ⟨hu, ⟨a, ha, (u : E), u.2, add_comm _ _⟩⟩
      obtain ⟨v₀, hv₀⟩ := hex
      exact ⟨v₀, (hiff _ (hmemL _)).2 hv₀, fun v hv ↦ huniq2 v v₀ ((hiff _ (hmemL v)).1 hv) hv₀⟩
    · have hmemL : ∀ v : L, (v : E) + x ∉ SL := fun v h ↦ hx ((mem_add_lattice_iff L v.2 x).1 h)
      have hiff : ∀ v : L, ((v : E) + x ∈ D ↔ (v : E) + x ∈ FL) := by
        intro v
        have h1 : (v : E) + x ∉ SΛ := fun h ↦ hmemL v (hsub h)
        rw [hD]
        simp only [Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h h1
          · exact h
        · exact fun h ↦ Or.inr ⟨h, hmemL v⟩
      obtain ⟨u, hu, huniq⟩ := hL x
      exact ⟨u, (hiff u).2 hu, fun v hv ↦ huniq v ((hiff v).1 hv)⟩
  have hdisj : Disjoint (FΛ ∩ SΛ) (FL \ SL) :=
    Set.disjoint_left.2 fun y hy hy' ↦ hy'.2 (hsub hy.2)
  have hunion : μ D = μ (FΛ ∩ SΛ) + μ (FL \ SL) := measure_union hdisj (hmL.diff hmSL)
  have hFL : μ FL = μ (FL ∩ SL) + μ (FL \ SL) := (measure_inter_add_sdiff FL hmSL).symm
  have hDeq : μ D = μ FL :=
    hfd.measure_eq (IsAddFundamentalDomain.mk' hmL.nullMeasurableSet hL)
  have hlt : μ (FL \ SL) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  rw [hunion, hFL] at hDeq
  exact (ENNReal.add_left_inj hlt).mp hDeq

end Descent

section Product

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] [FiniteDimensional ℝ W]


private instance countable_prod_bot (Λ : Submodule ℤ V) [Countable Λ] :
    Countable (Λ.prod (⊥ : Submodule ℤ W)) := by
  refine Function.Injective.countable
    (f := fun p : Λ.prod (⊥ : Submodule ℤ W) ↦ (⟨p.1.1, p.2.1⟩ : Λ)) ?_
  intro p q hpq
  have h1 : p.1.1 = q.1.1 := congrArg Subtype.val hpq
  have h2 : p.1.2 = 0 := p.2.2
  have h3 : q.1.2 = 0 := q.2.2
  exact Subtype.ext (Prod.ext h1 (h2.trans h3.symm))



omit [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in

private theorem preimage_prodMk_inter (Λ : Submodule ℤ V) (X : Set (V × W)) (z : W) {F : Set V} :
    (fun y ↦ (y, z)) ⁻¹' ((F ×ˢ (univ : Set W)) ∩
        (X + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W))))
      = F ∩ ({y | (y, z) ∈ X} + (Λ : Set V)) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_add, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, hp, l, ⟨hl₁, hl₂⟩, he⟩
    refine ⟨p.1, ?_, l.1, hl₁, ?_⟩
    · have hz : p.2 = z := by
        have := congrArg Prod.snd he
        simpa [hl₂] using this
      rwa [← hz]
    · have := congrArg Prod.fst he
      simpa using this
  · rintro ⟨a, ha, l, hl, he⟩
    exact ⟨(a, z), ha, (l, 0), ⟨hl, rfl⟩, by simp [he]⟩


theorem measure_inter_add_prod_eq_lintegral (μV : Measure V) [μV.IsAddHaarMeasure] (μW : Measure W)
    [μW.IsAddHaarMeasure] (Λ : Submodule ℤ V) [Countable Λ] {F : Set V} (hFm : MeasurableSet F)
    {X : Set (V × W)} (hX : MeasurableSet X) :
    (μV.prod μW) ((F ×ˢ (univ : Set W)) ∩ (X + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W))))
      = ∫⁻ z, μV (F ∩ ({y | (y, z) ∈ X} + (Λ : Set V))) ∂μW := by
  rw [Measure.prod_apply_symm ((hFm.prod MeasurableSet.univ).inter
    (measurableSet_add_lattice _ hX))]
  exact lintegral_congr fun z ↦ by rw [preimage_prodMk_inter Λ X z]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in

private theorem measure_inter_add_le (μ : Measure V) [μ.IsAddHaarMeasure] (Λ : Submodule ℤ V)
    [Countable Λ] {F : Set V} (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F)
    {X Y : Set V} (hY : MeasurableSet Y) {c : V} (hsub : ∀ y ∈ X, y + c ∈ Y) :
    μ (F ∩ (X + (Λ : Set V))) ≤ μ (F ∩ (Y + (Λ : Set V))) := by
  have : VAddInvariantMeasure Λ V μ := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup V μ)
  set Fc : Set V := (fun y ↦ y + (-c)) ⁻¹' F with hFc
  have hFcm : MeasurableSet Fc := hFm.preimage (measurable_id.add_const _)
  have hFcfd : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ Fc := by
    intro x
    obtain ⟨u, hu, huq⟩ := hF (x + (-c))
    refine ⟨u, ?_, fun w hw ↦ huq w ?_⟩
    · change ((u : V) + x) + (-c) ∈ F
      rw [show ((u : V) + x) + (-c) = (u : V) + (x + (-c)) from by abel]
      exact hu
    · change (w : V) + (x + (-c)) ∈ F
      rw [show (w : V) + (x + (-c)) = ((w : V) + x) + (-c) from by abel]
      exact hw
  have hstep : μ (F ∩ (X + (Λ : Set V)))
      = μ (Fc ∩ ((fun y ↦ y + (-c)) ⁻¹' (X + (Λ : Set V)))) := by
    rw [hFc, ← Set.preimage_inter]
    exact (measure_preimage_add_right μ (-c) _).symm
  rw [hstep]
  have hsub' : (fun y ↦ y + (-c)) ⁻¹' (X + (Λ : Set V)) ⊆ Y + (Λ : Set V) := by
    rintro y ⟨a, ha, l, hl, he⟩
    refine ⟨a + c, hsub a ha, l, hl, ?_⟩
    simp only at he ⊢
    linear_combination (norm := abel) he
  refine le_trans (measure_mono (Set.inter_subset_inter_right _ hsub')) (le_of_eq ?_)
  have h1 : IsAddFundamentalDomain Λ F μ := IsAddFundamentalDomain.mk' hFm.nullMeasurableSet hF
  have h2 : IsAddFundamentalDomain Λ Fc μ :=
    IsAddFundamentalDomain.mk' hFcm.nullMeasurableSet hFcfd
  rw [Set.inter_comm Fc, Set.inter_comm F]
  exact h2.measure_set_eq h1 (measurableSet_add_lattice Λ hY) (preimage_vadd_add_lattice Λ)

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] in

private theorem slice_smul (A : Set (V × W)) {s : ℝ} (hs : s ≠ 0) (z : W) :
    {y | (y, s • z) ∈ s • A} = s • {y | (y, z) ∈ A} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · rintro ⟨p, hp, he⟩
    have h₂ : s • p.2 = s • z := congrArg Prod.snd he
    have h₂' : p.2 = z := smul_right_injective W hs h₂
    exact ⟨p.1, by rwa [← h₂'], congrArg Prod.fst he⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, z), hx, rfl⟩


theorem measure_inter_add_prod_smul_le (μV : Measure V) [μV.IsAddHaarMeasure] (μW : Measure W)
    [μW.IsAddHaarMeasure] (Λ : Submodule ℤ V) [Countable Λ] {F : Set V}
    (hF : ∀ x : V, ∃! v : Λ, (v : V) + x ∈ F) (hFm : MeasurableSet F) {A : Set (V × W)}
    (hAm : MeasurableSet A) (hAc : Convex ℝ A) {s : ℝ} (hs : 1 ≤ s) :
    ENNReal.ofReal (s ^ finrank ℝ W) * (μV.prod μW)
        ((F ×ˢ (univ : Set W)) ∩ (A + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W)))) ≤
      (μV.prod μW) ((F ×ˢ (univ : Set W)) ∩
        ((s • A) + ((Λ.prod (⊥ : Submodule ℤ W)) : Set (V × W)))) := by
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [measure_inter_add_prod_eq_lintegral μV μW Λ hFm hAm,
    measure_inter_add_prod_eq_lintegral μV μW Λ hFm hsAm]
  set f : W → ℝ≥0∞ := fun z ↦ μV (F ∩ ({y | (y, z) ∈ s • A} + (Λ : Set V))) with hf
  have hsubst : ∫⁻ z, f z ∂μW = ENNReal.ofReal (s ^ finrank ℝ W) * ∫⁻ z, f (s • z) ∂μW := by
    have hne : s ≠ 0 := hs0.ne'
    have hmap : μW.map (fun z : W ↦ s • z) = ENNReal.ofReal |(s ^ finrank ℝ W)⁻¹| • μW :=
      map_addHaar_smul μW hne
    have h1 : ∫⁻ z, f z ∂(μW.map (fun z : W ↦ s • z)) = ∫⁻ z, f (s • z) ∂μW := by
      simpa using lintegral_map_equiv (μ := μW) f (MeasurableEquiv.smul₀ s hne)
    rw [hmap, lintegral_smul_measure,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s ^ finrank ℝ W)⁻¹)] at h1
    rw [← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity)]
    simp
  rw [hsubst]
  refine mul_le_mul_right (lintegral_mono fun z ↦ ?_) _
  set X : Set V := {y | (y, z) ∈ A} with hX
  have hXm : MeasurableSet X := hAm.preimage measurable_prodMk_right
  have hXc : Convex ℝ X := by
    intro y₁ h₁ y₂ h₂ a b ha hb hab
    change (a • y₁ + b • y₂, z) ∈ A
    rw [show (a • y₁ + b • y₂, z) = a • (y₁, z) + b • (y₂, z) from
      Prod.ext rfl (show z = a • z + b • z by rw [← add_smul, hab, one_smul])]
    exact hAc h₁ h₂ ha hb hab
  have hfz : f (s • z) = μV (F ∩ ((s • X) + (Λ : Set V))) := by
    rw [hf]
    simp only
    rw [slice_smul A hs0.ne' z, ← hX]
  rw [hfz]
  rcases Set.eq_empty_or_nonempty X with hemp | ⟨y₀, hy₀⟩
  · rw [hemp, Set.empty_add, Set.smul_set_empty, Set.empty_add]
  · refine measure_inter_add_le μV Λ hF hFm (hXm.const_smul₀ s) (c := (s - 1) • y₀) ?_
    intro y hy
    rw [show y + (s - 1) • y₀ = s • (s⁻¹ • y + (1 - s⁻¹) • y₀) from by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, smul_smul,
        show s * (1 - s⁻¹) = s - 1 from by field_simp]]
    refine Set.smul_mem_smul_set (hXc hy hy₀ (by positivity) ?_ (by ring))
    simp only [sub_nonneg]
    rw [inv_le_one₀ hs0]
    exact hs

end Product

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private theorem le_restrictScalars_span (Λ : Submodule ℤ E) :
    Λ ≤ (Submodule.span ℝ (Λ : Set E)).restrictScalars ℤ := fun _ hx ↦ Submodule.subset_span hx

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private theorem span_comap_span_eq_top (Λ : Submodule ℤ E) :
    Submodule.span ℝ ((ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :
      Set ↥(Submodule.span ℝ (Λ : Set E))) = ⊤ := by
  set V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E) with hV
  have himg : V.subtype '' ((ZLattice.comap ℝ Λ V.subtype) : Set ↥V) = (Λ : Set E) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
  have hmap : Submodule.map V.subtype
      (Submodule.span ℝ ((ZLattice.comap ℝ Λ V.subtype) : Set ↥V)) = V := by
    rw [Submodule.map_span, himg, ← hV]
  exact Submodule.map_injective_of_injective V.subtype_injective
    (hmap.trans (Submodule.map_subtype_top V).symm)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in

private def comapSpanEquiv (Λ : Submodule ℤ E) :
    (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) ≃ₗ[ℤ] Λ :=
  Submodule.comapSubtypeEquivOfLe (le_restrictScalars_span Λ)

omit [MeasurableSpace E] [BorelSpace E] in

theorem countable_of_discreteTopology (Λ : Submodule ℤ E) [DiscreteTopology Λ] : Countable Λ := by
  have hdisc : DiscreteTopology (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :=
    ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
  have hzl : IsZLattice ℝ (ZLattice.comap ℝ Λ (Submodule.span ℝ (Λ : Set E)).subtype) :=
    ⟨span_comap_span_eq_top Λ⟩
  exact Countable.of_equiv _ (comapSpanEquiv Λ).toEquiv


theorem exists_isAddFundamentalDomain_measure_smul_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : Λ, (v : E) + x ∈ F) ∧
      ∀ A : Set E, MeasurableSet A → Convex ℝ A → ∀ s : ℝ, 1 ≤ s →
        ENNReal.ofReal (s ^ (finrank ℝ E - finrank ℤ Λ)) * μ (F ∩ (A + (Λ : Set E))) ≤
          μ (F ∩ ((s • A) + (Λ : Set E))) := by
  have hcount : Countable Λ := countable_of_discreteTopology Λ
  set V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E) with hV
  obtain ⟨W, hcompl⟩ := V.exists_isCompl
  set e : (↥V × ↥W) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl V W hcompl).toContinuousLinearEquiv with he
  have hea : ∀ p : ↥V × ↥W, e p = (p.1 : E) + (p.2 : E) := fun _ ↦ rfl
  set Λ' : Submodule ℤ ↥V := ZLattice.comap ℝ Λ V.subtype with hΛ'
  have hmemΛ' : ∀ y : ↥V, y ∈ Λ' ↔ (y : E) ∈ Λ := fun _ ↦ Iff.rfl
  have hΛV : ∀ v : E, v ∈ Λ → v ∈ V := fun _ hv ↦ Submodule.subset_span hv
  have hdisc : DiscreteTopology Λ' :=
    ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective
  have hzl : IsZLattice ℝ Λ' := ⟨span_comap_span_eq_top Λ⟩
  have hcount' : Countable Λ' := inferInstance
  -- the fundamental parallelepiped of `Λ` inside its span
  have hmodfin : Module.Finite ℤ Λ' := ZLattice.module_finite ℝ Λ'
  have hfree : Module.Free ℤ Λ' := ZLattice.module_free ℝ Λ'
  set bZ : Basis (Module.Free.ChooseBasisIndex ℤ Λ') ℤ Λ' := Module.Free.chooseBasis ℤ Λ' with hbZ
  set bR : Basis (Module.Free.ChooseBasisIndex ℤ Λ') ℝ ↥V := bZ.ofZLatticeBasis ℝ Λ' with hbR
  set FV : Set ↥V := ZSpan.fundamentalDomain bR with hFVdef
  have hFVm : MeasurableSet FV := ZSpan.fundamentalDomain_measurableSet bR
  have hFVfd : ∀ y : ↥V, ∃! v : Λ', (v : ↥V) + y ∈ FV := fun y ↦
    existsUnique_of_eq (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR y)
  -- the slab in `E`
  set F : Set E := e '' (FV ×ˢ (univ : Set ↥W)) with hFdef
  have hmemF : ∀ y : E, y ∈ F ↔ (e.symm y).1 ∈ FV := by
    intro y
    rw [hFdef]
    exact ⟨fun ⟨p, hp, hpy⟩ ↦ by simpa [← hpy] using hp.1,
      fun hy ↦ ⟨e.symm y, ⟨hy, Set.mem_univ _⟩, by simp⟩⟩
  have hFm : MeasurableSet F := by
    rw [show F = (e.symm : E → ↥V × ↥W) ⁻¹' (FV ×ˢ (univ : Set ↥W)) from by
      ext y; rw [hmemF y]; simp]
    exact (hFVm.prod MeasurableSet.univ).preimage e.symm.continuous.measurable
  have hπ : ∀ (v : Λ) (x : E),
      (e.symm ((v : E) + x)).1 = (⟨(v : E), hΛV _ v.2⟩ : ↥V) + (e.symm x).1 := by
    intro v x
    have hev : e.symm (v : E) = ((⟨(v : E), hΛV _ v.2⟩ : ↥V), (0 : ↥W)) := by
      refine e.injective ?_
      rw [ContinuousLinearEquiv.apply_symm_apply, hea]
      simp
    rw [map_add, hev]
    rfl
  have hFfd : ∀ x : E, ∃! v : Λ, (v : E) + x ∈ F := by
    intro x
    obtain ⟨u, hu, huq⟩ := hFVfd (e.symm x).1
    have huΛ : ((u : ↥V) : E) ∈ Λ := u.2
    refine ⟨⟨((u : ↥V) : E), huΛ⟩, ?_, ?_⟩
    · change ((u : ↥V) : E) + x ∈ F
      rw [hmemF, hπ ⟨((u : ↥V) : E), huΛ⟩ x,
        show (⟨((u : ↥V) : E), hΛV _ huΛ⟩ : ↥V) = (u : ↥V) from Subtype.ext rfl]
      exact hu
    · intro w hw
      have hw2 : (w : E) + x ∈ F := hw
      rw [hmemF, hπ w x] at hw2
      have hw' : (⟨⟨(w : E), hΛV _ w.2⟩, w.2⟩ : Λ') = u := huq _ hw2
      exact Subtype.ext (congrArg (fun z : Λ' ↦ ((z : ↥V) : E)) hw')
  refine ⟨F, hFm, hFfd, ?_⟩
  intro A hAm hAc s hs
  -- the transport of the Haar measure to the product
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, ∀ S : Set E, MeasurableSet S →
      μ S = c * ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)) (e ⁻¹' S) := by
    set ν : Measure (↥V × ↥W) := μ.map e.symm with hν
    have hνHaar : ν.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map μ
    obtain ⟨c, hcν⟩ : ∃ c : ℝ≥0∞, ν = c • ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)) :=
      ⟨addHaarScalarFactor ν ((addHaar : Measure ↥V).prod (addHaar : Measure ↥W)),
        isAddLeftInvariant_eq_smul _ _⟩
    refine ⟨c, fun S hS ↦ ?_⟩
    have h1 : ν (e ⁻¹' S) = μ S := by
      rw [hν, Measure.map_apply e.symm.continuous.measurable
        (hS.preimage e.continuous.measurable)]
      congr 1
      ext y
      simp
    rw [← h1, hcν]
    simp
  -- the transport of the sets
  have hpreadd : ∀ X Y : Set E, e ⁻¹' (X + Y) = (e ⁻¹' X) + (e ⁻¹' Y) := by
    intro X Y
    ext p
    simp only [Set.mem_preimage, Set.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨e.symm x, by simpa using hx, e.symm y, by simpa using hy, ?_⟩
      rw [← map_add, hxy]
      exact e.symm_apply_apply p
    · rintro ⟨p₁, h₁, p₂, h₂, rfl⟩
      exact ⟨e p₁, h₁, e p₂, h₂, (map_add e p₁ p₂).symm⟩
  have hpresmul : ∀ (t : ℝ) (X : Set E), e ⁻¹' (t • X) = t • (e ⁻¹' X) := by
    intro t X
    ext p
    simp only [Set.mem_preimage, Set.mem_smul_set]
    constructor
    · rintro ⟨a, ha, hae⟩
      refine ⟨e.symm a, by simpa using ha, ?_⟩
      rw [← map_smul, hae]
      exact e.symm_apply_apply p
    · rintro ⟨q, hq, rfl⟩
      exact ⟨e q, hq, (map_smul e t q).symm⟩
  have hpreΛ : e ⁻¹' (Λ : Set E) = ((Λ'.prod (⊥ : Submodule ℤ ↥W)) : Set (↥V × ↥W)) := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot, hea]
    constructor
    · intro hp
      have hpV : (p.1 : E) + (p.2 : E) ∈ V := hΛV _ hp
      have h2 : (p.2 : E) ∈ V := by
        rw [show (p.2 : E) = ((p.1 : E) + (p.2 : E)) - (p.1 : E) from by abel]
        exact Submodule.sub_mem _ hpV p.1.2
      have h3 : p.2 = 0 := by
        have hmem : (p.2 : E) ∈ V ⊓ W := ⟨h2, p.2.2⟩
        rw [hcompl.inf_eq_bot] at hmem
        exact Subtype.ext (by simpa using hmem)
      refine ⟨(hmemΛ' p.1).2 ?_, h3⟩
      rw [show ((p.1 : ↥V) : E) = (p.1 : E) + (p.2 : E) from by
        rw [show (p.2 : E) = 0 from by rw [h3]; simp]; abel]
      exact hp
    · rintro ⟨h1, h2⟩
      rw [show (p.2 : E) = 0 from by rw [h2]; simp, add_zero]
      exact (hmemΛ' p.1).1 h1
  have hpreF : e ⁻¹' F = FV ×ˢ (univ : Set ↥W) := by
    ext p
    rw [Set.mem_preimage, hmemF]
    simp
  -- the rank bookkeeping
  have hr1 : finrank ℤ Λ = finrank ℝ ↥V := by
    rw [← ZLattice.rank ℝ Λ']
    exact ((comapSpanEquiv Λ).finrank_eq).symm
  have hr2 : finrank ℝ ↥V + finrank ℝ ↥W = finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  have hrank : finrank ℝ E - finrank ℤ Λ = finrank ℝ ↥W := by omega
  -- the comparison, transported
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [hc _ (hFm.inter (measurableSet_add_lattice Λ hAm)),
    hc _ (hFm.inter (measurableSet_add_lattice Λ hsAm)), Set.preimage_inter, Set.preimage_inter,
    hpreF, hpreadd, hpreΛ, hpreadd, hpreΛ, hpresmul, hrank, mul_left_comm]
  exact mul_le_mul_right (measure_inter_add_prod_smul_le _ _ Λ' hFVfd hFVm
    (hAm.preimage e.continuous.measurable) (hAc.linear_preimage e.toLinearEquiv.toLinearMap) hs) c


theorem pow_mul_measure_inter_add_le (μ : Measure E) [μ.IsAddHaarMeasure] {Λ L : Submodule ℤ E}
    [DiscreteTopology Λ] [DiscreteTopology L] (hΛL : Λ ≤ L) {FL : Set E}
    (hL : ∀ x : E, ∃! v : L, (v : E) + x ∈ FL) (hmL : MeasurableSet FL) (hfin : μ FL ≠ ⊤)
    {A : Set E} (hAm : MeasurableSet A) (hAc : Convex ℝ A) {s : ℝ} (hs : 1 ≤ s)
    (hsepA : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ L → x - y ∈ Λ)
    (hsepB : ∀ x ∈ s • A, ∀ y ∈ s • A, x - y ∈ L → x - y ∈ Λ) :
    ENNReal.ofReal (s ^ (finrank ℝ E - finrank ℤ Λ)) * μ (FL ∩ (A + (L : Set E))) ≤
      μ (FL ∩ ((s • A) + (L : Set E))) := by
  have hcΛ : Countable Λ := countable_of_discreteTopology Λ
  have hcL : Countable L := countable_of_discreteTopology L
  obtain ⟨F, hFm, hFfd, hscale⟩ := exists_isAddFundamentalDomain_measure_smul_le μ Λ
  have hsAm : MeasurableSet (s • A) := hAm.const_smul₀ s
  rw [← measure_inter_add_eq_of_separated μ hΛL hFfd hL hFm hmL hfin hAm hsepA,
    ← measure_inter_add_eq_of_separated μ hΛL hFfd hL hFm hmL hfin hsAm hsepB]
  exact hscale A hAm hAc s hs

end Space

end ZLattice

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/SuccessiveMinima.lean
section




section

open Metric Module MeasureTheory Set

open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}




theorem Convex.mem_nhds_zero_of_symmetric (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) : B ∈ 𝓝 (0 : E) := by
  obtain ⟨x, hx⟩ := hB₂
  have hneg : -x ∈ B := hB₁ x (interior_subset hx)
  have h0 : (0 : E) ∈ interior B := by
    have := hB₀.combo_interior_self_mem_interior hx hneg (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  exact mem_interior_iff_mem_nhds.1 h0


theorem mem_smul_of_gauge_lt (hB₀ : Convex ℝ B) (h₀ : B ∈ 𝓝 (0 : E)) {t : ℝ} {x : E}
    (h : gauge B x < t) : x ∈ t • B := by
  have hx : x ∈ {y : E | gauge B y ≤ gauge B x} := by simp
  rw [setOfPred_gauge_le_eq hB₀ (mem_of_mem_nhds h₀) (absorbent_nhds_zero h₀)
    (gauge_nonneg x)] at hx
  exact mem_iInter₂.1 hx t h


theorem gauge_le_iff_mem_smul (hB₀ : Convex ℝ B) (hB₄ : IsClosed B) (h₀ : B ∈ 𝓝 (0 : E)) {t : ℝ}
    (ht : 0 < t) {x : E} : gauge B x ≤ t ↔ x ∈ t • B := by
  refine ⟨fun h ↦ ?_, gauge_le_of_mem ht.le⟩
  have h1 : gauge B (t⁻¹ • x) ≤ 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]
    exact h
  have h2 : t⁻¹ • x ∈ B := by
    rw [← hB₄.closure_eq]
    exact (gauge_le_one_iff_mem_closure hB₀ h₀).1 h1
  rwa [mem_smul_set_iff_inv_smul_mem₀ ht.ne']

namespace ZLattice

variable {i : ℕ}


noncomputable def successiveMinimum (L : Submodule ℤ E) (B : Set E) (i : ℕ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ v : Fin (i + 1) → E,
    (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v}

variable {L : Submodule ℤ E}


theorem successiveMinimum_le {t : ℝ} (ht : 0 < t) {v : Fin (i + 1) → E}
    (hv : ∀ j, v j ∈ (t • B) ∩ (L : Set E)) (hind : LinearIndependent ℝ v) :
    successiveMinimum L B i ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨ht, v, hv, hind⟩



variable [FiniteDimensional ℝ E]

section Elementary

variable [DiscreteTopology L] [IsZLattice ℝ L]


private theorem exists_basis_mem (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ j, b j ∈ L := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  refine ⟨((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L).reindex
    (Fintype.equivFinOfCardEq hcard), fun j ↦ ?_⟩
  simp only [Basis.reindex_apply, Basis.ofZLatticeBasis_apply]
  exact SetLike.coe_mem _


private theorem exists_mem_minimumSet (hi : i < finrank ℝ E) (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) :
    ∃ t : ℝ, 0 < t ∧ ∃ v : Fin (i + 1) → E,
      (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨b, hb⟩ := exists_basis_mem L
  set v : Fin (i + 1) → E := fun j ↦ b (j.castLE hi)
  set t : ℝ := 1 + ∑ j, gauge B (v j)
  have hlt : ∀ j, gauge B (v j) < t := fun j ↦ by
    have : gauge B (v j) ≤ ∑ k, gauge B (v k) :=
      Finset.single_le_sum (fun k _ ↦ gauge_nonneg (v k)) (Finset.mem_univ j)
    linarith
  refine ⟨t, ?_, v, fun j ↦ ⟨mem_smul_of_gauge_lt hB₀ h₀ (hlt j), ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ ∑ j, gauge B (v j) :=
      Finset.sum_nonneg fun j _ ↦ gauge_nonneg (v j)
    linarith
  · exact hb _
  · exact b.linearIndependent.comp _ fun a c h ↦ Fin.castLE_injective hi h


theorem le_successiveMinimum (hi : i < finrank ℝ E) (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) {c : ℝ}
    (H : ∀ t : ℝ, 0 < t → ∀ v : Fin (i + 1) → E, (∀ j, v j ∈ (t • B) ∩ (L : Set E)) →
      LinearIndependent ℝ v → c ≤ t) :
    c ≤ successiveMinimum L B i :=
  le_csInf (exists_mem_minimumSet hi hB₀ hB₁ hB₂) fun _ ht ↦ H _ ht.1 _ ht.2.choose_spec.1
    ht.2.choose_spec.2

end Elementary


theorem successiveMinimum_eq_zero_of_le (L : Submodule ℤ E) (B : Set E) (hi : finrank ℝ E ≤ i) :
    successiveMinimum L B i = 0 := by
  have hempty : {t : ℝ | 0 < t ∧ ∃ v : Fin (i + 1) → E,
      (∀ j, v j ∈ (t • B) ∩ (L : Set E)) ∧ LinearIndependent ℝ v} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    rintro -
    rintro ⟨v, -, hind⟩
    have := hind.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [successiveMinimum, hempty, Real.sInf_empty]


theorem successiveMinimum_le_of_le [DiscreteTopology L] [IsZLattice ℝ L] {j : ℕ} (hij : i ≤ j)
    (hj : j < finrank ℝ E) (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) :
    successiveMinimum L B i ≤ successiveMinimum L B j := by
  refine le_csInf (exists_mem_minimumSet hj hB₀ hB₁ hB₂) ?_
  rintro t ⟨ht, v, hv, hind⟩
  have hle : i + 1 ≤ j + 1 := by omega
  refine successiveMinimum_le ht (v := fun k ↦ v (k.castLE hle)) (fun k ↦ hv _) ?_
  exact hind.comp _ fun a c h ↦ Fin.castLE_injective hle h

section Discrete

variable [DiscreteTopology L]


private theorem finite_gauge_le_inter (L : Submodule ℤ E) [DiscreteTopology L]
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₃ : Bornology.IsBounded B) (t : ℝ) :
    ({x : E | gauge B x ≤ t} ∩ (L : Set E)).Finite := by
  obtain ⟨R, hR, hRB⟩ := hB₃.subset_closedBall_lt 0 0
  refine Metric.finite_isBounded_inter_isClosed ?_ ?_ ?_
  · exact DiscreteTopology.isDiscrete
  · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R * t)).subset fun x hx ↦ ?_
    have hx' : ‖x‖ / R ≤ t :=
      le_trans (le_gauge_of_subset_closedBall (absorbent_nhds_zero h₀) hR.le hRB) hx
    rw [mem_closedBall_zero_iff]
    rw [div_le_iff₀ hR] at hx'
    linarith [hx', mul_comm t R]
  · have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discrete


private theorem exists_gauge_min (L : Submodule ℤ E) [DiscreteTopology L] (h₀ : B ∈ 𝓝 (0 : E))
    (hB₃ : Bornology.IsBounded B) {S : Set E} (hS : S ⊆ (L : Set E)) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ y ∈ S, gauge B w ≤ gauge B y := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfin : (S ∩ {x : E | gauge B x ≤ gauge B x₀}).Finite := by
    refine (finite_gauge_le_inter L h₀ hB₃ (gauge B x₀)).subset fun x hx ↦ ⟨hx.2, hS hx.1⟩
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (gauge B) hfin ⟨x₀, hx₀, by simp⟩
  refine ⟨w, hw.1, fun y hy ↦ ?_⟩
  by_cases hy' : gauge B y ≤ gauge B x₀
  · exact hmin y ⟨hy, hy'⟩
  · exact le_trans (hmin x₀ ⟨hx₀, by simp⟩) (not_le.1 hy').le

variable [IsZLattice ℝ L]


private theorem exists_pos_le_gauge (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₃ : Bornology.IsBounded B) (hE : 0 < finrank ℝ E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (L : Set E), x ≠ 0 → δ ≤ gauge B x := by
  obtain ⟨b, hb⟩ := exists_basis_mem L
  have hne : {x : E | x ∈ (L : Set E) ∧ x ≠ 0}.Nonempty :=
    ⟨b ⟨0, hE⟩, hb _, b.ne_zero _⟩
  obtain ⟨w, hw, hwmin⟩ := exists_gauge_min L h₀ hB₃ (fun y hy ↦ hy.1) hne
  refine ⟨gauge B w, ?_, fun x hx hx0 ↦ hwmin x ⟨hx, hx0⟩⟩
  rw [gauge_pos (absorbent_nhds_zero h₀) ((NormedSpace.isVonNBounded_iff ℝ).2 hB₃)]
  exact hw.2


theorem successiveMinimum_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) (hi : i < finrank ℝ E) : 0 < successiveMinimum L B i := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨δ, hδ, hlow⟩ := exists_pos_le_gauge L h₀ hB₃ (by omega)
  refine lt_of_lt_of_le hδ (le_successiveMinimum hi hB₀ hB₁ hB₂ fun t ht v hv hind ↦ ?_)
  exact (hlow (v 0) (hv 0).2 (hind.ne_zero 0)).trans (gauge_le_of_mem ht.le (hv 0).1)

end Discrete

section Attainment

variable [DiscreteTopology L] [IsZLattice ℝ L]


private theorem exists_gauge_eq_aux (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) :
    ∀ m : ℕ, m ≤ finrank ℝ E → ∃ v : Fin m → E, (∀ j, v j ∈ (L : Set E)) ∧
      LinearIndependent ℝ v ∧ (∀ j : Fin m, gauge B (v j) = successiveMinimum L B j) ∧
      ∀ y ∈ (L : Set E), y ∉ Submodule.span ℝ (Set.range v) → ∀ j, gauge B (v j) ≤ gauge B y := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type, fun j ↦ j.elim0,
      fun _ _ _ j ↦ j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨v, hvL, hvind, hvmin, hvlow⟩ := ih (by omega)
    have hrank : finrank ℝ (Submodule.span ℝ (Set.range v)) = m := by
      rw [finrank_span_eq_card hvind, Fintype.card_fin]
    have hWlt : Submodule.span ℝ (Set.range v) < ⊤ :=
      Submodule.lt_top_of_finrank_lt_finrank (by rw [hrank]; omega)
    have hne : {y : E | y ∈ (L : Set E) ∧ y ∉ Submodule.span ℝ (Set.range v)}.Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hcon
      refine hWlt.ne (top_le_iff.1 ?_)
      rw [← (IsZLattice.span_top (K := ℝ) (L := L) : Submodule.span ℝ (L : Set E) = ⊤)]
      refine Submodule.span_le.2 fun y hy ↦ ?_
      by_contra hyW
      exact hcon y ⟨hy, hyW⟩
    obtain ⟨w, hw, hwmin⟩ := exists_gauge_min L h₀ hB₃ (fun y hy ↦ hy.1) hne
    obtain ⟨hwL, hwW⟩ := hw
    have hgle : ∀ j : Fin (m + 1), gauge B ((Fin.snoc v w : Fin (m + 1) → E) j) ≤ gauge B w := by
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simp
      · simpa using hvlow w hwL hwW k
    have hv'ind : LinearIndependent ℝ (Fin.snoc v w : Fin (m + 1) → E) := hvind.finSnoc hwW
    have hv'L : ∀ j : Fin (m + 1), (Fin.snoc v w : Fin (m + 1) → E) j ∈ (L : Set E) := by
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hwL
      · simpa using hvL k
    have hgw : gauge B w = successiveMinimum L B m := by
      refine le_antisymm ?_ ?_
      · refine le_successiveMinimum (by omega) hB₀ hB₁ hB₂ fun t ht u hu huind ↦ ?_
        have hex : ∃ k, u k ∉ Submodule.span ℝ (Set.range v) := by
          by_contra hcon
          rw [not_exists] at hcon
          have hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range v) := by
            refine Submodule.span_le.2 ?_
            rintro _ ⟨k, rfl⟩
            exact not_not.1 (hcon k)
          have := Submodule.finrank_mono hle
          rw [finrank_span_eq_card huind, Fintype.card_fin, hrank] at this
          omega
        obtain ⟨k, hk⟩ := hex
        exact (hwmin (u k) ⟨(hu k).2, hk⟩).trans (gauge_le_of_mem ht.le (hu k).1)
      · refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
        refine successiveMinimum_le (lt_of_le_of_lt (gauge_nonneg w) ht)
          (v := Fin.snoc v w) (fun j ↦ ⟨?_, hv'L j⟩) hv'ind
        exact mem_smul_of_gauge_lt hB₀ h₀ (lt_of_le_of_lt (hgle j) ht)
    refine ⟨Fin.snoc v w, hv'L, hv'ind, ?_, ?_⟩
    · refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hgw
      · simpa using hvmin k
    · intro y hy hyW
      have hsub : Set.range v ⊆ Set.range (Fin.snoc v w : Fin (m + 1) → E) := by
        rw [Set.range_subset_iff]
        exact fun k ↦ ⟨k.castSucc, by simp⟩
      have hyW' : y ∉ Submodule.span ℝ (Set.range v) := fun h ↦
        hyW (Submodule.span_mono hsub h)
      refine Fin.lastCases ?_ fun k ↦ ?_
      · simpa using hwmin y ⟨hy, hyW'⟩
      · simpa using hvlow y hy hyW' k


theorem exists_linearIndependent_gauge_eq_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ∃ v : Fin (finrank ℝ E) → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
      ∀ j : Fin (finrank ℝ E), gauge B (v j) = successiveMinimum L B j :=
  let ⟨v, hvL, hvind, hvmin, _⟩ := exists_gauge_eq_aux L hB₀ hB₁ hB₂ hB₃ (finrank ℝ E) le_rfl
  ⟨v, hvL, hvind, hvmin⟩


theorem exists_linearIndependent_mem_smul_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hB₄ : IsClosed B) :
    ∃ v : Fin (finrank ℝ E) → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
      ∀ j : Fin (finrank ℝ E), v j ∈ (successiveMinimum L B j) • B := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  refine ⟨v, hvL, hvind, fun j ↦ ?_⟩
  have hpos : 0 < successiveMinimum L B j :=
    successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ j.isLt
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ (hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂) hpos, hvg j]


theorem successiveMinimum_le_gauge_of_notMem_span (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {v : Fin (finrank ℝ E) → E} (hvL : ∀ i, v i ∈ (L : Set E)) (hvind : LinearIndependent ℝ v)
    (hvg : ∀ i, gauge B (v i) = successiveMinimum L B i) :
    ∀ j : ℕ, j ≤ finrank ℝ E → ∀ y ∈ (L : Set E),
      y ∉ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) →
        successiveMinimum L B j ≤ gauge B y := by
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  intro j
  induction j with
  | zero =>
    intro _ y hy hspan
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have htpos : 0 < t := lt_of_le_of_lt (gauge_nonneg _) ht
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine successiveMinimum_le htpos (v := fun _ : Fin (0 + 1) ↦ y)
      (fun _ ↦ ⟨mem_smul_of_gauge_lt hB₀ h₀ ht, hy⟩) ?_
    refine (linearIndependent_subsingleton_index_iff _).2 fun _ ↦ ?_
    intro hy0
    rw [hy0] at hspan
    exact hspan (Submodule.zero_mem _)
  | succ j ih =>
    intro hj y hy hspan
    have hjn : j < finrank ℝ E := hj
    have hprev : successiveMinimum L B j ≤ gauge B y :=
      ih hjn.le y hy fun h ↦
        hspan (Submodule.span_mono (Set.image_mono fun i hi ↦ Nat.lt_succ_of_lt hi) h)
    have hrange : Set.range (v ∘ Fin.castLE hj)
        = v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j + 1} := by
      rw [Set.range_comp, Fin.range_castLE]
    refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
    have htpos : 0 < t := lt_of_le_of_lt (gauge_nonneg _) ht
    refine successiveMinimum_le (i := j + 1) htpos (v := Fin.snoc (v ∘ Fin.castLE hj) y) ?_ ?_
    · refine Fin.lastCases ?_ (fun k ↦ ?_)
      · rw [Fin.snoc_last]
        exact ⟨mem_smul_of_gauge_lt hB₀ h₀ ht, hy⟩
      · rw [Fin.snoc_castSucc]
        refine ⟨mem_smul_of_gauge_lt hB₀ h₀ ?_, hvL _⟩
        calc gauge B ((v ∘ Fin.castLE hj) k) = successiveMinimum L B (k.castLE hj) := hvg _
          _ ≤ successiveMinimum L B j :=
              successiveMinimum_le_of_le (by simpa using Fin.is_le k) hjn hB₀ hB₁ hB₂
          _ ≤ gauge B y := hprev
          _ < t := ht
    · rw [linearIndependent_finSnoc]
      exact ⟨hvind.comp _ fun _ _ h ↦ Fin.castLE_injective hj h, fun hmem ↦ hspan (hrange ▸ hmem)⟩


theorem mem_span_of_gauge_lt_successiveMinimum (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {v : Fin (finrank ℝ E) → E} (hvL : ∀ i, v i ∈ (L : Set E)) (hvind : LinearIndependent ℝ v)
    (hvg : ∀ i, gauge B (v i) = successiveMinimum L B i) {y : E} (hy : y ∈ (L : Set E)) {j : ℕ}
    (hgy : gauge B y < successiveMinimum L B j) :
    y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) := by
  by_contra hspan
  rcases le_or_gt (finrank ℝ E) j with hj | hj
  · rw [successiveMinimum_eq_zero_of_le L B hj] at hgy
    exact absurd hgy (not_lt.2 (gauge_nonneg _))
  · exact absurd (successiveMinimum_le_gauge_of_notMem_span L hB₀ hB₁ hB₂ hvL hvind hvg j hj.le y
      hy hspan) (not_le.2 hgy)

end Attainment







end ZLattice



section Regrouping


theorem Finset.prod_pow_le_prod_range {f : ℕ → ℝ} {N : ℕ} (hf0 : ∀ i, 0 ≤ f i)
    (hmono : ∀ i j, i ≤ j → j < N → f i ≤ f j) (d : ℕ) :
    ∀ k, d * k ≤ N → ∏ j ∈ Finset.range k, f (d * j) ^ d ≤ ∏ i ∈ Finset.range (d * k), f i := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hk : d * k ≤ N := le_trans (Nat.mul_le_mul_left d (Nat.le_succ k)) hle
    have hsplit : d * (k + 1) = d * k + d := by ring
    rw [Finset.prod_range_succ, hsplit, Finset.prod_range_add]
    refine mul_le_mul (ih hk) ?_ (pow_nonneg (hf0 _) _)
      (Finset.prod_nonneg fun i _ ↦ hf0 i)
    calc f (d * k) ^ d = ∏ _i ∈ Finset.range d, f (d * k) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range d, f (d * k + i) := by
          refine Finset.prod_le_prod (fun i _ ↦ hf0 _) fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact hmono _ _ (Nat.le_add_right _ _) (by omega)

end Regrouping















end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/MinkowskiSecond.lean
section




section

open Metric Module MeasureTheory Set

open scoped ENNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

namespace ZLattice

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}





















omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem existsUnique_of_eq_minkowski {M N : Submodule ℤ E} (h : M = N) {F : Set E} {x : E}
    (hM : ∃! v : M, (v : E) + x ∈ F) : ∃! v : N, (v : E) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : E), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : E) ∈ M := h ▸ w.2
  have hwu : (⟨(w : E), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : E)) hwu)


private theorem exists_fundamentalDomain (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : L, (v : E) + x ∈ F) ∧ μ F ≠ ⊤ ∧
      (μ F).toReal = covolume L μ := by
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  set bZ := Module.Free.chooseBasis ℤ L with hbZ
  set bR := bZ.ofZLatticeBasis ℝ L with hbR
  have key : ∀ x : E, ∃! w : L, (w : E) + x ∈ ZSpan.fundamentalDomain bR := fun x ↦
    existsUnique_of_eq_minkowski (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR x)
  refine ⟨ZSpan.fundamentalDomain bR, ZSpan.fundamentalDomain_measurableSet bR, key,
    (ZSpan.fundamentalDomain_isBounded bR).measure_lt_top.ne, ?_⟩
  rw [covolume_eq_measure_fundamentalDomain L μ (F := ZSpan.fundamentalDomain bR)
    (MeasureTheory.IsAddFundamentalDomain.mk'
      (ZSpan.fundamentalDomain_measurableSet bR).nullMeasurableSet key), measureReal_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

private theorem finrank_span_image_lt_le {m : ℕ} (v : Fin m → E) (j : ℕ) :
    finrank ℝ (Submodule.span ℝ (v '' {i : Fin m | (i : ℕ) < j})) ≤ j := by
  classical
  have himg : v '' {i : Fin m | (i : ℕ) < j}
      = (((Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j)).image v : Finset E) : Set E) := by
    ext x
    simp [Set.mem_image]
  rw [himg]
  refine le_trans (finrank_span_finset_le_card _) (le_trans Finset.card_image_le ?_)
  refine le_trans (Finset.card_le_card_of_injOn (fun i : Fin m ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.2 (by simpa using hi)) Fin.val_injective.injOn) ?_
  simp


theorem prod_successiveMinimum_mul_measure_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal ≤
      2 ^ finrank ℝ E * covolume L μ := by
  classical
  obtain ⟨FL, hFLm, hFLfd, hFLfin, hFLcov⟩ := exists_fundamentalDomain L μ
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  set lam : ℕ → ℝ := successiveMinimum L B
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hnpos
  · -- a zero-dimensional space: the body and the fundamental domain are both the whole of `E`
    have hsub : Subsingleton E := by
      rw [← Module.finrank_zero_iff (R := ℝ)]
      exact hn0
    obtain ⟨w, hw, -⟩ := hFLfd 0
    have h0F : (0 : E) ∈ FL := by
      rwa [show (w : E) + (0 : E) = 0 from Subsingleton.elim _ _] at hw
    have hBF : B ⊆ FL := fun x _ ↦ by
      rwa [show x = (0 : E) from Subsingleton.elim _ _]
    rw [hn0]
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero]
    rw [← hFLcov]
    exact ENNReal.toReal_mono hFLfin (measure_mono hBF)
  -- the open body, its dilates, and its measure
  have hCm : MeasurableSet (interior B) := isOpen_interior.measurableSet
  have hCc : Convex ℝ (interior B) := hB₀.interior
  have hmemC : ∀ t : ℝ, 0 < t → ∀ x : E, x ∈ t • interior B ↔ gauge B x < t := by
    intro t ht x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← gauge_lt_one_iff_mem_interior hB₀ h₀,
      gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_lt_one₀ ht]
  have hvol : μ (interior B) = μ B := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc μ B ≤ μ (interior B ∪ frontier B) :=
          measure_mono fun x hx ↦ (em (x ∈ interior B)).imp id fun h ↦ ⟨subset_closure hx, h⟩
      _ ≤ μ (interior B) + μ (frontier B) := measure_union_le _ _
      _ = μ (interior B) := by rw [hB₀.addHaar_frontier μ, add_zero]
  have hAm : ∀ t : ℝ, MeasurableSet (t • interior B) := fun t ↦ hCm.const_smul₀ t
  -- positivity and monotonicity of the minima
  have hpos : ∀ i, i < finrank ℝ E → 0 < lam i :=
    fun i hi ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ hi
  have hmono : ∀ i j : ℕ, i ≤ j → j < finrank ℝ E → lam i ≤ lam j :=
    fun i j hij hj ↦ successiveMinimum_le_of_le hij hj hB₀ hB₁ hB₂
  -- the sublattices cut out by the flag of the family realizing the minima
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Submodule ℤ E, ∀ j, Λ j =
      L ⊓ (Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j})).restrictScalars ℤ :=
    ⟨_, fun _ ↦ rfl⟩
  have hΛle : ∀ j, Λ j ≤ L := fun j ↦ (hΛ j).le.trans inf_le_left
  have hΛdisc : ∀ j, DiscreteTopology (Λ j) := fun j ↦ discreteTopology_of_le (hΛle j)
  have hΛrank : ∀ j, finrank ℤ (Λ j) ≤ j := by
    intro j
    rw [finrank_int_eq_finrank_real (hΛle j)]
    refine le_trans (Submodule.finrank_mono ?_) (finrank_span_image_lt_le v j)
    refine Submodule.span_le.2 fun x hx ↦ ?_
    rw [hΛ j] at hx
    exact (Submodule.mem_inf.1 hx).2
  have hΛ0 : Λ 0 = ⊥ := by
    rw [hΛ 0]
    simp
  -- the separation hypothesis, straight from the dependence half of Cassels' Lemma 1
  have hsep : ∀ (j : ℕ) (t : ℝ), 0 < t → 2 * t ≤ lam j →
      ∀ x ∈ t • interior B, ∀ y ∈ t • interior B, x - y ∈ L → x - y ∈ Λ j := by
    intro j t ht hlt x hx y hy hxy
    have hgx : gauge B x < t := (hmemC t ht x).1 hx
    have hgy : gauge B y < t := (hmemC t ht y).1 hy
    have hadd := gauge_add_le hB₀ (absorbent_nhds_zero h₀) x (-y)
    rw [gauge_neg hB₁] at hadd
    have hg : gauge B (x - y) < lam j := by
      rw [sub_eq_add_neg]
      linarith
    have hspan : x - y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) :=
      mem_span_of_gauge_lt_successiveMinimum L hB₀ hB₁ hB₂ hvL hvind hvg (j := j) hxy hg
    rw [hΛ j]
    exact Submodule.mem_inf.2 ⟨hxy, (Submodule.restrictScalars_mem ℤ _ _).2 hspan⟩
  -- the quotient measure of the dilates, one per minimum
  have hLcount : Countable L := countable_of_discreteTopology L
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ≥0∞, ∀ j,
      M j = μ (FL ∩ ((lam j / 2) • interior B + (L : Set E))) := ⟨_, fun _ ↦ rfl⟩
  have hbotfd : ∀ x : E, ∃! w : (⊥ : Submodule ℤ E), (w : E) + x ∈ (univ : Set E) :=
    fun _ ↦ ⟨0, Set.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  -- the base: below the first minimum the dilate injects into the quotient
  have hbase : M 0 = ENNReal.ofReal ((lam 0 / 2) ^ finrank ℝ E) * μ (interior B) := by
    have h0 : 0 < lam 0 := hpos 0 hnpos
    have hsep0 : ∀ x ∈ (lam 0 / 2) • interior B, ∀ y ∈ (lam 0 / 2) • interior B,
        x - y ∈ L → x - y ∈ (⊥ : Submodule ℤ E) := by
      intro x hx y hy hxy
      rw [← hΛ0]
      exact hsep 0 (lam 0 / 2) (by positivity) (by linarith) x hx y hy hxy
    have heq := measure_inter_add_eq_of_separated μ (bot_le : (⊥ : Submodule ℤ E) ≤ L)
      hbotfd hFLfd MeasurableSet.univ hFLm hFLfin (hAm (lam 0 / 2)) hsep0
    have hz : (lam 0 / 2) • interior B + ((⊥ : Submodule ℤ E) : Set E)
        = (lam 0 / 2) • interior B := by simp
    rw [hM, ← heq, Set.univ_inter, hz, Measure.addHaar_smul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (lam 0 / 2) ^ finrank ℝ E)]
  -- the inductive step: Cassels' Theorem IV applied at the `j`-th minimum
  have hstep : ∀ j, 1 ≤ j → j < finrank ℝ E →
      ENNReal.ofReal ((lam j / lam (j - 1)) ^ (finrank ℝ E - j)) * M (j - 1) ≤ M j := by
    intro j hj1 hjn
    have hjm : j - 1 < finrank ℝ E := by omega
    have hp1 : 0 < lam (j - 1) := hpos _ hjm
    have hpj : 0 < lam j := hpos _ hjn
    have hle : lam (j - 1) ≤ lam j := hmono _ _ (by omega) hjn
    have hs1 : 1 ≤ lam j / lam (j - 1) := (one_le_div hp1).2 hle
    have hsA : (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B)
        = (lam j / 2) • interior B := by
      rw [smul_smul]
      congr 1
      field_simp
    have hd : DiscreteTopology (Λ j) := hΛdisc j
    have hsepA : ∀ x ∈ (lam (j - 1) / 2) • interior B, ∀ y ∈ (lam (j - 1) / 2) • interior B,
        x - y ∈ L → x - y ∈ Λ j :=
      hsep j (lam (j - 1) / 2) (by positivity) (by linarith)
    have hsepB : ∀ x ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        ∀ y ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        x - y ∈ L → x - y ∈ Λ j := by
      rw [hsA]
      exact hsep j (lam j / 2) (by positivity) (by linarith)
    have hkey := pow_mul_measure_inter_add_le μ (hΛle j) hFLfd hFLm hFLfin
      (hAm (lam (j - 1) / 2)) (hCc.smul _) hs1 hsepA hsepB
    rw [hsA] at hkey
    rw [hM (j - 1), hM j]
    refine le_trans (mul_le_mul_left ?_ _) hkey
    have hrk := hΛrank j
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs1 (by omega))
  -- the chain, carrying `λ 0 ⋯ λ j * λ j ^ (n - 1 - j)` up the minima
  have hchain : ∀ j, j < finrank ℝ E →
      ENNReal.ofReal ((∏ i ∈ Finset.range (j + 1), lam i) * lam j ^ (finrank ℝ E - 1 - j)) *
          μ (interior B) ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : 0 < lam 0 := hpos 0 hnpos
      have hlhs : lam 0 * lam 0 ^ (finrank ℝ E - 1 - 0)
          = 2 ^ finrank ℝ E * (lam 0 / 2) ^ finrank ℝ E := by
        rw [Nat.sub_zero, ← pow_succ', show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega,
          div_pow]
        field_simp
      rw [hbase, Finset.prod_range_one, hlhs, ENNReal.ofReal_mul (by positivity), mul_assoc]
    | succ k ih =>
      intro hk
      have hkn : k < finrank ℝ E := by omega
      have hkpos : 0 < lam k := hpos k hkn
      have hk1pos : 0 < lam (k + 1) := hpos (k + 1) hk
      have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (k + 1), lam i :=
        Finset.prod_nonneg fun i hi ↦ (hpos i (by have := Finset.mem_range.1 hi; omega)).le
      have e2 : finrank ℝ E - 1 - (k + 1) + 1 = finrank ℝ E - (k + 1) := by omega
      have hL2 : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [Finset.prod_range_succ, mul_assoc, ← pow_succ', e2]
      have hR2 : ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [show finrank ℝ E - 1 - k = finrank ℝ E - (k + 1) from by omega, div_pow]
        field_simp
      have hQ : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1)) := hL2.trans hR2.symm
      have hstep' : ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k
          ≤ M (k + 1) := by simpa using hstep (k + 1) (by omega) hk
      calc ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1 + 1), lam i) *
              lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))) * μ (interior B)
          = ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1), lam i) *
                lam k ^ (finrank ℝ E - 1 - k)) * μ (interior B)) := by
            rw [hQ, ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal (2 ^ finrank ℝ E) * M k) := mul_le_mul_right (ih hkn) _
        _ = ENNReal.ofReal (2 ^ finrank ℝ E) *
              (ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k) := by ring
        _ ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M (k + 1) := mul_le_mul_right hstep' _
  -- reading the chain off at the last minimum, against the covolume
  have hfin := hchain (finrank ℝ E - 1) (by omega)
  rw [show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega, Nat.sub_self, pow_zero, mul_one] at hfin
  have hMle : M (finrank ℝ E - 1) ≤ μ FL := by
    rw [hM]
    exact measure_mono Set.inter_subset_left
  have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (finrank ℝ E), lam i :=
    Finset.prod_nonneg fun i hi ↦ (hpos i (Finset.mem_range.1 hi)).le
  have hle2 : ENNReal.ofReal (∏ i ∈ Finset.range (finrank ℝ E), lam i) * μ B
      ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * μ FL := by
    rw [← hvol]
    exact le_trans hfin (mul_le_mul_right hMle _)
  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hcalc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFLfin) hle2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hprodnn,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 ^ finrank ℝ E), hFLcov] at hcalc
  exact hcalc

end ZLattice









end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/GaussMeasure.lean
section




section

open MeasureTheory Measure Set Metric ENNReal
open scoped Real


noncomputable def gaussDensity {E : Type*} [NormedAddCommGroup E] (x : E) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2))

theorem gaussDensity_def {E : Type*} [NormedAddCommGroup E] (x : E) :
    gaussDensity x = ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2)) := rfl

@[simp]
theorem gaussDensity_zero {E : Type*} [NormedAddCommGroup E] : gaussDensity (0 : E) = 1 := by
  rw [gaussDensity_def, norm_zero]
  norm_num

@[fun_prop]
theorem measurable_gaussDensity {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : Measurable (gaussDensity : E → ℝ≥0∞) := by
  unfold gaussDensity; fun_prop

theorem gaussDensity_le_one {E : Type*} [NormedAddCommGroup E] (x : E) : gaussDensity x ≤ 1 := by
  rw [gaussDensity, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, sq_nonneg ‖x‖]




theorem lintegral_eq_lintegral_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  have h1 : ∫⁻ x, f x ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f x.1 ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  rw [h1, ← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) (fun p => f ((p.2 : ℝ) • (p.1 : E)))]
  refine lintegral_congr fun x => ?_
  have hx : (x : E) ≠ 0 := x.2
  have hn : (0 : ℝ) < ‖(x : E)‖ := by simpa using hx
  rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
    mul_inv_cancel₀ hn.ne', one_smul]


theorem lintegral_eq_lintegral_sphere' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ), f ((r : ℝ) • (u : E))
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) ∂μ.toSphere := by
  rw [lintegral_eq_lintegral_sphere μ f, lintegral_prod]
  exact (hf.comp (by fun_prop)).aemeasurable


theorem lintegral_gaussian_pi (ι : Type*) [Fintype ι] :
    ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2)) = 1 := by
  have hprod : ∀ y : ι → ℝ, Real.exp (-π * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-π * (y i) ^ 2) := by
    intro y
    rw [← Real.exp_sum, Finset.mul_sum]
  have hint : Integrable (fun y : ι → ℝ => ∏ i, Real.exp (-π * (y i) ^ 2)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq Real.pi_pos)
  have hone : (∫ t : ℝ, Real.exp (-π * t ^ 2)) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  have hval : ∫ y : ι → ℝ, ∏ i, Real.exp (-π * (y i) ^ 2) = 1 := by
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-π * t ^ 2)), hone, one_pow]
  calc ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2))
      = ∫⁻ y : ι → ℝ, ENNReal.ofReal (∏ i, Real.exp (-π * (y i) ^ 2)) :=
        lintegral_congr fun y => by rw [hprod]
    _ = ENNReal.ofReal (∫ y : ι → ℝ, ∏ i, Real.exp (-π * (y i) ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

theorem lintegral_gaussDensity_euclidean (ι : Type*) [Fintype ι] :
    ∫⁻ x : EuclideanSpace ℝ ι, gaussDensity x = 1 := by
  have hm : Measurable fun y : ι → ℝ => ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2)) := by
    fun_prop
  rw [← lintegral_gaussian_pi ι, ← (PiLp.volume_preserving_ofLp ι).lintegral_comp hm]
  refine lintegral_congr fun x => ?_
  rw [gaussDensity, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp


theorem lintegral_gaussDensity_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ x : E, gaussDensity x = 1 := by
  have hm : Measurable (gaussDensity : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞) := by
    unfold gaussDensity; fun_prop
  rw [← lintegral_gaussDensity_euclidean (Fin (Module.finrank ℝ E)),
    ← (stdOrthonormalBasis ℝ E).measurePreserving_repr.lintegral_comp hm]
  exact lintegral_congr fun x => by
    rw [gaussDensity, gaussDensity, (stdOrthonormalBasis ℝ E).repr.norm_map]


noncomputable def unitVolumeRadius (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : ℝ :=
  (volume (ball (0 : E) 1)).toReal ^ (-(1 / (Module.finrank ℝ E : ℝ)))

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

theorem volume_ball_one_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

theorem unitVolumeRadius_pos : 0 < unitVolumeRadius E :=
  Real.rpow_pos_of_pos volume_ball_one_pos _


theorem volume_closedBall_unitVolumeRadius :
    volume (closedBall (0 : E) (unitVolumeRadius E)) = 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h1 : closedBall (0 : E) (unitVolumeRadius E) = univ := by
      ext x; simp [Subsingleton.elim x (0 : E), unitVolumeRadius_pos.le]
    have hg : ∀ x : E, gaussDensity x = 1 := fun x => by
      rw [Subsingleton.elim x (0 : E), gaussDensity_zero]
    calc volume (closedBall (0 : E) (unitVolumeRadius E)) = ∫⁻ _ : E, 1 := by
          rw [lintegral_one, h1]
      _ = ∫⁻ x : E, gaussDensity x := lintegral_congr fun x => (hg x).symm
      _ = 1 := lintegral_gaussDensity_eq_one
  have hv : 0 < (volume (ball (0 : E) 1)).toReal := volume_ball_one_pos
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  rw [Measure.addHaar_closedBall volume 0 unitVolumeRadius_pos.le, unitVolumeRadius,
    ← Real.rpow_natCast ((volume (ball (0 : E) 1)).toReal ^ (-(1 / (Module.finrank ℝ E : ℝ))))
      (Module.finrank ℝ E),
    ← Real.rpow_mul hv.le,
    show -(1 / (Module.finrank ℝ E : ℝ)) * (Module.finrank ℝ E : ℝ) = -1 by field_simp,
    Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ENNReal.inv_mul_cancel (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]

end

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/PrekopaLeindler.lean
section




section

open MeasureTheory Set Pointwise


theorem ENNReal.geom_mean_le_arith_mean2_weighted {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (p₁ p₂ : ENNReal) :
    p₁ ^ w₁ * p₂ ^ w₂ ≤ ENNReal.ofReal w₁ * p₁ + ENNReal.ofReal w₂ * p₂ := by
  rcases eq_or_lt_of_le hw₁ with hz | hpos₁
  · have h₂ : w₂ = 1 := by rw [← hw, ← hz, zero_add]
    rw [← hz, h₂]
    simp
  rcases eq_or_lt_of_le hw₂ with hz | hpos₂
  · have h₁ : w₁ = 1 := by rw [← hw, ← hz, add_zero]
    rw [← hz, h₁]
    simp
  have hc₁ : ENNReal.ofReal w₁ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos₁]
  have hc₂ : ENNReal.ofReal w₂ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos₂]
  rcases eq_or_ne p₁ ⊤ with hp | hp
  · rw [hp]
    simp [ENNReal.mul_top hc₁]
  rcases eq_or_ne p₂ ⊤ with hp' | hp'
  · rw [hp']
    simp [ENNReal.mul_top hc₂]
  lift p₁ to NNReal using hp
  lift p₂ to NNReal using hp'
  have e₁ : (w₁.toNNReal : ℝ) = w₁ := Real.coe_toNNReal w₁ hw₁
  have e₂ : (w₂.toNNReal : ℝ) = w₂ := Real.coe_toNNReal w₂ hw₂
  have hsum : w₁.toNNReal + w₂.toNNReal = 1 := by
    apply NNReal.coe_injective
    push_cast [e₁, e₂]
    exact hw
  have hmain := NNReal.geom_mean_le_arith_mean2_weighted w₁.toNNReal w₂.toNNReal p₁ p₂ hsum
  rw [← ENNReal.coe_rpow_of_nonneg _ hw₁, ← ENNReal.coe_rpow_of_nonneg _ hw₂]
  calc ((p₁ ^ w₁ : NNReal) : ENNReal) * ((p₂ ^ w₂ : NNReal) : ENNReal)
      = ((p₁ ^ w₁ * p₂ ^ w₂ : NNReal) : ENNReal) := (ENNReal.coe_mul _ _).symm
    _ ≤ ((w₁.toNNReal * p₁ + w₂.toNNReal * p₂ : NNReal) : ENNReal) := by
        rw [ENNReal.coe_le_coe]
        calc p₁ ^ w₁ * p₂ ^ w₂
            = p₁ ^ (w₁.toNNReal : ℝ) * p₂ ^ (w₂.toNNReal : ℝ) := by rw [e₁, e₂]
          _ ≤ w₁.toNNReal * p₁ + w₂.toNNReal * p₂ := hmain
    _ = ENNReal.ofReal w₁ * p₁ + ENNReal.ofReal w₂ * p₂ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
        rfl


theorem ENNReal.iSup_rpow {ι : Sort*} (u : ι → ENNReal) {p : ℝ} (hp : 0 < p) :
    (⨆ i, u i) ^ p = ⨆ i, u i ^ p := by
  have h := (ENNReal.orderIsoRpow p hp).map_iSup u
  simp only [ENNReal.orderIsoRpow_apply] at h
  exact h


private theorem Real.volume_add_volume_le_volume_add_of_isCompact {s t : Set ℝ} (hs : IsCompact s)
    (ht : IsCompact t) (hsne : s.Nonempty) (htne : t.Nonempty) :
    volume s + volume t ≤ volume (s + t) := by
  set a := sSup s with hadef
  set b := sInf t with hbdef
  have ha : a ∈ s := hs.sSup_mem hsne
  have hb : b ∈ t := ht.sInf_mem htne
  set A : Set ℝ := (· + b) '' s with hA
  set B : Set ℝ := (a + ·) '' t with hB
  have hBm : MeasurableSet B := (ht.image (by fun_prop)).measurableSet
  have hAsub : A ⊆ s + t := by rintro _ ⟨u, hu, rfl⟩; exact Set.add_mem_add hu hb
  have hBsub : B ⊆ s + t := by rintro _ ⟨v, hv, rfl⟩; exact Set.add_mem_add ha hv
  have hinter : A ∩ B ⊆ {a + b} := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hx⟩⟩
    have hx' : a + v = u + b := hx
    have h1 : u ≤ a := le_csSup hs.bddAbove hu
    have h2 : b ≤ v := csInf_le ht.bddBelow hv
    change u + b = a + b
    linarith
  have h0 : volume (A ∩ B) = 0 := measure_mono_null hinter (measure_singleton _)
  have hvol : volume (A ∪ B) + volume (A ∩ B) = volume A + volume B :=
    measure_union_add_inter A hBm
  have hAv : volume A = volume s := by simp [hA]
  have hBv : volume B = volume t := by simp [hB]
  calc volume s + volume t = volume A + volume B := by rw [hAv, hBv]
    _ = volume (A ∪ B) := by rw [← hvol, h0, add_zero]
    _ ≤ volume (s + t) := measure_mono (union_subset hAsub hBsub)


theorem Real.volume_add_volume_le_volume_add {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hsne : s.Nonempty) (htne : t.Nonempty) :
    volume s + volume t ≤ volume (s + t) := by
  obtain ⟨x₀, hx₀⟩ := hsne
  obtain ⟨y₀, hy₀⟩ := htne
  rcases eq_or_ne (volume (s + t)) ⊤ with hst | hst
  · simp [hst]
  have hsv : volume s ≠ ⊤ := by
    intro h
    refine hst (top_le_iff.mp ?_)
    have hle : volume ((· + y₀) '' s) ≤ volume (s + t) :=
      measure_mono (by rintro _ ⟨u, hu, rfl⟩; exact Set.add_mem_add hu hy₀)
    simpa [h] using hle
  have htv : volume t ≠ ⊤ := by
    intro h
    refine hst (top_le_iff.mp ?_)
    have hle : volume ((x₀ + ·) '' t) ≤ volume (s + t) :=
      measure_mono (by rintro _ ⟨v, hv, rfl⟩; exact Set.add_mem_add hx₀ hv)
    simpa [h] using hle
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : (ε : ENNReal) / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨K, hKs, hKc, hK⟩ := hs.exists_isCompact_lt_add hsv hhalf
  obtain ⟨L, hLt, hLc, hL⟩ := ht.exists_isCompact_lt_add htv hhalf
  set K' : Set ℝ := insert x₀ K with hK'
  set L' : Set ℝ := insert y₀ L with hL'
  have hKK' : volume K ≤ volume K' := measure_mono (Set.subset_insert _ _)
  have hLL' : volume L ≤ volume L' := measure_mono (Set.subset_insert _ _)
  have hcomp := Real.volume_add_volume_le_volume_add_of_isCompact (hKc.insert x₀) (hLc.insert y₀)
    ⟨x₀, Set.mem_insert _ _⟩ ⟨y₀, Set.mem_insert _ _⟩
  have hsub : K' + L' ⊆ s + t :=
    Set.add_subset_add (Set.insert_subset hx₀ hKs) (Set.insert_subset hy₀ hLt)
  calc volume s + volume t ≤ (volume K + (ε : ENNReal) / 2) + (volume L + (ε : ENNReal) / 2) :=
        add_le_add hK.le hL.le
    _ = (volume K + volume L) + ((ε : ENNReal) / 2 + (ε : ENNReal) / 2) := by ring
    _ ≤ (volume K' + volume L') + (ε : ENNReal) := by
        rw [ENNReal.add_halves]
        exact add_le_add (add_le_add hKK' hLL') le_rfl
    _ ≤ volume (K' + L') + (ε : ENNReal) := add_le_add hcomp le_rfl
    _ ≤ volume (s + t) + (ε : ENNReal) := add_le_add (measure_mono hsub) le_rfl


private theorem Real.volume_setOf_ofReal_lt (c : ENNReal) :
    volume {t : ℝ | 0 < t ∧ ENNReal.ofReal t < c} = c := by
  rcases eq_or_ne c ⊤ with hc | hc
  · subst hc
    have h : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ⊤} = Ioi (0 : ℝ) := by
      ext t; simp [ENNReal.ofReal_lt_top]
    rw [h, Real.volume_Ioi]
  · have h : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < c} = Ioo 0 c.toReal := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mpr h2⟩
    rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]


theorem MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  have hS : MeasurableSet {p : α × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 < f p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst))
  set F : α → ℝ → ENNReal := fun x t =>
    Set.indicator {p : α × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 < f p.1} 1 (x, t) with hF
  have hFm : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have h1 : ∀ x, ∫⁻ t, F x t = f x := by
    intro x
    have he : (fun t => F x t) = Set.indicator {t : ℝ | 0 < t ∧ ENNReal.ofReal t < f x} 1 := by
      ext t; simp [hF, Set.indicator_apply]
    have hm : MeasurableSet {t : ℝ | 0 < t ∧ ENNReal.ofReal t < f x} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [he, lintegral_indicator_one hm, Real.volume_setOf_ofReal_lt]
  have h2 : ∀ t : ℝ, 0 < t → ∫⁻ x, F x t ∂μ = μ {x | ENNReal.ofReal t < f x} := by
    intro t ht
    have he : (fun x => F x t) = Set.indicator {x | ENNReal.ofReal t < f x} 1 := by
      ext x; simp [hF, Set.indicator_apply, ht]
    rw [he, lintegral_indicator_one (measurableSet_lt measurable_const hf)]
  have h3 : ∀ t : ℝ, t ≤ 0 → ∫⁻ x, F x t ∂μ = 0 := by
    intro t ht
    have he : (fun x => F x t) = fun _ => (0 : ENNReal) := by
      ext x; simp [hF, Set.indicator_apply, not_lt.mpr ht]
    rw [he, lintegral_zero]
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, (∫⁻ t, F x t) ∂μ := by simp_rw [h1]
    _ = ∫⁻ t, (∫⁻ x, F x t ∂μ) := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        rcases lt_or_ge 0 t with ht | ht
        · rw [h2 t ht, Set.indicator_of_mem (mem_Ioi.mpr ht)]
        · rw [h3 t ht, Set.indicator_of_notMem (by simpa using ht)]


private theorem Real.prekopaLeindler_of_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ y, g y ≤ 1)
    (hfne : ∀ t : ℝ, 0 < t → t < 1 → {x | ENNReal.ofReal t < f x}.Nonempty)
    (hgne : ∀ t : ℝ, 0 < t → t < 1 → {y | ENNReal.ofReal t < g y}.Nonempty)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    ENNReal.ofReal a * (∫⁻ x, f x) + ENNReal.ofReal b * (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  have hstep : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x}
        + ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y}
        ≤ volume {z | ENNReal.ofReal t < h z} := by
    intro t ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hAm : MeasurableSet {x | ENNReal.ofReal t < f x} := measurableSet_lt measurable_const hf
      have hBm : MeasurableSet {y | ENNReal.ofReal t < g y} := measurableSet_lt measurable_const hg
      obtain ⟨x₀, hx₀⟩ := hfne t ht ht1
      obtain ⟨y₀, hy₀⟩ := hgne t ht ht1
      have hc0 : ENNReal.ofReal t ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr ht]
      have hcT : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      have hcpos : 0 < ENNReal.ofReal t := pos_iff_ne_zero.mpr hc0
      have hsub : a • {x | ENNReal.ofReal t < f x} + b • {y | ENNReal.ofReal t < g y}
          ⊆ {z | ENNReal.ofReal t < h z} := by
        rintro z ⟨p, hp, q, hq, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hp
        obtain ⟨v, hv, rfl⟩ := hq
        change ENNReal.ofReal t < h (a • u + b • v)
        refine lt_of_lt_of_le ?_ (key u v)
        have hsplit : ENNReal.ofReal t = ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ b := by
          rw [← ENNReal.rpow_add _ _ hc0 hcT, hab, ENNReal.rpow_one]
        rw [hsplit]
        have h1 : ENNReal.ofReal t ^ a < f u ^ a := ENNReal.rpow_lt_rpow hu ha
        have h2 : ENNReal.ofReal t ^ b ≤ g v ^ b := ENNReal.rpow_le_rpow hv.le hb.le
        calc ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ b
            = ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ a := mul_comm _ _
          _ < ENNReal.ofReal t ^ b * f u ^ a :=
              ENNReal.mul_lt_mul_right (ENNReal.rpow_pos hcpos hcT).ne'
                (ENNReal.rpow_ne_top_of_nonneg hb.le hcT) h1
          _ = f u ^ a * ENNReal.ofReal t ^ b := mul_comm _ _
          _ ≤ f u ^ a * g v ^ b := by gcongr
      have hBM := Real.volume_add_volume_le_volume_add (hAm.const_smul₀ a) (hBm.const_smul₀ b)
        ⟨a • x₀, ⟨x₀, hx₀, rfl⟩⟩ ⟨b • y₀, ⟨y₀, hy₀, rfl⟩⟩
      have hvA : volume (a • {x | ENNReal.ofReal t < f x})
          = ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x} := by
        rw [Measure.addHaar_smul]; simp [abs_of_pos ha]
      have hvB : volume (b • {y | ENNReal.ofReal t < g y})
          = ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y} := by
        rw [Measure.addHaar_smul]; simp [abs_of_pos hb]
      calc ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x}
            + ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y}
          = volume (a • {x | ENNReal.ofReal t < f x})
            + volume (b • {y | ENNReal.ofReal t < g y}) := by rw [hvA, hvB]
        _ ≤ volume (a • {x | ENNReal.ofReal t < f x} + b • {y | ENNReal.ofReal t < g y}) := hBM
        _ ≤ volume {z | ENNReal.ofReal t < h z} := measure_mono hsub
    · have h1t : (1 : ENNReal) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht1
      have hAe : {x | ENNReal.ofReal t < f x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          absurd hx (not_lt.mpr (le_trans (hf1 x) h1t))
      have hBe : {y | ENNReal.ofReal t < g y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
          absurd hy (not_lt.mpr (le_trans (hg1 y) h1t))
      simp [hAe, hBe]
  rw [MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hf,
    MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hg,
    MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_lintegral_add _ _) (lintegral_mono_ae ?_)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact hstep t ht


private theorem Real.prekopaLeindler_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {M N : ENNReal} (hM0 : M ≠ 0) (hMT : M ≠ ⊤) (hN0 : N ≠ 0) (hNT : N ≠ ⊤)
    (hfM : ∀ x, f x ≤ M) (hgN : ∀ y, g y ≤ N)
    (hfsup : ∀ t : ℝ, 0 < t → t < 1 → ∃ x, ENNReal.ofReal t * M < f x)
    (hgsup : ∀ t : ℝ, 0 < t → t < 1 → ∃ y, ENNReal.ofReal t * N < g y)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  have hMi : M⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hMT
  have hMiT : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hM0
  have hNi : N⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hNT
  have hNiT : N⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN0
  have hMa0 : M ^ a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hMT).ne'
  have hMaT : M ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hMT
  have hNb0 : N ^ b ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN0) hNT).ne'
  have hNbT : N ^ b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hb.le hNT
  set c : ENNReal := (M ^ a * N ^ b)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top hMaT hNbT)
  have hcT : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [hMa0, hNb0])
  have hcomp : ∀ u v : ENNReal, (M⁻¹ * u) ^ a * (N⁻¹ * v) ^ b = c * (u ^ a * v ^ b) := by
    intro u v
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ENNReal.inv_rpow, ENNReal.inv_rpow, hc, ENNReal.mul_inv (Or.inl hMa0) (Or.inl hMaT)]
    ring
  have hunit := Real.prekopaLeindler_of_le_one ha hb hab (f := fun x => M⁻¹ * f x)
    (g := fun y => N⁻¹ * g y) (h := fun z => c * h z)
    (measurable_const.mul hf) (measurable_const.mul hg) (measurable_const.mul hh)
    (fun x => by
      calc M⁻¹ * f x ≤ M⁻¹ * M := by gcongr; exact hfM x
        _ = 1 := ENNReal.inv_mul_cancel hM0 hMT)
    (fun y => by
      calc N⁻¹ * g y ≤ N⁻¹ * N := by gcongr; exact hgN y
        _ = 1 := ENNReal.inv_mul_cancel hN0 hNT)
    (fun t ht ht1 => by
      obtain ⟨x, hx⟩ := hfsup t ht ht1
      refine ⟨x, ?_⟩
      have hlt : M⁻¹ * (ENNReal.ofReal t * M) < M⁻¹ * f x :=
        ENNReal.mul_lt_mul_right hMi hMiT hx
      calc ENNReal.ofReal t = M⁻¹ * (ENNReal.ofReal t * M) := by
            rw [mul_comm (ENNReal.ofReal t) M, ← mul_assoc, ENNReal.inv_mul_cancel hM0 hMT,
              one_mul]
        _ < M⁻¹ * f x := hlt)
    (fun t ht ht1 => by
      obtain ⟨y, hy⟩ := hgsup t ht ht1
      refine ⟨y, ?_⟩
      have hlt : N⁻¹ * (ENNReal.ofReal t * N) < N⁻¹ * g y :=
        ENNReal.mul_lt_mul_right hNi hNiT hy
      calc ENNReal.ofReal t = N⁻¹ * (ENNReal.ofReal t * N) := by
            rw [mul_comm (ENNReal.ofReal t) N, ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNT,
              one_mul]
        _ < N⁻¹ * g y := hlt)
    (fun x y => by rw [hcomp]; gcongr; exact key x y)
  rw [lintegral_const_mul' _ _ hMiT, lintegral_const_mul' _ _ hNiT,
    lintegral_const_mul' _ _ hcT] at hunit
  have hAM := ENNReal.geom_mean_le_arith_mean2_weighted ha.le hb.le hab
    (M⁻¹ * ∫⁻ x, f x) (N⁻¹ * ∫⁻ y, g y)
  rw [hcomp] at hAM
  exact (ENNReal.mul_le_mul_iff_right hc0 hcT).mp (hAM.trans hunit)


theorem Real.prekopaLeindler {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  rcases eq_or_ne (∫⁻ x, f x) 0 with hF0 | hF0
  · rw [hF0, ENNReal.zero_rpow_of_pos ha, zero_mul]; exact zero_le
  rcases eq_or_ne (∫⁻ y, g y) 0 with hG0 | hG0
  · rw [hG0, ENNReal.zero_rpow_of_pos hb, mul_zero]; exact zero_le
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF0 (by simp [hcon])
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, g y₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG0 (by simp [hcon])
  set F : ℕ → ℝ → ENNReal := fun n x => min (f x) ((n : ENNReal) + 1) with hFdef
  set G : ℕ → ℝ → ENNReal := fun n y => min (g y) ((n : ENNReal) + 1) with hGdef
  have htopsup : ⨆ n : ℕ, ((n : ENNReal) + 1) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← ENNReal.iSup_natCast]
    exact iSup_mono fun n => le_self_add
  have hFlim : ∀ x, ⨆ n, F n x = f x := by
    intro x
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (htopsup ▸ lt_of_lt_of_le hc le_top :
      c < ⨆ n : ℕ, ((n : ENNReal) + 1))
    exact lt_of_lt_of_le (lt_min hc hn) (le_iSup (fun n => F n x) n)
  have hGlim : ∀ y, ⨆ n, G n y = g y := by
    intro y
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (htopsup ▸ lt_of_lt_of_le hc le_top :
      c < ⨆ n : ℕ, ((n : ENNReal) + 1))
    exact lt_of_lt_of_le (lt_min hc hn) (le_iSup (fun n => G n y) n)
  have hFmono : Monotone F := fun n m hnm x => by
    simp only [hFdef]
    exact min_le_min le_rfl (by gcongr)
  have hGmono : Monotone G := fun n m hnm y => by
    simp only [hGdef]
    exact min_le_min le_rfl (by gcongr)
  have hFmeas : ∀ n, Measurable (F n) := fun n => hf.min measurable_const
  have hGmeas : ∀ n, Measurable (G n) := fun n => hg.min measurable_const
  have hFint : (∫⁻ x, f x) = ⨆ n, ∫⁻ x, F n x := by
    rw [← lintegral_iSup hFmeas hFmono]
    exact lintegral_congr fun x => (hFlim x).symm
  have hGint : (∫⁻ y, g y) = ⨆ n, ∫⁻ y, G n y := by
    rw [← lintegral_iSup hGmeas hGmono]
    exact lintegral_congr fun y => (hGlim y).symm
  have hbdd : ∀ n : ℕ, (∫⁻ x, F n x) ^ a * (∫⁻ y, G n y) ^ b ≤ ∫⁻ z, h z := by
    intro n
    set M : ENNReal := ⨆ x, F n x with hM
    set N : ENNReal := ⨆ y, G n y with hN
    have hMT : M ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (iSup_le fun x => ?_ : M ≤ (n : ENNReal) + 1)
      exact min_le_right _ _
    have hNT : N ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (iSup_le fun y => ?_ : N ≤ (n : ENNReal) + 1)
      exact min_le_right _ _
    have hM0 : M ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup (fun x => F n x) x₀))
      simp only [hFdef, lt_min_iff, pos_iff_ne_zero]
      exact ⟨hx₀, by simp⟩
    have hN0 : N ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup (fun y => G n y) y₀))
      simp only [hGdef, lt_min_iff, pos_iff_ne_zero]
      exact ⟨hy₀, by simp⟩
    refine Real.prekopaLeindler_of_le ha hb hab (hFmeas n) (hGmeas n) hh hM0 hMT hN0 hNT
      (fun x => le_iSup (fun x => F n x) x) (fun y => le_iSup (fun y => G n y) y)
      (fun t ht ht1 => ?_) (fun t ht ht1 => ?_) (fun x y => ?_)
    · have hlt : ENNReal.ofReal t * M < M := by
        calc ENNReal.ofReal t * M = M * ENNReal.ofReal t := mul_comm _ _
          _ < M * 1 := ENNReal.mul_lt_mul_right hM0 hMT (ENNReal.ofReal_lt_one.mpr ht1)
          _ = M := mul_one M
      exact lt_iSup_iff.mp hlt
    · have hlt : ENNReal.ofReal t * N < N := by
        calc ENNReal.ofReal t * N = N * ENNReal.ofReal t := mul_comm _ _
          _ < N * 1 := ENNReal.mul_lt_mul_right hN0 hNT (ENNReal.ofReal_lt_one.mpr ht1)
          _ = N := mul_one N
      exact lt_iSup_iff.mp hlt
    · refine le_trans ?_ (key x y)
      gcongr
      · exact min_le_left _ _
      · exact min_le_left _ _
  rw [hFint, hGint, ENNReal.iSup_rpow _ ha, ENNReal.iSup_rpow _ hb, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  refine le_trans ?_ (hbdd (max n m))
  gcongr
  · exact hFmono (le_max_left n m) _
  · exact hGmono (le_max_right n m) _


def HasPrekopaLeindler {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 → ∀ (f g h : E → ENNReal),
    Measurable f → Measurable g → Measurable h →
      (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
      (∫⁻ x, f x ∂μ) ^ a * (∫⁻ y, g y ∂μ) ^ b ≤ ∫⁻ z, h z ∂μ


theorem hasPrekopaLeindler_real : HasPrekopaLeindler (volume : Measure ℝ) :=
  fun _ _ ha hb hab _ _ _ hf hg hh key => Real.prekopaLeindler ha hb hab hf hg hh key


theorem HasPrekopaLeindler.prod {E F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {μ : Measure E} {ν : Measure F}
    [SFinite ν] (hE : HasPrekopaLeindler μ) (hF : HasPrekopaLeindler ν) :
    HasPrekopaLeindler (μ.prod ν) := by
  intro a b ha hb hab f g h hf hg hh key
  have hkey1 : ∀ x₁ y₁ : E, (∫⁻ x₂, f (x₁, x₂) ∂ν) ^ a * (∫⁻ y₂, g (y₁, y₂) ∂ν) ^ b
      ≤ ∫⁻ z₂, h (a • x₁ + b • y₁, z₂) ∂ν := by
    intro x₁ y₁
    refine hF a b ha hb hab _ _ _ (hf.comp measurable_prodMk_left)
      (hg.comp measurable_prodMk_left) (hh.comp measurable_prodMk_left) fun x₂ y₂ => ?_
    exact key (x₁, x₂) (y₁, y₂)
  have hmf : Measurable fun x₁ => ∫⁻ x₂, f (x₁, x₂) ∂ν := hf.lintegral_prod_right'
  have hmg : Measurable fun y₁ => ∫⁻ y₂, g (y₁, y₂) ∂ν := hg.lintegral_prod_right'
  have hmh : Measurable fun z₁ => ∫⁻ z₂, h (z₁, z₂) ∂ν := hh.lintegral_prod_right'
  have hmain := hE a b ha hb hab _ _ _ hmf hmg hmh hkey1
  rwa [← lintegral_prod _ hf.aemeasurable, ← lintegral_prod _ hg.aemeasurable,
    ← lintegral_prod _ hh.aemeasurable] at hmain


theorem HasPrekopaLeindler.of_measurePreserving {E F : Type*} [MeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ₗ[ℝ] F)
    (he : MeasurePreserving e μ ν) (hsymm : Measurable e.symm)
    (hF : HasPrekopaLeindler ν) : HasPrekopaLeindler μ := by
  intro a b ha hb hab f g h hf hg hh key
  have htrans : ∀ u : E → ENNReal, Measurable u →
      ∫⁻ x : F, (u ∘ e.symm) x ∂ν = ∫⁻ x : E, u x ∂μ := by
    intro u hu
    rw [← he.lintegral_comp (hu.comp hsymm)]
    exact lintegral_congr fun x => by simp
  have hkey : ∀ u v : F, (f ∘ e.symm) u ^ a * (g ∘ e.symm) v ^ b
      ≤ (h ∘ e.symm) (a • u + b • v) := by
    intro u v
    have hlin : e.symm (a • u + b • v) = a • e.symm u + b • e.symm v := by
      simp [map_add, map_smul]
    simpa [Function.comp_apply, hlin] using key (e.symm u) (e.symm v)
  have hmain := hF a b ha hb hab (f ∘ e.symm) (g ∘ e.symm) (h ∘ e.symm) (hf.comp hsymm)
    (hg.comp hsymm) (hh.comp hsymm) hkey
  rwa [htrans f hf, htrans g hg, htrans h hh] at hmain


theorem hasPrekopaLeindler_pi : ∀ n : ℕ, HasPrekopaLeindler (volume : Measure (Fin n → ℝ))
  | 0 => by
    intro a b ha hb hab f g h _ _ _ key
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    have hint : ∀ u : (Fin 0 → ℝ) → ENNReal, ∫⁻ x, u x = u 0 := by
      intro u
      have hc : (fun x : Fin 0 → ℝ => u x) = fun _ => u 0 :=
        _root_.funext fun x => congrArg u (_root_.funext fun i => i.elim0)
      rw [hc, lintegral_const, hvol, mul_one]
    rw [hint f, hint g, hint h]
    simpa using key 0 0
  | (n + 1) => by
    have hprod : HasPrekopaLeindler (volume : Measure (ℝ × (Fin n → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact hasPrekopaLeindler_real.prod (hasPrekopaLeindler_pi n)
    refine HasPrekopaLeindler.of_measurePreserving
      (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) => ℝ)).symm ?_ ?_ hprod
    · exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 :
        MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) _ _)
    · simp only [LinearEquiv.symm_symm]
      refine measurable_pi_iff.mpr fun i => ?_
      induction i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd


theorem hasPrekopaLeindler_euclideanSpace (n : ℕ) :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
    (PiLp.volume_preserving_ofLp (Fin n)) (PiLp.volume_preserving_toLp (Fin n)).measurable
    (hasPrekopaLeindler_pi n)

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/LogConcave.lean
section




section

open MeasureTheory Set


def LogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ENNReal) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ x y, f x ^ a * f y ^ b ≤ f (a • x + b • y)




theorem LogConcave.convex_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) (c : ENNReal) : Convex ℝ {x | c < f x} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine (lt_min hx hy).trans_le (le_trans ?_ (hf a b ha0 hb0 hab x y))
  calc min (f x) (f y) = min (f x) (f y) ^ (a + b) := by rw [hab, ENNReal.rpow_one]
    _ = min (f x) (f y) ^ a * min (f x) (f y) ^ b :=
        ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le
    _ ≤ f x ^ a * f y ^ b :=
        mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha0.le)
          (ENNReal.rpow_le_rpow (min_le_right _ _) hb0.le)


theorem logConcave_indicator {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (c : ENNReal) : LogConcave (Set.indicator s (fun _ => c)) := by
  intro a b ha hb hab x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hs hx hy ha.le hb.le hab),
        ← ENNReal.rpow_add_of_nonneg a b ha.le hb.le, hab, ENNReal.rpow_one]
    · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]




theorem LogConcave.setLIntegral_prod_right {E F : Type*} [MeasurableSpace E] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {ν : Measure F}
    (hF : HasPrekopaLeindler ν) {f : E × F → ENNReal} (hf : Measurable f) (hlc : LogConcave f)
    {A : Set F} (hA : MeasurableSet A) (hAc : Convex ℝ A) :
    LogConcave fun x => ∫⁻ y in A, f (x, y) ∂ν := by
  intro a b ha hb hab x₁ x₂
  have hind : ∀ x : E, (∫⁻ y in A, f (x, y) ∂ν)
      = ∫⁻ y, Set.indicator A (fun y => f (x, y)) y ∂ν :=
    fun x => (lintegral_indicator hA _).symm
  have hmeas : ∀ x : E, Measurable (Set.indicator A fun y => f (x, y)) :=
    fun x => (hf.comp measurable_prodMk_left).indicator hA
  simp only [hind]
  refine hF a b ha hb hab _ _ _ (hmeas x₁) (hmeas x₂) (hmeas (a • x₁ + b • x₂)) fun y₁ y₂ => ?_
  by_cases hy₁ : y₁ ∈ A
  · by_cases hy₂ : y₂ ∈ A
    · rw [Set.indicator_of_mem hy₁, Set.indicator_of_mem hy₂,
        Set.indicator_of_mem (hAc hy₁ hy₂ ha.le hb.le hab)]
      exact hlc a b ha hb hab (x₁, y₁) (x₂, y₂)
    · simp [Set.indicator_of_notMem hy₂, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hy₁, ENNReal.zero_rpow_of_pos ha]

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/SliceBound.lean
section




section

open MeasureTheory Measure Set Metric ENNReal Pointwise
open scoped Real

variable {E F : Type*}


def HasSliceBound [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) (g : E → ℝ≥0∞) (Q : Set E) : Prop :=
  ∀ A : Set E, MeasurableSet A → Convex ℝ A → (∀ x ∈ A, -x ∈ A) →
    ∫⁻ x in A, g x ∂μ ≤ μ (A ∩ Q)


theorem Set.neg_eq_self_of_neg_mem {G : Type*} [InvolutiveNeg G] {A : Set G}
    (h : ∀ x ∈ A, -x ∈ A) : -A = A := by
  ext x
  simp only [Set.mem_neg]
  exact ⟨fun hx => by simpa using h _ hx, fun hx => h x hx⟩


theorem HasSliceBound.lintegral_le [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} [SFinite μ] {g : E → ℝ≥0∞} {Q : Set E}
    (hb : HasSliceBound μ g Q) (hg : Measurable g)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hfe : ∀ x, f (-x) = f x) (hflc : LogConcave f) :
    ∫⁻ x, f x * g x ∂μ ≤ ∫⁻ x in Q, f x ∂μ := by
  have hK : ∀ t : ℝ, MeasurableSet {x : E | ENNReal.ofReal t < f x} := fun t =>
    measurableSet_lt measurable_const hf
  calc ∫⁻ x, f x * g x ∂μ = ∫⁻ x, f x ∂(μ.withDensity g) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hg hf]
        exact lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.withDensity g) {x | ENNReal.ofReal t < f x} :=
        lintegral_eq_lintegral_measure_ofReal_lt _ hf
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal t < f x}, g x ∂μ :=
        lintegral_congr fun t => withDensity_apply g (hK t)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), μ ({x | ENNReal.ofReal t < f x} ∩ Q) :=
        lintegral_mono fun t => hb _ (hK t) (hflc.convex_lt _)
          (fun x hx => by change ENNReal.ofReal t < f (-x); rw [hfe x]; exact hx)
    _ = ∫⁻ t in Ioi (0 : ℝ), (μ.restrict Q) {x | ENNReal.ofReal t < f x} :=
        lintegral_congr fun t => (Measure.restrict_apply (hK t)).symm
    _ = ∫⁻ x, f x ∂(μ.restrict Q) := (lintegral_eq_lintegral_measure_ofReal_lt _ hf).symm


theorem hasSliceBound_closedBall [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (hball : μ (closedBall 0 ρ) = 1)
    (hgauss : ∫⁻ x, gaussDensity x ∂μ = 1) :
    HasSliceBound μ gaussDensity (closedBall (0 : E) ρ) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro A hA _ _
    have hcb : closedBall (0 : E) ρ = univ := by
      ext x; simp [Subsingleton.elim x (0 : E), hρ.le]
    have hg : ∀ x : E, gaussDensity x = 1 := fun x => by
      rw [Subsingleton.elim x (0 : E), gaussDensity_zero]
    simp [hg, hcb]
  intro A hA hAconv hAsymm
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have h0 : (0 : E) ∈ A := by
    have := hAconv ha (hAsymm a ha) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa using this
  set n := Module.finrank ℝ E with hn
  set W := Measure.volumeIoiPow (n - 1) with hW
  set c : ℝ≥0∞ := ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-π * (r : ℝ) ^ 2)) ∂W with hcdef
  set d : ℝ≥0∞ := W {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} with hddef
  have hnorm : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)), ‖(r : ℝ) • (u : E)‖ = (r : ℝ) := by
    intro u r
    rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_eq_abs, abs_of_pos r.2]
  have hgsmul : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      gaussDensity ((r : ℝ) • (u : E)) = ENNReal.ofReal (Real.exp (-π * (r : ℝ) ^ 2)) := by
    intro u r; rw [gaussDensity_def, hnorm]
  have hSne : μ.toSphere univ ≠ 0 := by
    simp only [ne_eq, measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero μ
  have hStop : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hdmeas : MeasurableSet {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} :=
    measurable_subtype_coe measurableSet_Iic
  have claim1 : μ.toSphere univ * c = 1 := by
    rw [← hgauss, lintegral_eq_lintegral_sphere' μ (f := gaussDensity) (by fun_prop),
      show (fun u : sphere (0 : E) 1 => ∫⁻ r : Ioi (0 : ℝ), gaussDensity ((r : ℝ) • (u : E)) ∂W)
        = fun _ => c from _root_.funext fun u => lintegral_congr fun r => hgsmul u r,
      lintegral_const, mul_comm]
  have hcbmem : ∀ (u : sphere (0 : E) 1) (r : Ioi (0 : ℝ)),
      ((r : ℝ) • (u : E) ∈ closedBall (0 : E) ρ) ↔ (r : ℝ) ≤ ρ := by
    intro u r; rw [mem_closedBall, dist_zero_right, hnorm]
  have hd1 : ∀ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
      Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W = d := by
    intro u
    have he : (fun r : Ioi (0 : ℝ) =>
        Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)))
        = Set.indicator {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} (fun _ => (1 : ℝ≥0∞)) := by
      funext r
      by_cases h : (r : ℝ) ≤ ρ
      · rw [Set.indicator_of_mem ((hcbmem u r).mpr h),
          Set.indicator_of_mem (show r ∈ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from h)]
      · rw [Set.indicator_of_notMem (fun hm => h ((hcbmem u r).mp hm)),
          Set.indicator_of_notMem (show r ∉ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from h)]
    rw [he, lintegral_indicator hdmeas, setLIntegral_one, hddef]
  have claim2 : μ.toSphere univ * d = 1 := by
    rw [← hball]
    have h1 : μ (closedBall (0 : E) ρ)
        = ∫⁻ x, Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
    rw [h1, lintegral_eq_lintegral_sphere' μ
      (f := Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)))
      (measurable_one.indicator measurableSet_closedBall),
      show (fun u : sphere (0 : E) 1 => ∫⁻ r : Ioi (0 : ℝ),
        Set.indicator (closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W)
        = fun _ => d from funext hd1, lintegral_const, mul_comm]
  have hcd : c = d := (ENNReal.mul_right_inj hSne hStop).mp (claim1.trans claim2.symm)
  have key : ∀ u : sphere (0 : E) 1,
      ∫⁻ r : Ioi (0 : ℝ), Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ≤
      ∫⁻ r : Ioi (0 : ℝ),
        Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W := by
    intro u
    by_cases hc : (ρ • (u : E)) ∈ A
    · have hsub : ∀ t : ℝ, 0 < t → t ≤ ρ → (t • (u : E)) ∈ A := by
        intro t ht htρ
        have h1 : (0 : ℝ) ≤ t / ρ := by positivity
        have h2 : (0 : ℝ) ≤ 1 - t / ρ := by
          have : t / ρ ≤ 1 := (div_le_one hρ).mpr htρ
          linarith
        have := hAconv hc h0 h1 h2 (by ring)
        simpa [smul_smul, div_mul_cancel₀ _ hρ.ne'] using this
      have hle : ∫⁻ r : Ioi (0 : ℝ), Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ≤ c :=
        lintegral_mono fun r => (Set.indicator_le_self _ _ _).trans (hgsmul u r).le
      refine hle.trans ?_
      rw [hcd, hddef, ← setLIntegral_one, ← lintegral_indicator hdmeas]
      refine lintegral_mono fun r => ?_
      by_cases hr : (r : ℝ) ≤ ρ
      · rw [Set.indicator_of_mem (show r ∈ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from hr),
          Set.indicator_of_mem (show ((r : ℝ) • (u : E)) ∈ A ∩ closedBall (0 : E) ρ from
            ⟨hsub r r.2 hr, (hcbmem u r).mpr hr⟩)]
      · rw [Set.indicator_of_notMem (show r ∉ {r : Ioi (0 : ℝ) | (r : ℝ) ≤ ρ} from hr)]
        exact zero_le
    · refine lintegral_mono fun r => ?_
      have hr0 : (0 : ℝ) < (r : ℝ) := r.2
      by_cases hmem : ((r : ℝ) • (u : E)) ∈ A
      · have hr : (r : ℝ) ≤ ρ := by
          by_contra hgt
          refine hc ?_
          have hgt' : ρ < (r : ℝ) := not_le.mp hgt
          have h1 : (0 : ℝ) ≤ ρ / (r : ℝ) := le_of_lt (div_pos hρ hr0)
          have h2 : (0 : ℝ) ≤ 1 - ρ / (r : ℝ) := by
            have : ρ / (r : ℝ) ≤ 1 := (div_le_one hr0).mpr hgt'.le
            linarith
          have := hAconv hmem h0 h1 h2 (by ring)
          simpa [smul_smul, div_mul_cancel₀ _ hr0.ne'] using this
        rw [Set.indicator_of_mem hmem,
          Set.indicator_of_mem (show ((r : ℝ) • (u : E)) ∈ A ∩ closedBall (0 : E) ρ from
            ⟨hmem, (hcbmem u r).mpr hr⟩)]
        exact gaussDensity_le_one _
      · rw [Set.indicator_of_notMem hmem]; exact zero_le
  calc ∫⁻ x in A, gaussDensity x ∂μ
      = ∫⁻ x, Set.indicator A gaussDensity x ∂μ := (lintegral_indicator hA _).symm
    _ = ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
          Set.indicator A gaussDensity ((r : ℝ) • (u : E)) ∂W ∂μ.toSphere :=
        lintegral_eq_lintegral_sphere' μ (measurable_gaussDensity.indicator hA)
    _ ≤ ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ),
          Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) ((r : ℝ) • (u : E)) ∂W
          ∂μ.toSphere := lintegral_mono key
    _ = ∫⁻ x, Set.indicator (A ∩ closedBall (0 : E) ρ) (fun _ => (1 : ℝ≥0∞)) x ∂μ :=
        (lintegral_eq_lintegral_sphere' μ
          (measurable_one.indicator (hA.inter measurableSet_closedBall))).symm
    _ = μ (A ∩ closedBall (0 : E) ρ) := by
        rw [lintegral_indicator (hA.inter measurableSet_closedBall), setLIntegral_one]


theorem hasSliceBound_unitVolumeBall [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    HasSliceBound (volume : Measure E) gaussDensity (closedBall (0 : E) (unitVolumeRadius E)) :=
  hasSliceBound_closedBall volume unitVolumeRadius_pos volume_closedBall_unitVolumeRadius
    lintegral_gaussDensity_eq_one


theorem HasSliceBound.prod
    [MeasurableSpace E] [AddCommGroup E] [Module ℝ E] [MeasurableNeg E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] [MeasurableNeg F]
    {μ : Measure E} {ν : Measure F} [SFinite μ] [SFinite ν]
    [μ.IsNegInvariant] [ν.IsNegInvariant]
    {g : E → ℝ≥0∞} {h : F → ℝ≥0∞} {Q : Set E} {R : Set F}
    (hg : Measurable g) (hge : ∀ x, g (-x) = g x) (hglc : LogConcave g)
    (hh : Measurable h) (hR : MeasurableSet R)
    (hRc : Convex ℝ R) (hRs : ∀ z ∈ R, -z ∈ R)
    (hPLμ : HasPrekopaLeindler μ) (hPLν : HasPrekopaLeindler ν)
    (hE : HasSliceBound μ g Q) (hF : HasSliceBound ν h R) :
    HasSliceBound (μ.prod ν) (fun p => g p.1 * h p.2) (Q ×ˢ R) := by
  intro A hA hAconv hAsymm
  set K : ℝ → Set E := fun s => {y | ENNReal.ofReal s < g y} with hKdef
  have hKmeas : ∀ s, MeasurableSet (K s) := fun s => measurableSet_lt measurable_const hg
  have hKconv : ∀ s, Convex ℝ (K s) := fun s => hglc.convex_lt _
  have hKsymm : ∀ s, ∀ y ∈ K s, -y ∈ K s := fun s y hy => by
    change ENNReal.ofReal s < g (-y); rw [hge y]; exact hy
  have hAsecE : ∀ z : F, MeasurableSet {y : E | (y, z) ∈ A} := fun z => hA.preimage (by fun_prop)
  have hAsecF : ∀ y : E, MeasurableSet {z : F | (y, z) ∈ A} := fun y => hA.preimage (by fun_prop)
  have hnegE : ∀ z : F, {y : E | (y, -z) ∈ A} = -{y : E | (y, z) ∈ A} := fun z => by
    ext y
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    exact ⟨fun hy => by simpa using hAsymm _ hy, fun hy => by simpa using hAsymm _ hy⟩
  have hnegF : ∀ y : E, {z : F | (-y, z) ∈ A} = -{z : F | (y, z) ∈ A} := fun y => by
    ext z
    simp only [Set.mem_neg, Set.mem_ofPred_eq]
    exact ⟨fun hz => by simpa using hAsymm _ hz, fun hz => by simpa using hAsymm _ hz⟩
  have hRneg : (-R : Set F) = R := Set.neg_eq_self_of_neg_mem hRs
  have hKneg : ∀ s, (-(K s) : Set E) = K s := fun s => Set.neg_eq_self_of_neg_mem (hKsymm s)
  set f : E → ℝ≥0∞ := fun y => (ν.restrict R) {z | (y, z) ∈ A} with hfdef
  set θ : ℝ → F → ℝ≥0∞ := fun s z => (μ.restrict (K s)) {y | (y, z) ∈ A} with hθdef
  have hfmeas : Measurable f := measurable_measure_prodMk_left hA
  have hθmeas : ∀ s, Measurable (θ s) := fun s => measurable_measure_prodMk_right hA
  have hΘmeas : Measurable fun p : F × ℝ => θ p.2 p.1 := by
    have hS : MeasurableSet {q : E × (F × ℝ) |
        ENNReal.ofReal q.2.2 < g q.1 ∧ (q.1, q.2.1) ∈ A} :=
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (hg.comp measurable_fst)).inter (hA.preimage (by fun_prop))
    have heq : (fun p : F × ℝ => θ p.2 p.1)
        = fun p : F × ℝ => μ ((fun y => (y, p)) ⁻¹'
          {q : E × (F × ℝ) | ENNReal.ofReal q.2.2 < g q.1 ∧ (q.1, q.2.1) ∈ A}) := by
      funext p
      rw [hθdef]
      simp only
      rw [Measure.restrict_apply' (hKmeas p.2)]
      congr 1
      ext y
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    rw [heq]
    exact measurable_measure_prodMk_right hS
  have hfeven : ∀ y, f (-y) = f y := fun y => by
    rw [hfdef]
    simp only
    rw [hnegF y, Measure.restrict_apply (hAsecF y).neg, Measure.restrict_apply (hAsecF y),
      show (-{z : F | (y, z) ∈ A} ∩ R) = -({z : F | (y, z) ∈ A} ∩ R) by
        rw [inter_neg, hRneg], measure_neg]
  have hθeven : ∀ s z, θ s (-z) = θ s z := fun s z => by
    rw [hθdef]
    simp only
    rw [hnegE z, Measure.restrict_apply' (hKmeas s), Measure.restrict_apply' (hKmeas s),
      show (-{y : E | (y, z) ∈ A} ∩ K s) = -({y : E | (y, z) ∈ A} ∩ K s) by
        rw [inter_neg, hKneg], measure_neg]
  have hindA : LogConcave (Set.indicator A (fun _ => (1 : ℝ≥0∞))) := logConcave_indicator hAconv 1
  have hindAmeas : Measurable (Set.indicator A (fun _ => (1 : ℝ≥0∞))) := measurable_one.indicator hA
  have hfeq : (fun y => ∫⁻ z in R, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (y, z) ∂ν) = f := by
    funext y
    rw [show (fun z => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (y, z))
        = Set.indicator {z | (y, z) ∈ A} (fun _ => (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator (hAsecF y), setLIntegral_one, hfdef]
  have hflc : LogConcave f :=
    hfeq ▸ LogConcave.setLIntegral_prod_right hPLν hindAmeas hindA hR hRc
  have hAswapconv : Convex ℝ {q : F × E | (q.2, q.1) ∈ A} :=
    fun _ h1 _ h2 _ _ ha hb hab => hAconv h1 h2 ha hb hab
  have hindA' : LogConcave (Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞))) :=
    logConcave_indicator hAswapconv 1
  have hindA'meas :
      Measurable (Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞))) :=
    measurable_one.indicator (hA.preimage (by fun_prop))
  have hθlc : ∀ s, LogConcave (θ s) := fun s => by
    have heq : (fun z => ∫⁻ y in K s,
        Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞)) (z, y) ∂μ) = θ s := by
      funext z
      rw [show (fun y => Set.indicator {q : F × E | (q.2, q.1) ∈ A} (fun _ => (1 : ℝ≥0∞)) (z, y))
          = Set.indicator {y | (y, z) ∈ A} (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hAsecE z), setLIntegral_one, hθdef]
    exact heq ▸ LogConcave.setLIntegral_prod_right hPLμ hindA'meas hindA' (hKmeas s) (hKconv s)
  have hlayer : ∀ S : Set E, MeasurableSet S →
      ∫⁻ y in S, g y ∂μ = ∫⁻ s in Ioi (0 : ℝ), (μ.restrict (K s)) S := by
    intro S _
    rw [lintegral_eq_lintegral_measure_ofReal_lt (μ.restrict S) hg]
    refine lintegral_congr fun s => ?_
    rw [Measure.restrict_apply (hKmeas s), Measure.restrict_apply' (hKmeas s), Set.inter_comm]
  have hW1 : Measurable (Set.indicator A (fun p : E × F => g p.1 * h p.2)) :=
    ((hg.comp measurable_fst).mul (hh.comp measurable_snd)).indicator hA
  have hW2 : Measurable (Set.indicator A (fun p : E × F => g p.1)) :=
    (hg.comp measurable_fst).indicator hA
  have hθs : ∀ z, Measurable fun s => θ s z := fun _ => hΘmeas.comp measurable_prodMk_left
  calc ∫⁻ x in A, g x.1 * h x.2 ∂(μ.prod ν)
      = ∫⁻ z, (∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ) * h z ∂ν := by
        rw [← lintegral_indicator hA, lintegral_prod _ hW1.aemeasurable,
          lintegral_lintegral_swap
            (f := fun (y : E) (z : F) =>
              Set.indicator A (fun p : E × F => g p.1 * h p.2) (y, z)) hW1.aemeasurable]
        refine lintegral_congr fun z => ?_
        rw [show (fun y => Set.indicator A (fun p : E × F => g p.1 * h p.2) (y, z))
            = Set.indicator {y | (y, z) ∈ A} (fun y => g y * h z) from rfl,
          lintegral_indicator (hAsecE z), lintegral_mul_const _ hg]
    _ = ∫⁻ z, (∫⁻ s in Ioi (0 : ℝ), θ s z * h z) ∂ν := by
        refine lintegral_congr fun z => ?_
        rw [hlayer _ (hAsecE z), ← lintegral_mul_const _ (hθs z)]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z, θ s z * h z ∂ν :=
        lintegral_lintegral_swap (f := fun (z : F) (s : ℝ) => θ s z * h z)
          (hΘmeas.mul (hh.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in R, θ s z ∂ν :=
        lintegral_mono fun s => hF.lintegral_le hh (hθmeas s) (hθeven s) (hθlc s)
    _ = ∫⁻ z in R, (∫⁻ s in Ioi (0 : ℝ), θ s z) ∂ν :=
        lintegral_lintegral_swap (f := fun (s : ℝ) (z : F) => θ s z)
          (hΘmeas.comp measurable_swap).aemeasurable
    _ = ∫⁻ z in R, (∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ) ∂ν :=
        lintegral_congr fun z => (hlayer _ (hAsecE z)).symm
    _ = ∫⁻ y, f y * g y ∂μ := by
        have h1 : ∀ z : F, ∫⁻ y in {y | (y, z) ∈ A}, g y ∂μ
            = ∫⁻ y, Set.indicator A (fun p : E × F => g p.1) (y, z) ∂μ := by
          intro z
          rw [show (fun y => Set.indicator A (fun p : E × F => g p.1) (y, z))
              = Set.indicator {y | (y, z) ∈ A} (fun y => g y) from rfl,
            lintegral_indicator (hAsecE z)]
        simp only [h1]
        rw [lintegral_lintegral_swap (μ := ν.restrict R) (ν := μ)
          (f := fun z y => Set.indicator A (fun p : E × F => g p.1) (y, z))
          (hW2.comp measurable_swap).aemeasurable]
        refine lintegral_congr fun y => ?_
        rw [show (fun z => Set.indicator A (fun p : E × F => g p.1) (y, z))
            = Set.indicator {z | (y, z) ∈ A} (fun _ => g y) from rfl,
          lintegral_indicator (hAsecF y), setLIntegral_const, hfdef, mul_comm]
    _ ≤ ∫⁻ y in Q, f y ∂μ := hE.lintegral_le hg hfmeas hfeven hflc
    _ = (μ.prod ν) (A ∩ (Q ×ˢ R)) := by
        rw [← Measure.restrict_apply hA, ← Measure.prod_restrict, Measure.prod_apply hA]
        rfl


theorem HasSliceBound.of_measurePreserving [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {μ : Measure E} {ν : Measure F}
    (e : E ≃ₗ[ℝ] F) (he : MeasurePreserving e μ ν) (hsymm : Measurable e.symm)
    {g : F → ℝ≥0∞} (hg : Measurable g) {Q : Set F} (hQ : MeasurableSet Q)
    (hb : HasSliceBound ν g Q) :
    HasSliceBound μ (fun x => g (e x)) (e ⁻¹' Q) := by
  intro A hA hAconv hAsymm
  have hBA : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
  have hBmeas : MeasurableSet (e.symm ⁻¹' A) := hsymm hA
  have hBconv : Convex ℝ (e.symm ⁻¹' A) := hAconv.linear_preimage (e.symm : F →ₗ[ℝ] E)
  have hBsymm : ∀ y ∈ e.symm ⁻¹' A, -y ∈ e.symm ⁻¹' A := by
    intro y hy
    have : e.symm (-y) = -(e.symm y) := map_neg _ _
    simpa [Set.mem_preimage, this] using hAsymm _ hy
  have h1 : ∫⁻ x in A, g (e x) ∂μ = ∫⁻ y in e.symm ⁻¹' A, g y ∂ν := by
    rw [← lintegral_indicator hBmeas, ← he.lintegral_comp (hg.indicator hBmeas),
      ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (show e x ∈ e.symm ⁻¹' A by simpa using hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show e x ∉ e.symm ⁻¹' A by simpa using hx)]
  have h2 : μ (A ∩ e ⁻¹' Q) = ν (e.symm ⁻¹' A ∩ Q) := by
    have hpre : A ∩ e ⁻¹' Q = e ⁻¹' (e.symm ⁻¹' A ∩ Q) := by rw [Set.preimage_inter, hBA]
    rw [hpre, he.measure_preimage (hBmeas.inter hQ).nullMeasurableSet]
  rw [h1, h2]
  exact hb _ hBmeas hBconv hBsymm

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/ProductOfBalls.lean
section




section

open MeasureTheory Measure Set ENNReal
open scoped Real


noncomputable def gaussPi {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ∑ i, (x i) ^ 2))

@[fun_prop]
theorem measurable_gaussPi {ι : Type*} [Fintype ι] : Measurable (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  unfold gaussPi; fun_prop

theorem gaussPi_le_one {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi x ≤ 1 := by
  rw [gaussPi, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  have h : (0 : ℝ) ≤ ∑ i, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.pi_pos]

theorem gaussPi_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : gaussPi (-x) = gaussPi x := by
  have h : ∑ i, ((-x) i) ^ 2 = ∑ i, (x i) ^ 2 := Finset.sum_congr rfl fun i _ => by simp
  rw [gaussPi, gaussPi, h]

theorem gaussPi_eq_gaussDensity {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    gaussPi x = gaussDensity (WithLp.toLp 2 x : EuclideanSpace ℝ ι) := by
  rw [gaussPi, gaussDensity_def, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp


theorem logConcave_gaussPi {ι : Type*} [Fintype ι] : LogConcave (gaussPi : (ι → ℝ) → ℝ≥0∞) := by
  intro a b ha hb hab x y
  have hkey : ∑ i, ((a • x + b • y) i) ^ 2 ≤ a * ∑ i, (x i) ^ 2 + b * ∑ i, (y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x i - y i), mul_nonneg ha.le hb.le]
  rw [gaussPi, gaussPi, gaussPi, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [Real.pi_pos]


noncomputable def ballRadius (n : ℕ) : ℝ := unitVolumeRadius (EuclideanSpace ℝ (Fin n))

theorem ballRadius_pos (n : ℕ) : 0 < ballRadius n := unitVolumeRadius_pos

theorem volume_ball_euclideanSpace_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    volume (Metric.ball (0 : EuclideanSpace ℝ α) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ β) 1) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hpre : f ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ β) 1)
      = Metric.ball (0 : EuclideanSpace ℝ α) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  rw [← hpre, f.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet]

theorem unitVolumeRadius_euclideanSpace (α : Type*) [Fintype α] :
    unitVolumeRadius (EuclideanSpace ℝ α) = ballRadius (Fintype.card α) := by
  rw [ballRadius, unitVolumeRadius, unitVolumeRadius,
    volume_ball_euclideanSpace_congr (Fintype.equivFin α)]
  simp


theorem hasSliceBound_ballPi (α : Type*) [Fintype α] :
    HasSliceBound (volume : Measure (α → ℝ)) gaussPi
      {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    measurable_gaussDensity measurableSet_closedBall
    (hasSliceBound_unitVolumeBall (E := EuclideanSpace ℝ α))
  have hdens : (fun x : α → ℝ =>
      gaussDensity ((WithLp.linearEquiv 2 ℝ (α → ℝ)).symm x)) = gaussPi :=
    _root_.funext fun x => (gaussPi_eq_gaussDensity x).symm
  have hset : (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ α) (unitVolumeRadius (EuclideanSpace ℝ α))
      = {y : α → ℝ | ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card α) ^ 2} := by
    ext y
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
      unitVolumeRadius_euclideanSpace,
      Real.sqrt_le_left (unitVolumeRadius_euclideanSpace α ▸
        (unitVolumeRadius_pos (E := EuclideanSpace ℝ α)).le)]
    simp
  rw [hdens, hset] at h
  exact h

theorem hasSliceBound_univ_of_le_one {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    {μ : Measure E} {g : E → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) {Q : Set E} (hQ : ∀ x, x ∈ Q) :
    HasSliceBound μ g Q := by
  intro A _ _ _
  calc ∫⁻ x in A, g x ∂μ ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => hg x
    _ = μ A := setLIntegral_one A
    _ = μ (A ∩ Q) := by rw [Set.inter_eq_self_of_subset_left fun x _ => hQ x]

theorem convex_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    Convex ℝ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  intro x hx y hy a b ha hb hab
  have hpt : ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (x (f j) - y (f j)), mul_nonneg ha hb]
  calc ∑ j : S, ((a • x + b • y) (f j)) ^ 2
      ≤ a * ∑ j : S, (x (f j)) ^ 2 + b * ∑ j : S, (y (f j)) ^ 2 := hpt
    _ ≤ a * c + b * c := by gcongr <;> [exact hx; exact hy]
    _ = c := by rw [← add_mul, hab, one_mul]

theorem measurableSet_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ) :
    MeasurableSet {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} :=
  measurableSet_le (by fun_prop) measurable_const

theorem neg_mem_setOf_sum_sq_le {ι S : Type*} [Fintype S] (f : S → ι) (c : ℝ)
    {x : ι → ℝ} (hx : x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c}) :
    -x ∈ {x : ι → ℝ | ∑ j : S, (x (f j)) ^ 2 ≤ c} := by
  have h : ∑ j : S, ((-x) (f j)) ^ 2 = ∑ j : S, (x (f j)) ^ 2 :=
    Finset.sum_congr rfl fun j _ => by simp
  change ∑ j : S, ((-x) (f j)) ^ 2 ≤ c
  rw [h]; exact hx


def prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (ι → ℝ) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBallPi_eq_iInter {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBallPi blk = ⋂ k : κ, {x : ι → ℝ | ∑ j : {j : ι // blk j = k}, (x (Subtype.val j)) ^ 2
      ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2} := by
  ext x; simp [prodBallPi]

theorem measurableSet_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact MeasurableSet.iInter fun k => measurableSet_setOf_sum_sq_le _ _

theorem convex_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Convex ℝ (prodBallPi blk) := by
  rw [prodBallPi_eq_iInter]
  exact convex_iInter fun k => convex_setOf_sum_sq_le _ _

theorem neg_mem_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ)
    {x : ι → ℝ} (hx : x ∈ prodBallPi blk) :
    -x ∈ prodBallPi blk := by
  rw [prodBallPi_eq_iInter] at hx ⊢
  simp only [Set.mem_iInter] at hx ⊢
  exact fun k => neg_mem_setOf_sum_sq_le _ _ (hx k)


theorem hasPrekopaLeindler_euclideanSpace' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ α)) := by
  let f : EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card α)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin α)
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)


theorem hasPrekopaLeindler_pi' (α : Type*) [Fintype α] :
    HasPrekopaLeindler (volume : Measure (α → ℝ)) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm
    (PiLp.volume_preserving_toLp α) (PiLp.volume_preserving_ofLp α).measurable
    (hasPrekopaLeindler_euclideanSpace' α)


theorem hasPrekopaLeindler_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasPrekopaLeindler (volume : Measure E) := by
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  exact HasPrekopaLeindler.of_measurePreserving f.toLinearEquiv f.measurePreserving
    f.symm.continuous.measurable (hasPrekopaLeindler_euclideanSpace _)

private theorem hasSliceBound_prodBallPi_aux.{u} {κ : Type*} [DecidableEq κ] [Countable κ]
    (n : ℕ) :
    ∀ (α : Type u) [Fintype α] (blk : α → κ),
      Fintype.card α ≤ n →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
  have hempty : ∀ (α : Type u) [Fintype α] (blk : α → κ), IsEmpty α →
      HasSliceBound (volume : Measure (α → ℝ)) gaussPi (prodBallPi blk) := by
    intro α _ blk hα
    refine hasSliceBound_univ_of_le_one gaussPi_le_one fun x k => ?_
    have h : (Finset.univ : Finset {j : α // blk j = k}) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j _ => hα.elim j.1
    change ∑ j : {j : α // blk j = k}, (x j) ^ 2 ≤ _
    rw [h, Finset.sum_empty]
    exact sq_nonneg _
  induction n with
  | zero =>
    intro α _ blk hcard
    exact hempty α blk (Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hcard))
  | succ n ih =>
    intro α _ blk hcard
    rcases isEmpty_or_nonempty α with hα | hα
    · exact hempty α blk hα
    obtain ⟨j₀⟩ := hα
    have hcards : 0 < Fintype.card {j : α // blk j = blk j₀} :=
      Fintype.card_pos_iff.mpr ⟨⟨j₀, rfl⟩⟩
    have hcardt : Fintype.card {j : α // ¬ (blk j = blk j₀)} ≤ n := by
      have h := Fintype.card_subtype_compl (fun j : α => blk j = blk j₀)
      omega
    let L : (α → ℝ) ≃ₗ[ℝ]
        (({j : α // blk j = blk j₀} → ℝ) × ({j : α // ¬ (blk j = blk j₀)} → ℝ)) :=
      { Equiv.piEquivPiSubtypeProd (fun j : α => blk j = blk j₀) (fun _ => ℝ) with
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let blkt : {j : α // ¬ (blk j = blk j₀)} → κ := fun j => blk j.val
    have hMP : MeasurePreserving L (volume : Measure (α → ℝ))
        (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
          × (({j : α // ¬ (blk j = blk j₀)}) → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact measurePreserving_piEquivPiSubtypeProd (fun _ : α => (volume : Measure ℝ))
        (fun j : α => blk j = blk j₀)
    have hsymm : Measurable L.symm :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ)
        (fun j : α => blk j = blk j₀)).symm.measurable
    have hprod : HasSliceBound (volume : Measure ((({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ)))
        (fun q => gaussPi q.1 * gaussPi q.2)
        ({y : {j : α // blk j = blk j₀} → ℝ |
            ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
          ×ˢ prodBallPi blkt) := by
      rw [Measure.volume_eq_prod]
      exact HasSliceBound.prod measurable_gaussPi gaussPi_neg logConcave_gaussPi
        measurable_gaussPi (measurableSet_prodBallPi blkt) (convex_prodBallPi blkt)
        (fun _ hz => neg_mem_prodBallPi blkt hz)
        (hasPrekopaLeindler_pi' _) (hasPrekopaLeindler_pi' _)
        (hasSliceBound_ballPi _) (ih _ blkt hcardt)
    have hdens : (fun x : α → ℝ => gaussPi (L x).1 * gaussPi (L x).2) = gaussPi := by
      funext x
      have h1 : ∑ j : {j : α // blk j = blk j₀}, ((L x).1 j) ^ 2
          = ∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2 := rfl
      have h2 : ∑ j : {j : α // ¬ (blk j = blk j₀)}, ((L x).2 j) ^ 2
          = ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 := rfl
      have hsum : ∑ i, (x i) ^ 2
          = (∑ j : {j : α // blk j = blk j₀}, (x j.val) ^ 2)
            + ∑ j : {j : α // ¬ (blk j = blk j₀)}, (x j.val) ^ 2 :=
        (Fintype.sum_subtype_add_sum_subtype _ _).symm
      rw [gaussPi, gaussPi, gaussPi, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        h1, h2, hsum]
      congr 2
      ring
    have hiff : ∀ (x : α → ℝ) (k : κ), k ≠ blk j₀ →
        ((∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}, (x j.1.1) ^ 2
            ≤ ballRadius (Fintype.card {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k}) ^ 2)
          ↔ (∑ j : {j : α // blk j = k}, (x j.1) ^ 2
            ≤ ballRadius (Fintype.card {j : α // blk j = k}) ^ 2)) := by
      intro x k hk
      let e : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = k} ≃ {j : α // blk j = k} :=
        { toFun := fun j => ⟨j.1.1, j.2⟩
          invFun := fun j => ⟨⟨j.1, fun hcon => hk (by rw [← j.2, hcon])⟩, j.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.sum_equiv e (fun j => (x j.1.1) ^ 2) (fun j => (x j.1) ^ 2)
        (fun _ => rfl), Fintype.card_congr e]
    have hset : (L : (α → ℝ) → _) ⁻¹' ({y : {j : α // blk j = blk j₀} → ℝ |
          ∑ j, (y j) ^ 2 ≤ ballRadius (Fintype.card {j : α // blk j = blk j₀}) ^ 2}
        ×ˢ prodBallPi blkt) = prodBallPi blk := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ k
        by_cases hk : k = blk j₀
        · subst hk; exact h1
        · exact (hiff x k hk).mp (h2 k)
      · intro h
        exact ⟨h (blk j₀), fun k => by
          by_cases hk : k = blk j₀
          · subst hk
            have hz : (Finset.univ :
                Finset {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀}) = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun j _ => j.1.2 j.2
            change ∑ j : {j : {j : α // ¬ (blk j = blk j₀)} // blkt j = blk j₀},
              ((L x).2 j) ^ 2 ≤ _
            rw [hz, Finset.sum_empty]
            exact sq_nonneg _
          · exact (hiff x k hk).mpr (h k)⟩
    have hmeasg : Measurable (fun q : (({j : α // blk j = blk j₀}) → ℝ)
        × (({j : α // ¬ (blk j = blk j₀)}) → ℝ) => gaussPi q.1 * gaussPi q.2) :=
      (measurable_gaussPi.comp measurable_fst).mul (measurable_gaussPi.comp measurable_snd)
    have hfin := HasSliceBound.of_measurePreserving L hMP hsymm hmeasg
      ((measurableSet_setOf_sum_sq_le (fun j : {j : α // blk j = blk j₀} => j) _).prod
        (measurableSet_prodBallPi blkt)) hprod
    rw [hdens, hset] at hfin
    exact hfin


theorem hasSliceBound_prodBallPi {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (ι → ℝ)) gaussPi (prodBallPi blk) :=
  hasSliceBound_prodBallPi_aux (Fintype.card ι) ι blk le_rfl


def prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    Set (EuclideanSpace ℝ ι) :=
  {x | ∀ k : κ, ∑ j : {j : ι // blk j = k}, (x j) ^ 2
    ≤ ballRadius (Fintype.card {j : ι // blk j = k}) ^ 2}

theorem prodBall_eq_preimage {ι κ : Type*} [Fintype ι] [DecidableEq κ] (blk : ι → κ) :
    prodBall blk = (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk := rfl

theorem measurableSet_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) : MeasurableSet (prodBall blk) := by
  rw [prodBall_eq_preimage]
  exact (PiLp.volume_preserving_ofLp ι).measurable (measurableSet_prodBallPi blk)






theorem hasSliceBound_prodBall {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) :
    HasSliceBound (volume : Measure (EuclideanSpace ℝ ι)) gaussDensity (prodBall blk) := by
  have h := HasSliceBound.of_measurePreserving (WithLp.linearEquiv 2 ℝ (ι → ℝ))
    (PiLp.volume_preserving_ofLp ι) (PiLp.volume_preserving_toLp ι).measurable
    measurable_gaussPi (measurableSet_prodBallPi blk) (hasSliceBound_prodBallPi blk)
  have hdens : (fun x : EuclideanSpace ℝ ι =>
      gaussPi ((WithLp.linearEquiv 2 ℝ (ι → ℝ)) x)) = gaussDensity := by
    funext x
    rw [gaussPi_eq_gaussDensity]
    rfl
  have hset : (WithLp.linearEquiv 2 ℝ (ι → ℝ)) ⁻¹' prodBallPi blk = prodBall blk := rfl
  rw [hdens, hset] at h
  exact h

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/CubeSlicing.lean
section




section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

section OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


noncomputable def Submodule.prodOrthogonalEquiv (V : Submodule ℝ E) :
    E ≃ₗ[ℝ] (V × (Vᗮ : Submodule ℝ E)) :=
  V.orthogonalDecomposition.toLinearEquiv ≪≫ₗ WithLp.linearEquiv 2 ℝ (V × (Vᗮ : Submodule ℝ E))

theorem Submodule.prodOrthogonalEquiv_symm_apply (V : Submodule ℝ E)
    (q : V × (Vᗮ : Submodule ℝ E)) : V.prodOrthogonalEquiv.symm q = (q.1 : E) + (q.2 : E) := by
  simp [Submodule.prodOrthogonalEquiv]

theorem Submodule.norm_prodOrthogonalEquiv_symm (V : Submodule ℝ E)
    (q : V × (Vᗮ : Submodule ℝ E)) :
    ‖V.prodOrthogonalEquiv.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  have h : V.prodOrthogonalEquiv.symm q = V.orthogonalDecomposition.symm (WithLp.toLp 2 q) := rfl
  rw [h, V.orthogonalDecomposition.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

variable [MeasurableSpace E] [BorelSpace E]

theorem Submodule.measurePreserving_prodOrthogonalEquiv (V : Submodule ℝ E) :
    MeasurePreserving V.prodOrthogonalEquiv (volume : Measure E)
      ((volume : Measure V).prod (volume : Measure (Vᗮ : Submodule ℝ E))) := by
  have h1 : MeasurePreserving V.orthogonalDecomposition (volume : Measure E) volume :=
    LinearIsometryEquiv.measurePreserving _
  have h2 := WithLp.volume_preserving_ofLp (V : Type _) ((Vᗮ : Submodule ℝ E) : Type _)
  rw [← Measure.volume_eq_prod]
  exact h2.comp h1

end OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]


theorem LogConcave.le_apply_zero {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → ℝ≥0∞}
    (hf : LogConcave f) (hfe : ∀ x, f (-x) = f x) (x : F) : f x ≤ f 0 := by
  have h := hf (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) x (-x)
  rw [hfe x, show (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 by module] at h
  calc f x = f x ^ ((1:ℝ)/2) * f x ^ ((1:ℝ)/2) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ f 0 := h


theorem one_le_volume_subtype_mem
    {Q : Set E} (hQm : MeasurableSet Q) (hQc : Convex ℝ Q) (hQs : ∀ x ∈ Q, -x ∈ Q)
    (hQ : HasSliceBound (volume : Measure E) gaussDensity Q) (V : Submodule ℝ E) :
    1 ≤ volume {y : V | (y : E) ∈ Q} := by
  have hψmeas : Measurable V.prodOrthogonalEquiv :=
    V.measurePreserving_prodOrthogonalEquiv.measurable
  have hψsymm : Measurable V.prodOrthogonalEquiv.symm :=
    (LinearMap.continuous_of_finiteDimensional
      (V.prodOrthogonalEquiv.symm : (V × (Vᗮ : Submodule ℝ E)) →ₗ[ℝ] E)).measurable
  let ψm : E ≃ᵐ (V × (Vᗮ : Submodule ℝ E)) :=
    ⟨V.prodOrthogonalEquiv.toEquiv, hψmeas, hψsymm⟩
  have hMPsymm : MeasurePreserving V.prodOrthogonalEquiv.symm
      ((volume : Measure V).prod (volume : Measure (Vᗮ : Submodule ℝ E))) (volume : Measure E) :=
    (V.measurePreserving_prodOrthogonalEquiv).symm ψm
  have hQ' := HasSliceBound.of_measurePreserving V.prodOrthogonalEquiv.symm hMPsymm hψmeas
    measurable_gaussDensity hQm hQ
  set W := (Vᗮ : Submodule ℝ E)
  set QQ : Set (V × W) := V.prodOrthogonalEquiv.symm ⁻¹' Q with hQQdef
  have hQQm : MeasurableSet QQ := hψsymm hQm
  have hQQc : Convex ℝ QQ :=
    hQc.linear_preimage (V.prodOrthogonalEquiv.symm : (V × W) →ₗ[ℝ] E)
  have hQQs : ∀ q ∈ QQ, -q ∈ QQ := by
    intro q hq
    have hneg : V.prodOrthogonalEquiv.symm (-q) = -(V.prodOrthogonalEquiv.symm q) := map_neg _ _
    simpa [hQQdef, Set.mem_preimage, hneg] using hQs _ hq
  -- the marginal of `QQ` in the `V` direction
  set f : W → ℝ≥0∞ := fun z => (volume : Measure V) {y : V | (y, z) ∈ QQ} with hfdef
  have hfmeas : Measurable f := measurable_measure_prodMk_right hQQm
  have hsecm : ∀ z : W, MeasurableSet {y : V | (y, z) ∈ QQ} :=
    fun z => hQQm.preimage (by fun_prop)
  have hfeven : ∀ z, f (-z) = f z := by
    intro z
    have hset : {y : V | (y, -z) ∈ QQ} = -{y : V | (y, z) ∈ QQ} := by
      ext y
      simp only [Set.mem_neg, Set.mem_ofPred_eq]
      exact ⟨fun hy => by simpa using hQQs _ hy, fun hy => by simpa using hQQs _ hy⟩
    rw [hfdef]
    simp only
    rw [hset, measure_neg]
  have hflc : LogConcave f := by
    have hswapc : Convex ℝ {q : W × V | (q.2, q.1) ∈ QQ} :=
      fun _ h1 _ h2 _ _ ha hb hab => hQQc h1 h2 ha hb hab
    have heq : (fun z => ∫⁻ y in (Set.univ : Set V),
        Set.indicator {q : W × V | (q.2, q.1) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) (z, y)
        ∂(volume : Measure V)) = f := by
      funext z
      rw [show (fun y : V =>
          Set.indicator {q : W × V | (q.2, q.1) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) (z, y))
          = Set.indicator {y : V | (y, z) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hsecm z), setLIntegral_one, hfdef]
      simp
    exact heq ▸ LogConcave.setLIntegral_prod_right hasPrekopaLeindler_innerProductSpace
      (measurable_one.indicator (hQQm.preimage (by fun_prop))) (logConcave_indicator hswapc 1)
      MeasurableSet.univ convex_univ
  have hfle : ∀ z, f z ≤ f 0 := fun z => hflc.le_apply_zero hfeven z
  have hf0 : f 0 = volume {y : V | (y : E) ∈ Q} := by
    rw [hfdef]
    simp only
    congr 1
    ext y
    simp [hQQdef, Set.mem_preimage, Submodule.prodOrthogonalEquiv_symm_apply]
  have hdens : ∀ q : V × W, gaussDensity (V.prodOrthogonalEquiv.symm q)
      = gaussDensity q.1 * gaussDensity q.2 := by
    intro q
    rw [gaussDensity_def, gaussDensity_def, gaussDensity_def,
      V.norm_prodOrthogonalEquiv_symm q, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have key : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (Real.exp (-π * ε ^ 2)) ≤ f 0 := by
    intro ε hε
    have hSm : MeasurableSet (Metric.closedBall (0 : W) ε) := measurableSet_closedBall
    have hApp := hQ' (Set.univ ×ˢ Metric.closedBall (0 : W) ε)
      (MeasurableSet.univ.prod hSm)
      (convex_univ.prod (convex_closedBall _ _))
      (fun q hq => ⟨Set.mem_univ _, by
        have hn : ‖-q.2‖ ≤ ε := by
          rw [norm_neg]; simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
        simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩)
    have hlhs : ∫⁻ q in Set.univ ×ˢ Metric.closedBall (0 : W) ε,
        gaussDensity (V.prodOrthogonalEquiv.symm q)
        ∂((volume : Measure V).prod (volume : Measure W))
        = (∫⁻ y : V, gaussDensity y) * ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_congr hdens]
      exact lintegral_prod_mul measurable_gaussDensity.aemeasurable
        measurable_gaussDensity.aemeasurable
    have hlow : ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
        ≤ ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hSm fun z hz => ?_
      rw [gaussDensity_def]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hznorm : ‖z‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq : ‖z‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [Real.pi_pos]
    have hrhs : ((volume : Measure V).prod (volume : Measure W))
        ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ)
        ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := by
      rw [Measure.prod_apply_symm ((MeasurableSet.univ.prod hSm).inter hQQm)]
      calc ∫⁻ z : W, (volume : Measure V)
              ((fun y => (y, z)) ⁻¹' ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ))
          ≤ ∫⁻ z : W, Set.indicator (Metric.closedBall (0 : W) ε) (fun _ => f 0) z := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ Metric.closedBall (0 : W) ε
            · rw [Set.indicator_of_mem hz]
              refine le_trans (le_of_eq ?_) (hfle z)
              rw [hfdef]
              congr 1
              ext y; simp [hz]
            · rw [Set.indicator_of_notMem hz,
                show ((fun y => (y, z)) ⁻¹'
                    ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ)) = ∅ by ext y; simp [hz]]
              simp
        _ = f 0 * volume (Metric.closedBall (0 : W) ε) := by
            rw [lintegral_indicator hSm, setLIntegral_const]
    have hvpos : volume (Metric.closedBall (0 : W) ε) ≠ 0 :=
      (Metric.measure_closedBall_pos volume 0 hε).ne'
    have hvtop : volume (Metric.closedBall (0 : W) ε) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hcomb : ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
        ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := by
      calc ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
          ≤ ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := hlow
        _ = (∫⁻ y : V, gaussDensity y) * ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
              rw [lintegral_gaussDensity_eq_one, one_mul]
        _ = ∫⁻ q in Set.univ ×ˢ Metric.closedBall (0 : W) ε,
              gaussDensity (V.prodOrthogonalEquiv.symm q)
              ∂((volume : Measure V).prod (volume : Measure W)) := hlhs.symm
        _ ≤ ((volume : Measure V).prod (volume : Measure W))
              ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ) := hApp
        _ ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := hrhs
    have hcomb' : volume (Metric.closedBall (0 : W) ε) * ENNReal.ofReal (Real.exp (-π * ε ^ 2))
        ≤ volume (Metric.closedBall (0 : W) ε) * f 0 := by
      rw [mul_comm, mul_comm (volume (Metric.closedBall (0 : W) ε)) (f 0)]; exact hcomb
    exact (ENNReal.mul_le_mul_iff_right hvpos hvtop).mp hcomb'
  rw [← hf0]
  have hcont : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-π * ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-π * ε ^ 2)))
        (nhds 0) (nhds (ENNReal.ofReal (Real.exp (-π * (0 : ℝ) ^ 2)))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

section Milestones


noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal



theorem ballRadius_eq (n : ℕ) : ballRadius n = unitBallVolume n ^ (-(1 / (n : ℝ))) := by
  rw [ballRadius, unitVolumeRadius, finrank_euclideanSpace_fin, unitBallVolume]



theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_one, ofReal_one, one_mul, pow_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    ENNReal.toReal_ofReal (by positivity), div_eq_iff (by positivity)]
  have h : Real.sqrt π ≠ 0 := by positivity
  field_simp

theorem ballRadius_one : ballRadius 1 = 1 / 2 := by
  rw [ballRadius_eq, unitBallVolume_one, Nat.cast_one, div_one, Real.rpow_neg_one]
  norm_num

theorem unitBallVolume_two : unitBallVolume 2 = π := by
  rw [unitBallVolume, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

theorem ballRadius_two : ballRadius 2 = 1 / Real.sqrt π := by
  rw [ballRadius_eq, unitBallVolume_two, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, one_div]

theorem sq_le_sq_iff_abs_le {a c : ℝ} (hc : 0 ≤ c) : a ^ 2 ≤ c ^ 2 ↔ |a| ≤ c := by
  rw [sq_le_sq, abs_of_nonneg hc]













end Milestones

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/CauchyBinet.lean
section




section

namespace exteriorPower

open Matrix Module



section Dual

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]


theorem _root_.Pi.basisFun_toDual_apply (x y : ι → R) :
    (Pi.basisFun R ι).toDual x y = x ⬝ᵥ y := by
  conv_lhs => rw [← (Pi.basisFun R ι).sum_repr y]
  rw [map_sum]
  simp only [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end Dual

section Basis

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] [LinearOrder ι]


private lemma pairingDual_map_toDual_basis (k : ℕ) (s : Set.powersetCard ι k)
    (y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k
        (map k (Pi.basisFun R ι).toDual ((Pi.basisFun R ι).exteriorPower k s)) y
      = ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  rw [basis_apply, map_apply_ιMulti_family,
    show (Pi.basisFun R ι).toDual ∘ (Pi.basisFun R ι) = (Pi.basisFun R ι).coord from
      _root_.funext fun i ↦ Basis.coe_toDual_self _ i, basis_repr_apply]
  rfl

end Basis

section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}


private lemma pairingDual_map_toDual (k : ℕ) (x y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k (map k (Pi.basisFun R ι).toDual x) y
      = ∑ s : Set.powersetCard ι k, ((Pi.basisFun R ι).exteriorPower k).repr x s *
          ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  conv_lhs => rw [← ((Pi.basisFun R ι).exteriorPower k).sum_repr x]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, pairingDual_map_toDual_basis, smul_eq_mul]


theorem sum_plucker_mul_plucker (k : ℕ) (v w : Fin k → (ι → R)) :
    ∑ s : Set.powersetCard ι k, plucker k v s * plucker k w s
      = (Matrix.of fun i j ↦ v i ⬝ᵥ w j).det := by
  have h := pairingDual_map_toDual k (ιMulti R k v) (ιMulti R k w)
  rw [map_apply_ιMulti, pairingDual_ιMulti_ιMulti] at h
  simp only [plucker, Basis.equivFun_apply]
  rw [← h]
  simp only [Function.comp_apply, Pi.basisFun_toDual_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ v i ⬝ᵥ w j)]
  rfl


theorem plucker_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) : plucker k (fun i ↦ f ∘ v i) s = f (plucker k v s) := by
  rw [plucker_apply, plucker_apply, RingHom.map_det]
  rfl

end CauchyBinet

end exteriorPower

namespace Matrix

open _root_.Module exteriorPower



section CauchyBinet

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


theorem plucker_row_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) : plucker m (A.map f).row s = f (plucker m A.row s) :=
  plucker_map f m A.row s


theorem det_mul_transpose_eq_sum_plucker (A B : Matrix (Fin m) ι R) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.row s :=
  (sum_plucker_mul_plucker m A.row B.row).symm







end CauchyBinet



section Gram

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


theorem det_mul_transpose_self_eq_sum_sq (A : Matrix (Fin m) ι R) :
    (A * Aᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s ^ 2 := by
  rw [det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ (sq _).symm

variable {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]


theorem det_mul_transpose_self_nonneg (A : Matrix (Fin m) ι S) : 0 ≤ (A * Aᵀ).det := by
  rw [det_mul_transpose_self_eq_sum_sq]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]







end Gram



section Star

variable {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


theorem det_mul_conjTranspose_self_eq_sum (A : Matrix (Fin m) ι R) :
    (A * Aᴴ).det =
      ∑ s : Set.powersetCard ι m, plucker m A.row s * star (plucker m A.row s) := by
  rw [show Aᴴ = (A.map (starRingEnd R))ᵀ from rfl, det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_map]; rfl

variable {K : Type*} [RCLike K]


theorem det_mul_conjTranspose_self_eq_sum_sq_norm (A : Matrix (Fin m) ι K) :
    (A * Aᴴ).det = ((∑ s : Set.powersetCard ι m, ‖plucker m A.row s‖ ^ 2 : ℝ) : K) := by
  rw [det_mul_conjTranspose_self_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun s _ ↦ RCLike.mul_conj _

end Star

end Matrix

namespace NumberField.InfinitePlace

open Matrix exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}



end NumberField.InfinitePlace













end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/NormProd.lean
section




section

open _root_.Module Matrix


theorem Algebra.norm_prod {R : Type*} [CommRing R] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B]
    [Module.Finite R B] (x : A × B) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : (LinearMap.mul R (A × B)) x
      = LinearMap.prodMap (LinearMap.mul R A x.1) (LinearMap.mul R B x.2) :=
    LinearMap.ext fun _ ↦ rfl
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, show
    (Algebra.lmul R (A × B)) x = (LinearMap.mul R (A × B)) x from rfl, h, LinearMap.det_prodMap]
  rfl


theorem Algebra.norm_pi {R : Type*} [CommRing R] {η : Type*} [Fintype η]
    {A : Type*} [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    (x : η → A) : Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  set b := Module.Free.chooseBasis R A with hb
  set B := Pi.basis (fun _ : η ↦ b) with hB
  set e : ((_ : η) × Module.Free.ChooseBasisIndex R A) ≃
      (Module.Free.ChooseBasisIndex R A × η) :=
    (Equiv.sigmaEquivProd η _).trans (Equiv.prodComm η _) with he
  have key : Algebra.leftMulMatrix B x
      = (Matrix.blockDiagonal (fun i ↦ Algebra.leftMulMatrix b (x i))).submatrix e e := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Algebra.leftMulMatrix_apply, Algebra.toMatrix_lmul' B x]
    simp only [Matrix.submatrix_apply, he, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    rw [hB, Pi.basis_apply, Pi.basis_repr]
    by_cases h : i = j
    · subst h
      simp only [Pi.mul_apply, Pi.single_eq_same, Algebra.leftMulMatrix_apply,
        Algebra.toMatrix_lmul', ite_true]
    · simp [h]
  rw [Algebra.norm_eq_matrix_det B, key, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ ↦ (Algebra.norm_eq_matrix_det b (x i)).symm

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/MixedLattice.lean
section




section

noncomputable section

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory Matrix NumberField.InfinitePlace
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

def mixedTrace : mixedSpace K →ₗ[ℝ] ℝ where
  toFun z := (∑ w, z.1 w) + ∑ w, (z.2 w).re
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
      mul_add, Finset.mul_sum]

variable {K}

omit [NumberField K] in
@[simp] theorem star_fst (z : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (star z).1 w = z.1 w := rfl

omit [NumberField K] in
@[simp] theorem star_snd (z : mixedSpace K) (w : {w : InfinitePlace K // IsComplex w}) :
    (star z).2 w = conj (z.2 w) := rfl

open scoped Classical in

theorem inner_euclidean (a b : euclidean.mixedSpace K) :
    inner ℝ a b = mixedTrace K (star (euclidean.toMixed K a) * (euclidean.toMixed K b)) := by
  rw [show (inner ℝ a b : ℝ) = inner ℝ a.ofLp.1 b.ofLp.1 + inner ℝ a.ofLp.2 b.ofLp.2 from rfl,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
    Pi.mul_apply, star_fst, star_snd, RCLike.inner_apply, Complex.inner, conj_trivial]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl

variable (K)

open scoped Classical in

abbrev mixedPi (ι : Type*) := PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)

open scoped Classical in

def toMixedPi (ι : Type*) : (ι → mixedSpace K) ≃ₗ[ℝ] mixedPi K ι :=
  (LinearEquiv.piCongrRight fun _ ↦ (euclidean.toMixed K).symm.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm

open scoped Classical in

instance instBorelSpaceMixedPi (ι : Type*) [Finite ι] : BorelSpace (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

open scoped Classical in

instance instFiniteDimensionalMixedPi (ι : Type*) [Finite ι] :
    FiniteDimensional ℝ (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

variable {K}

open scoped Classical in
@[simp] theorem toMixedPi_apply {ι : Type*} (u : ι → mixedSpace K) :
    toMixedPi K ι u = (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm
      (fun l ↦ (euclidean.toMixed K).symm (u l)) := rfl

open scoped Classical in

theorem inner_toMixedPi {ι : Type*} [Fintype ι] (u v : ι → mixedSpace K) :
    inner ℝ (toMixedPi K ι u) (toMixedPi K ι v) = ∑ l, mixedTrace K (star (u l) * v l) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_euclidean]
  congr 1

section Matrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [NumberField K] [DecidableEq κ] in

theorem sum_star_mulVec (Y : Matrix κ ι (mixedSpace K)) (u v : κ → mixedSpace K) :
    ∑ l, star ((Yᵀ *ᵥ u) l) * ((Yᵀ *ᵥ v) l) = ∑ j, star ((((Y * Yᴴ)ᵀ) *ᵥ u) j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun l _ ↦ by ring

open scoped Classical in

def mixedPiMap (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K ι :=
  (toMixedPi K ι).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' Yᵀ)) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in

def mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K κ :=
  (toMixedPi K κ).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' ((Y * Yᴴ)ᵀ))) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in

theorem inner_mixedPiMap (Y : Matrix κ ι (mixedSpace K)) (x y : mixedPi K κ) :
    inner ℝ (mixedPiMap Y x) (mixedPiMap Y y) = inner ℝ (mixedPiEnd Y x) y := by
  set u := (toMixedPi K κ).symm x with hu
  set v := (toMixedPi K κ).symm y with hv
  have hx : x = toMixedPi K κ u := by rw [hu]; simp
  have hy : y = toMixedPi K κ v := by rw [hv]; simp
  rw [mixedPiMap, mixedPiEnd]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply, ← hu, ← hv]
  rw [inner_toMixedPi, hy, inner_toMixedPi, ← map_sum, ← map_sum, sum_star_mulVec]

open scoped Classical in

theorem det_mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) :
    LinearMap.det (mixedPiEnd Y) = Algebra.norm ℝ (Y * Yᴴ).det := by
  rw [mixedPiEnd, LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    Matrix.det_transpose]

end Matrices

section Archimedean

open exteriorPower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in

theorem norm_mixedSpace (z : mixedSpace K) :
    Algebra.norm ℝ z = (∏ w, z.1 w) * ∏ w, Complex.normSq (z.2 w) := by
  rw [Algebra.norm_prod, Algebra.norm_pi, Algebra.norm_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h := Algebra.norm_algebraMap (R := ℝ) (S := ℝ) (z.1 w)
    rwa [Module.finrank_self, pow_one, Algebra.algebraMap_self_apply] at h
  · exact Finset.prod_congr rfl fun w _ ↦ Algebra.norm_complex_apply _

open scoped Classical in

theorem norm_det_gram (Y : Matrix (Fin m) ι K) :
    Algebra.norm ℝ ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det
      = ∏ w : InfinitePlace K,
        (∑ s : Set.powersetCard ι m, w (plucker m Y.row s) ^ 2) ^ w.mult := by
  classical
  set p : Set.powersetCard ι m → K := plucker m Y.row with hp
  set z : mixedSpace K := ∑ s, (mixedEmbedding K (p s)) * star (mixedEmbedding K (p s)) with hz
  have hdet : ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det = z := by
    rw [Matrix.det_mul_conjTranspose_self_eq_sum, hz]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.plucker_row_map]
  have h1 : ∀ w : {w : InfinitePlace K // IsReal w},
      z.1 w = ∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 := by
    intro w
    rw [hz]
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_mul, Pi.mul_apply, star_fst]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).1 ⟨w.1, w.2⟩‖ := by
      rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
    rw [hw, Real.norm_eq_abs, sq_abs, sq]
  have h2 : ∀ w : {w : InfinitePlace K // IsComplex w},
      Complex.normSq (z.2 w) = (∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2) ^ 2 := by
    intro w
    have hzw : z.2 w = ((∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 : ℝ) : ℂ) := by
      rw [hz]
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply, star_snd]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).2 ⟨w.1, w.2⟩‖ := by
        rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
      rw [hw, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hzw, Complex.normSq_ofReal, sq]
  rw [hdet, norm_mixedSpace, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h1 w, InfinitePlace.mult_isReal, pow_one]
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h2 w, InfinitePlace.mult_isComplex]

end Archimedean

end NumberField.mixedEmbedding

end

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/PseudoBasis.lean
section




section

open FractionalIdeal Module
open scoped nonZeroDivisors

variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] {ι : Type*}


theorem FractionalIdeal.exists_dual_finset (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) :
    ∃ (s : Finset K) (a b : K → K), (∀ x ∈ s, a x ∈ I) ∧ (∀ x ∈ s, b x ∈ I⁻¹) ∧
      ∑ x ∈ s, a x * b x = 1 := by
  classical
  have h1 : (1 : K) ∈ (I * I⁻¹ : FractionalIdeal A⁰ K) := by
    rw [mul_inv_cancel₀ hI]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul,
    Submodule.mul_eq_span_mul_set, Submodule.mem_span_set] at h1
  obtain ⟨c, hc, hsum⟩ := h1
  have hmem : ∀ x ∈ c.support, ∃ p q : K, p ∈ I ∧ q ∈ I⁻¹ ∧ p * q = x := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_mul.1 (hc hx)
    exact ⟨p, q, hp, hq, hpq⟩
  choose! p q hp hq hpq using hmem
  refine ⟨c.support, fun x ↦ c x • p x, q, fun x hx ↦ ?_, fun x hx ↦ hq x hx, ?_⟩
  · exact (I : Submodule A K).smul_mem _ (hp x hx)
  · rw [← hsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [smul_mul_assoc, hpq x hx]


private theorem exists_split (M : Submodule A (ι → K)) (hM : M.FG)
    (f : (ι → K) →ₗ[K] K) (hf : ∃ m ∈ M, f m ≠ 0) :
    ∃ (y : ι → K) (𝔞 : FractionalIdeal A⁰ K), 𝔞 ≠ 0 ∧ f y = 1 ∧
      (∀ c ∈ 𝔞, c • y ∈ M) ∧ (∀ x ∈ M, f x ∈ 𝔞) := by
  classical
  set I₀ : Submodule A K := Submodule.map (f.restrictScalars A) M with hI₀
  have hI₀fg : I₀.FG := hM.map _
  set 𝔞 : FractionalIdeal A⁰ K := ⟨I₀, isFractional_of_fg hI₀fg⟩ with h𝔞
  have hmem𝔞 : ∀ z : K, z ∈ 𝔞 ↔ z ∈ I₀ := fun _ ↦ Iff.rfl
  have h𝔞ne : 𝔞 ≠ 0 := by
    obtain ⟨m, hm, hfm⟩ := hf
    intro h
    apply hfm
    have : f m ∈ 𝔞 := (hmem𝔞 _).2 ⟨m, hm, rfl⟩
    rw [h] at this
    simpa using this
  obtain ⟨s, a, b, ha, hb, hab⟩ := FractionalIdeal.exists_dual_finset 𝔞 h𝔞ne
  have hpre : ∀ x ∈ s, ∃ m ∈ M, f m = a x := fun x hx ↦ ha x hx
  choose! m hmM hfm using hpre
  refine ⟨∑ x ∈ s, b x • m x, 𝔞, h𝔞ne, ?_, ?_, fun x hx ↦ (hmem𝔞 _).2 ⟨x, hx, rfl⟩⟩
  · rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [← hab]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hfm x hx, mul_comm]
  · intro c hc
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    have hone : c * b x ∈ (1 : FractionalIdeal A⁰ K) := by
      rw [← mul_inv_cancel₀ h𝔞ne]
      exact FractionalIdeal.mul_mem_mul hc (hb x hx)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 hone
    rw [smul_smul, ← hr, algebraMap_smul]
    exact Submodule.smul_mem _ _ (hmM x hx)

omit [IsDedekindDomain A] in

theorem Submodule.exists_smul_mem_of_mem_span (M : Submodule A (ι → K)) {v : ι → K}
    (hv : v ∈ Submodule.span K (M : Set (ι → K))) : ∃ d : A⁰, (d : A) • v ∈ M := by
  classical
  set S : Submodule K (ι → K) :=
    { carrier := {w | ∃ d : A⁰, (d : A) • w ∈ M}
      add_mem' := by
        rintro x y ⟨d, hd⟩ ⟨e, he⟩
        refine ⟨d * e, ?_⟩
        have : ((d * e : A⁰) : A) • (x + y)
            = (e : A) • ((d : A) • x) + (d : A) • ((e : A) • y) := by
          simp [smul_add, smul_smul, mul_comm]
        rw [this]
        exact M.add_mem (M.smul_mem _ hd) (M.smul_mem _ he)
      zero_mem' := ⟨1, by simp⟩
      smul_mem' := by
        rintro c x ⟨d, hd⟩
        obtain ⟨⟨r, q⟩, hrq⟩ := IsLocalization.surj (M := A⁰) (S := K) c
        refine ⟨q * d, ?_⟩
        have hc : c * (algebraMap A K (q : A)) = algebraMap A K r := hrq
        have : ((q * d : A⁰) : A) • (c • x) = r • ((d : A) • x) := by
          funext l
          rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply]
          simp only [Submonoid.coe_mul, smul_eq_mul, Algebra.smul_def, map_mul]
          rw [← hc]; ring
        rw [this]
        exact M.smul_mem _ hd } with hS
  have hMS : (M : Set (ι → K)) ⊆ (S : Set (ι → K)) := fun x hx ↦ ⟨1, by simpa using hx⟩
  exact (Submodule.span_le.2 hMS) hv


theorem Submodule.exists_pseudoBasis [Finite ι] : ∀ (k : ℕ) (M : Submodule A (ι → K)), M.FG →
    finrank K (Submodule.span K (M : Set (ι → K))) = k →
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro k
  induction k with
  | zero =>
    intro M hM hk
    have hbot : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.finrank_eq_zero.1 hk
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0, fun x ↦ ?_⟩
    constructor
    · intro hx
      refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      have hx' : x ∈ Submodule.span K (M : Set (ι → K)) := Submodule.subset_span hx
      rw [hbot, Submodule.mem_bot] at hx'
      simp [hx']
    · rintro ⟨c, -, rfl⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact M.zero_mem
  | succ k ih =>
    intro M hM hk
    -- a nonzero element of M
    have hne : ∃ m ∈ M, m ≠ 0 := by
      by_contra h
      push Not at h
      have : Submodule.span K (M : Set (ι → K)) = ⊥ := Submodule.span_eq_bot.2 (fun x hx ↦ h x hx)
      rw [this] at hk
      simp at hk
    obtain ⟨m, hmM, hm0⟩ := hne
    obtain ⟨l, hl⟩ : ∃ l, m l ≠ 0 := by
      by_contra h
      push Not at h
      exact hm0 (funext h)
    set f : (ι → K) →ₗ[K] K := LinearMap.proj l with hf
    obtain ⟨y₀, 𝔞₀, h𝔞₀, hfy₀, hsmul, hfM⟩ := exists_split M hM f ⟨m, hmM, hl⟩
    set M' : Submodule A (ι → K) := M ⊓ (LinearMap.ker f).restrictScalars A with hM'
    have hM'le : M' ≤ M := inf_le_left
    have hM'fg : M'.FG := by
      have hN : IsNoetherian A ↥M := isNoetherian_of_fg_of_noetherian M hM
      have h1 : (M'.comap M.subtype).FG := IsNoetherian.noetherian _
      have h2 : M' = Submodule.map M.subtype (M'.comap M.subtype) :=
        (Submodule.map_comap_eq_self (by simpa using hM'le)).symm
      rw [h2]
      exact h1.map _
    have hspanM' : Submodule.span K (M' : Set (ι → K))
        = Submodule.span K (M : Set (ι → K)) ⊓ LinearMap.ker f := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro x ⟨hxM, hxk⟩
        exact ⟨Submodule.subset_span hxM, hxk⟩
      · rintro v ⟨hv1, hv2⟩
        obtain ⟨d, hd⟩ := M.exists_smul_mem_of_mem_span hv1
        have hdK : (algebraMap A K (d : A)) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
        have hfv : f v = 0 := hv2
        have hdM' : ((d : A) • v) ∈ M' := by
          refine Submodule.mem_inf.2 ⟨hd, ?_⟩
          rw [Submodule.restrictScalars_mem, LinearMap.mem_ker,
            ← algebraMap_smul (R := A) K (d : A) v, map_smul, hfv, smul_zero]
        have hvv : v = (algebraMap A K (d : A))⁻¹ • ((d : A) • v) := by
          rw [← algebraMap_smul (R := A) K (d : A) v, inv_smul_smul₀ hdK]
        rw [hvv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hdM')
    have hrank' : finrank K (Submodule.span K (M' : Set (ι → K))) = k := by
      set W := Submodule.span K (M : Set (ι → K)) with hW
      set g : W →ₗ[K] K := f.domRestrict W with hg
      have hsurj : LinearMap.range g = ⊤ := by
        refine LinearMap.range_eq_top.2 ?_
        intro z
        refine ⟨(z / f m) • ⟨m, Submodule.subset_span hmM⟩, ?_⟩
        simp only [hg, LinearMap.domRestrict_apply, map_smul]
        have hfm : f m ≠ 0 := hl
        rw [smul_eq_mul, div_mul_cancel₀ _ hfm]
      have h1 := LinearMap.finrank_range_add_finrank_ker g
      rw [hsurj, finrank_top, Module.finrank_self] at h1
      have h2 : finrank K ↥(LinearMap.ker g) = k := by omega
      have hkerg : LinearMap.ker g = Submodule.comap W.subtype (LinearMap.ker f) := rfl
      have h3 : Submodule.map W.subtype (LinearMap.ker g) = W ⊓ LinearMap.ker f := by
        rw [hkerg]; exact Submodule.map_comap_subtype W (LinearMap.ker f)
      have h4 : finrank K ↥(Submodule.map W.subtype (LinearMap.ker g))
          = finrank K ↥(LinearMap.ker g) :=
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype
          (LinearMap.ker g)).finrank_eq.symm
      rw [hspanM', ← h3, h4, h2]
    obtain ⟨y', 𝔞', hli', h𝔞', hchar'⟩ := ih M' hM'fg hrank'
    have hy'ker : ∀ i, f (y' i) = 0 := by
      intro i
      obtain ⟨a, ha, ha0⟩ : ∃ a ∈ 𝔞' i, a ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h𝔞' i (FractionalIdeal.eq_zero_iff.2 hcon)
      have hmem : a • y' i ∈ M' := by
        refine (hchar' _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
        · rcases eq_or_ne j i with rfl | hj
          · simpa using ha
          · simp [hj, (𝔞' j).zero_mem]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · simp
      have : f (a • y' i) = 0 := hmem.2
      rw [map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left ha0
    have hy₀notin : y₀ ∉ Submodule.span K (Set.range y') := by
      intro hcon
      have hle : Submodule.span K (Set.range y') ≤ LinearMap.ker f :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hy'ker i)
      have : f y₀ = 0 := hle hcon
      rw [hfy₀] at this
      exact one_ne_zero this
    refine ⟨Fin.cons y₀ y', Fin.cons 𝔞₀ 𝔞', linearIndependent_finCons.2 ⟨hli', hy₀notin⟩,
      fun i ↦ Fin.cases h𝔞₀ h𝔞' i, fun x ↦ ?_⟩
    constructor
    · intro hx
      have hc₀ : f x ∈ 𝔞₀ := hfM x hx
      have hrest : x - (f x) • y₀ ∈ M' := by
        refine Submodule.mem_inf.2 ⟨M.sub_mem hx (hsmul _ hc₀), ?_⟩
        rw [Submodule.restrictScalars_mem, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
          hfy₀, mul_one, sub_self]
      obtain ⟨c', hc', heq⟩ := (hchar' _).1 hrest
      refine ⟨Fin.cons (f x) c', fun i ↦ Fin.cases hc₀ hc' i, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← heq]
      abel
    · rintro ⟨c, hc, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine M.add_mem (hsmul _ (by simpa using hc 0)) (hM'le ((hchar' _).2 ⟨fun i ↦ c i.succ,
        fun i ↦ by simpa using hc i.succ, rfl⟩))

omit [IsDedekindDomain A] in

private theorem mem_spanSingleton_mul' {b : K} (hb : b ≠ 0) (I : FractionalIdeal A⁰ K) (z : K) :
    z ∈ FractionalIdeal.spanSingleton A⁰ b * I ↔ b⁻¹ * z ∈ I := by
  constructor
  · intro h
    have h2 : b⁻¹ * z ∈ FractionalIdeal.spanSingleton A⁰ b⁻¹ *
        (FractionalIdeal.spanSingleton A⁰ b * I) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) h
    rwa [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ hb,
      FractionalIdeal.spanSingleton_one, one_mul] at h2
  · intro h
    have h2 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self A⁰ b) h
    rwa [mul_inv_cancel_left₀ hb] at h2

omit [IsDedekindDomain A] [IsFractionRing A K] in

private theorem exists_ne_zero_mem' {I : FractionalIdeal A⁰ K} (hI : I ≠ 0) : ∃ a ∈ I, a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hI (FractionalIdeal.eq_zero_iff.2 hcon)


theorem Submodule.exists_pseudoBasis_mem [Finite ι] (k : ℕ) (M : Submodule A (ι → K)) (hM : M.FG)
    (hk : finrank K (Submodule.span K (M : Set (ι → K))) = k) :
    ∃ (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal A⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, y i ∈ M) ∧
      (∀ x, x ∈ M ↔ ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨y, 𝔞, hli, h𝔞, hchar⟩ := Submodule.exists_pseudoBasis k M hM hk
  choose a ha ha0 using fun i ↦ exists_ne_zero_mem' (h𝔞 i)
  have hmem𝔞' : ∀ (i : Fin k) (z : K),
      z ∈ FractionalIdeal.spanSingleton A⁰ (a i)⁻¹ * 𝔞 i ↔ a i * z ∈ 𝔞 i := fun i z ↦ by
    rw [mem_spanSingleton_mul' (inv_ne_zero (ha0 i)), inv_inv]
  refine ⟨fun i ↦ a i • y i, fun i ↦ FractionalIdeal.spanSingleton A⁰ (a i)⁻¹ * 𝔞 i,
    ?_, ?_, ?_, ?_⟩
  · exact hli.units_smul (fun i ↦ Units.mk0 (a i) (ha0 i))
  · intro i
    exact mul_ne_zero
      ((FractionalIdeal.spanSingleton_ne_zero_iff).2 (inv_ne_zero (ha0 i))) (h𝔞 i)
  · intro i
    refine (hchar _).2 ⟨Pi.single i (a i), fun j ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simpa using ha j
      · simp [hj, (𝔞 j).zero_mem]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
  · intro x
    rw [hchar x]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ (a i)⁻¹ * c i, fun i ↦ ?_, ?_⟩
      · rw [hmem𝔞' i, mul_inv_cancel_left₀ (ha0 i)]
        exact hc i
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_smul]
        congr 1
        rw [mul_comm ((a i)⁻¹) (c i), mul_assoc, inv_mul_cancel₀ (ha0 i), mul_one]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ a i * c i, fun i ↦ (hmem𝔞' i _).1 (hc i), ?_⟩
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul, mul_comm]

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/FinitePlaceIdeal.lean
section




section

open Ideal IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Finite σ]

private theorem one_lt_absNorm_real (v : FinitePlace K) :
    (1 : ℝ) < (absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

private theorem apply_eq_inv_pow (v : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v (x : K) = (((absNorm v.maximalIdeal.asIdeal : ℝ))
      ^ (multiplicity v.maximalIdeal.asIdeal (span {x})))⁻¹ :=
  eq_inv_of_mul_eq_one_left (FinitePlace.apply_mul_absNorm_pow_eq_one v hx)


theorem apply_le_one (v : FinitePlace K) (z : 𝓞 K) : v ((z : K)) ≤ 1 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [apply_eq_inv_pow v h,
      inv_le_one₀ (pow_pos (lt_trans zero_lt_one (one_lt_absNorm_real v)) _)]
    exact one_le_pow₀ (one_lt_absNorm_real v).le

omit [Finite σ] in
private theorem mem_pow_of_le (v : FinitePlace K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v ((x : K)) ≤ v ((y : K))) :
    x ∈ v.maximalIdeal.asIdeal ^ (multiplicity v.maximalIdeal.asIdeal (span {y})) := by
  set 𝔭 := v.maximalIdeal.asIdeal
  set n := multiplicity 𝔭 (span {y})
  set m := multiplicity 𝔭 (span {x})
  have hN := one_lt_absNorm_real v
  rw [apply_eq_inv_pow v hx, apply_eq_inv_pow v hy] at h
  have hnm : n ≤ m := by
    have h2 : ((absNorm 𝔭 : ℝ)) ^ n ≤ ((absNorm 𝔭 : ℝ)) ^ m := by
      have hp : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ n := by positivity
      have hq : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ m := by positivity
      rwa [inv_le_inv₀ hq hp] at h
    exact (pow_le_pow_iff_right₀ hN).1 h2
  have hdvd : 𝔭 ^ n ∣ span {x} := dvd_trans (pow_dvd_pow _ hnm) (pow_multiplicity_dvd _ _)
  exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 hdvd)

omit [Finite σ] in

private theorem multiplicity_span_range (v : FinitePlace K) {x : σ → 𝓞 K} {i₀ : σ}
    (hi₀ : x i₀ ≠ 0) (hmax : ∀ i, v ((x i : K)) ≤ v ((x i₀ : K))) :
    multiplicity v.maximalIdeal.asIdeal (span (Set.range x))
      = multiplicity v.maximalIdeal.asIdeal (span {x i₀}) := by
  set 𝔭 := v.maximalIdeal.asIdeal with h𝔭
  have hprime : Prime 𝔭 := v.maximalIdeal.prime
  have hI0 : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₀ (by simpa using (Ideal.span_eq_bot.1 h) (x i₀) ⟨i₀, rfl⟩)
  have hs0 : span {x i₀} ≠ (⊥ : Ideal (𝓞 K)) := by
    simpa using mt Ideal.span_singleton_eq_bot.mp hi₀
  have hfI : FiniteMultiplicity 𝔭 (span (Set.range x)) :=
    FiniteMultiplicity.of_prime_left hprime hI0
  have hf0 : FiniteMultiplicity 𝔭 (span {x i₀}) := FiniteMultiplicity.of_prime_left hprime hs0
  refine le_antisymm (hf0.pow_dvd_iff_le_multiplicity.1 ?_) (hfI.pow_dvd_iff_le_multiplicity.1 ?_)
  · exact dvd_trans (pow_multiplicity_dvd _ _) (Ideal.dvd_iff_le.2
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span ⟨i₀, rfl⟩))))
  · refine Ideal.dvd_iff_le.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact mem_pow_of_le v h hi₀ (hmax i)

private theorem iSup_mul_absNorm_pow_eq_one (v : FinitePlace K) {x : σ → 𝓞 K}
    (hx : ∃ i, x i ≠ 0) :
    (⨆ i, v ((x i : K))) * ((absNorm v.maximalIdeal.asIdeal : ℝ)
      ^ (multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))) = 1 := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i ↦ v ((x i : K)))
  have hi₀ : x i₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hx
    intro h
    have hle : v ((x j : K)) ≤ v ((x i₀ : K)) := hmax j
    rw [h] at hle
    have hpos : 0 < v ((x j : K)) := FinitePlace.pos_iff.2 (by simpa using hj)
    simp only [map_zero] at hle
    linarith
  have hsup : (⨆ i, v ((x i : K))) = v ((x i₀ : K)) :=
    le_antisymm (ciSup_le hmax)
      (le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₀)
  rw [hsup, multiplicity_span_range v hi₀ hmax]
  exact FinitePlace.apply_mul_absNorm_pow_eq_one v hi₀


theorem finprod_iSup_eq_inv_absNorm {x : σ → 𝓞 K} (hx : ∃ i, x i ≠ 0) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v ((x i : K))) = ((absNorm (span (Set.range x)) : ℝ))⁻¹ := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₁, hi₁⟩ := hx
  have hI : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₁ (by simpa using (Ideal.span_eq_bot.1 h) (x i₁) ⟨i₁, rfl⟩)
  have h1 : (Function.mulSupport fun v : FinitePlace K ↦ ⨆ i, v ((x i : K))).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_int hi₁) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hcon
    exact hv (le_antisymm (ciSup_le fun i ↦ apply_le_one v (x i))
      (hcon ▸ le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₁))
  have h2 : (Function.mulSupport fun v : FinitePlace K ↦
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))).Finite :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI (fun J ↦ ((absNorm J : ℝ)))
  refine eq_inv_of_mul_eq_one_left ?_
  have habs : ((absNorm (span (Set.range x)) : ℕ) : ℝ) = ∏ᶠ v : FinitePlace K,
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x))) := by
    have key := ((Nat.castRingHom ℝ).toMonoidHom.comp
        absNorm.toMonoidHom).map_finprod_of_preimage_one (by simp)
      (fun v : FinitePlace K ↦
        v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))
    rw [FinitePlace.finprod_finitePlace_pow_multiplicity hI] at key
    simpa using key
  rw [habs, ← finprod_mul_distrib h1 h2]
  exact finprod_eq_one_of_forall_eq_one fun v ↦ iSup_mul_absNorm_pow_eq_one v ⟨i₁, hi₁⟩

end NumberField.FinitePlace

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/GramCovolume.lean
section




section

noncomputable section

namespace ZLattice

open _root_.Module MeasureTheory Matrix Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]


theorem covolume_eq_abs_det_orthonormalBasis (b : Basis κ ℤ L) (o : OrthonormalBasis κ ℝ E) :
    covolume L = |(o.toBasis.toMatrix ((↑) ∘ b)).det| := by
  have hfd : (volume : Measure E).real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [measureReal_def, o.volume_parallelepiped]
  rw [covolume_eq_det_mul_measureReal L volume b o.toBasis, hfd, mul_one, Basis.det_apply]


theorem covolume_sq_eq_det_gram (b : Basis κ ℤ L) :
    covolume L ^ 2 = (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det := by
  have hcard : Fintype.card κ = finrank ℝ E :=
    (finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm
  let o : OrthonormalBasis κ ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hG : (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E))
      = (o.toBasis.toMatrix ((↑) ∘ b))ᵀ * o.toBasis.toMatrix ((↑) ∘ b) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Function.comp_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, Matrix.of_apply]
    rw [← o.sum_inner_mul_inner (b i : E) (b j : E)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm]
  rw [hG, covolume_eq_abs_det_orthonormalBasis L b o, Matrix.det_mul, Matrix.det_transpose, ← sq,
    sq_abs]



section Comp

omit [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in

theorem det_gram_of_inner (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E) (b : Basis κ ℝ E)
    (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  classical
  set M := LinearMap.toMatrix b b A with hM
  have key : (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j)))
      = Mᵀ * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [h (b i) (b j), ← b.sum_repr (A (b i)), sum_inner]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, hM, LinearMap.toMatrix_apply]
  rw [key, Matrix.det_mul, Matrix.det_transpose, hM, LinearMap.det_toMatrix]



variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] in

theorem covolume_sq_eq_det_gram_comp {W : Submodule ℝ F} (L : Submodule ℤ ↥W)
    [DiscreteTopology L] [IsZLattice ℝ L] (c : Basis κ ℤ L) (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E)
    (b : Basis κ ℝ E) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y)
    (hc : ∀ i, ((c i : ↥W) : F) = f (b i)) :
    covolume L ^ 2 = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  rw [covolume_sq_eq_det_gram L c, ← det_gram_of_inner f A b h]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply]
  rw [← hc i, ← hc j]
  exact rfl

end Comp

end ZLattice

end

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/NumberFieldLattice.lean
section




section

noncomputable section

open _root_.Module NumberField NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}


def NumberField.integralTuples (K : Type*) [Field K] (ι : Type*) :
    Submodule (𝓞 K) (ι → K) :=
  Submodule.pi Set.univ fun _ ↦ (1 : Submodule (𝓞 K) K)

omit [NumberField K] in
theorem NumberField.mem_integralTuples {x : ι → K} :
    x ∈ integralTuples K ι ↔ ∀ l, ∃ z : 𝓞 K, (z : K) = x l := by
  simp [integralTuples, Submodule.mem_pi, Submodule.one_eq_range]


def Submodule.integerPoints (V : Submodule K (ι → K)) : Submodule (𝓞 K) (ι → K) :=
  V.restrictScalars (𝓞 K) ⊓ integralTuples K ι

omit [NumberField K] in
theorem Submodule.mem_integerPoints {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.integerPoints ↔ x ∈ V ∧ ∀ l, ∃ z : 𝓞 K, (z : K) = x l := by
  rw [Submodule.integerPoints, Submodule.mem_inf, NumberField.mem_integralTuples]
  exact Iff.rfl



section Data

open scoped nonZeroDivisors

variable [Finite ι]

variable (K ι) in

def NumberField.piIntCast : (ι → 𝓞 K) →ₗ[𝓞 K] (ι → K) :=
  LinearMap.pi fun l ↦ (Algebra.linearMap (𝓞 K) K).comp (LinearMap.proj l)

omit [Finite ι] [NumberField K] in
theorem NumberField.range_piIntCast :
    LinearMap.range (piIntCast K ι) = integralTuples K ι := by
  ext x
  rw [LinearMap.mem_range, NumberField.mem_integralTuples]
  constructor
  · rintro ⟨z, rfl⟩ l
    exact ⟨z l, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, _root_.funext fun l ↦ hz l⟩

omit [NumberField K] in
theorem NumberField.fg_integralTuples : (integralTuples K ι).FG := by
  rw [← NumberField.range_piIntCast, LinearMap.range_eq_map]
  exact Submodule.FG.map _ (Module.Finite.fg_top)

theorem Submodule.fg_integerPoints (V : Submodule K (ι → K)) : V.integerPoints.FG := by
  have hle : V.integerPoints ≤ integralTuples K ι := inf_le_right
  have hN : IsNoetherian (𝓞 K) ↥(integralTuples K ι) :=
    isNoetherian_of_fg_of_noetherian _ NumberField.fg_integralTuples
  have h1 : (V.integerPoints.comap (integralTuples K ι).subtype).FG := IsNoetherian.noetherian _
  have h2 : V.integerPoints
      = Submodule.map (integralTuples K ι).subtype
          (V.integerPoints.comap (integralTuples K ι).subtype) :=
    (Submodule.map_comap_eq_self (by simpa using hle)).symm
  rw [h2]
  exact h1.map _

theorem Submodule.span_integerPoints (V : Submodule K (ι → K)) :
    Submodule.span K (V.integerPoints : Set (ι → K)) = V := by
  refine le_antisymm (Submodule.span_le.2 fun x hx ↦ hx.1) fun v hv ↦ ?_
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) v
  have hdv : ((d : 𝓞 K) : K) • v ∈ V.integerPoints := by
    refine ⟨V.smul_mem _ hv, NumberField.mem_integralTuples.2 fun l ↦ ?_⟩
    obtain ⟨z, hz⟩ := hd l (Finset.mem_univ l)
    exact ⟨z, by simpa [Algebra.smul_def] using hz⟩
  have hdK : ((d : 𝓞 K) : K) ≠ 0 := by
    simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) d.2]
  have : v = (((d : 𝓞 K) : K))⁻¹ • (((d : 𝓞 K) : K) • v) := by
    rw [inv_smul_smul₀ hdK]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hdv)


theorem Submodule.exists_pseudoBasis_integerPoints (V : Submodule K (ι → K)) :
    ∃ (y : Fin (finrank K V) → (ι → K)) (𝔞 : Fin (finrank K V) → FractionalIdeal (𝓞 K)⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, y i ∈ V.integerPoints) ∧
      (∀ x, x ∈ V.integerPoints ↔
        ∃ c : Fin (finrank K V) → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) :=
  Submodule.exists_pseudoBasis_mem _ V.integerPoints V.fg_integerPoints
    (by rw [V.span_integerPoints])

end Data

section Defs

variable [Finite ι]

open scoped Classical in

def mixedPiEmb (K : Type*) [Field K] [NumberField K] (ι : Type*) :
    (ι → K) →ₗ[ℤ] mixedPi K ι :=
  (LinearMap.restrictScalars ℤ (toMixedPi K ι).toLinearMap) ∘ₗ
    AddMonoidHom.toIntLinearMap (AddMonoidHom.pi fun l ↦
      (mixedEmbedding K).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : ι ↦ K) l))

omit [Finite ι] in
open scoped Classical in
@[simp] theorem mixedPiEmb_apply (x : ι → K) :
    mixedPiEmb K ι x = toMixedPi K ι (fun l ↦ mixedEmbedding K (x l)) := rfl

open scoped Classical in

def Submodule.mixedSpan (V : Submodule K (ι → K)) : Submodule ℝ (mixedPi K ι) :=
  Submodule.span ℝ (mixedPiEmb K ι '' (V : Set (ι → K)))

open scoped Classical in

instance instBorelSpaceMixedSpan (V : Submodule K (ι → K)) :
    BorelSpace ↥V.mixedSpan :=
  Subtype.borelSpace _

open scoped Classical in

instance instFiniteDimensionalMixedSpan (V : Submodule K (ι → K)) :
    FiniteDimensional ℝ ↥V.mixedSpan :=
  inferInstance

open scoped Classical in

def Submodule.mixedLattice (V : Submodule K (ι → K)) : Submodule ℤ ↥V.mixedSpan :=
  Submodule.comap ((V.mixedSpan.subtype).restrictScalars ℤ)
    (Submodule.map (mixedPiEmb K ι) (V.integerPoints.restrictScalars ℤ))

end Defs

variable [Fintype ι]

open scoped Classical in

noncomputable instance instMeasureSpaceMixedSpan (V : Submodule K (ι → K)) :
    MeasureTheory.MeasureSpace ↥V.mixedSpan :=
  measureSpaceOfInnerProductSpace

open scoped Classical in

instance instIsAddHaarMeasureMixedSpan (V : Submodule K (ι → K)) :
    (MeasureTheory.volume : MeasureTheory.Measure ↥V.mixedSpan).IsAddHaarMeasure :=
  inferInstance



section IdealBasis

open scoped nonZeroDivisors

open Real NumberField.InfinitePlace

open scoped Classical in

theorem NumberField.exists_idealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (euclidean.mixedSpace K)),
      (∀ j, euclidean.toMixed K (b j) = mixedEmbedding K (a j)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
          * (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K| := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard with he
  set b : Basis (Fin (finrank ℚ K)) ℝ (euclidean.mixedSpace K) :=
    ((fractionalIdealLatticeBasis K I).map (euclidean.toMixed K).symm.toLinearEquiv).reindex e
    with hb
  set φ : mixedSpace K →ₗ[ℤ] euclidean.mixedSpace K :=
    (euclidean.toMixed K).symm.toLinearMap.restrictScalars ℤ with hφ
  have hbj : ∀ j, b j = φ (fractionalIdealLatticeBasis K I (e.symm j)) := fun j ↦ by
    rw [hb]; simp [hφ]
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, b, fun j ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [hbj j]
    simp [hφ]
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · have hrange : Set.range b
        = (euclidean.toMixed K).symm '' Set.range (fractionalIdealLatticeBasis K I) := by
      rw [show (b : Fin (finrank ℚ K) → euclidean.mixedSpace K)
          = (fun x ↦ (euclidean.toMixed K).symm x) ∘ ((fractionalIdealLatticeBasis K I) ∘ e.symm)
          from funext hbj, Set.range_comp, Set.range_comp, e.symm.range_eq_univ, Set.image_univ]
    have hspan : Submodule.span ℤ (Set.range b)
        = ZLattice.comap ℝ (idealLattice K I) (euclidean.toMixed K).toLinearMap := by
      have hmap : Submodule.span ℤ (Set.range b)
          = Submodule.map φ
            (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I))) := by
        rw [← Submodule.span_image]
        exact congrArg (Submodule.span ℤ) hrange
      rw [hmap, span_idealLatticeBasis]
      ext x
      simp only [Submodule.mem_map, hφ, LinearMap.coe_restrictScalars,
        ZLattice.comap, Submodule.mem_comap]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro h
        exact ⟨euclidean.toMixed K x, h, by simp⟩
    rw [hspan, ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K),
      covolume_idealLattice]

end IdealBasis



section Product

open Matrix

open scoped Classical in

theorem NumberField.det_gram_pi {k d : ℕ} (c : Fin k → Basis (Fin d) ℝ (euclidean.mixedSpace K))
    (bE : Fin d × Fin k → mixedPi K (Fin k))
    (hbE : ∀ (j : Fin d) (i : Fin k),
      bE (j, i) = toMixedPi K (Fin k) (Pi.single i ((euclidean.toMixed K) (c i j)))) :
    (Matrix.of fun p q : Fin d × Fin k ↦ inner ℝ (bE p) (bE q)).det
      = ∏ i, (Matrix.of fun j j' : Fin d ↦ inner ℝ (c i j) (c i j')).det := by
  classical
  have key : (Matrix.of fun p q : Fin d × Fin k ↦ inner ℝ (bE p) (bE q))
      = Matrix.blockDiagonal
        (fun i ↦ Matrix.of fun j j' : Fin d ↦ (inner ℝ (c i j) (c i j') : ℝ)) := by
    ext ⟨j, i⟩ ⟨j', i'⟩
    simp only [Matrix.of_apply]
    rw [hbE j i, hbE j' i', inner_toMixedPi]
    by_cases h : i = i'
    · subst h
      rw [Matrix.blockDiagonal_apply_eq, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Pi.single_eq_same, ← inner_euclidean]
        rfl
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl]
        simp
      · simp
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ h]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [Pi.single_eq_of_ne h]
        simp
      · rw [Pi.single_eq_of_ne hl]
        simp
  rw [key, Matrix.det_blockDiagonal]

end Product



section Primitive

open exteriorPower

open scoped nonZeroDivisors

omit [Fintype ι] in

private theorem prod_le_of_forall {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] :
    ∀ (n : ℕ) (I : Fin n → Submodule R A) (J : Submodule R A),
    (∀ a : Fin n → A, (∀ i, a i ∈ I i) → (∏ i, a i) ∈ J) → (∏ i, I i) ≤ J := by
  intro n
  induction n with
  | zero =>
    intro I J h
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h1 := h (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h1
    rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact h1
  | succ n ih =>
    intro I J h
    rw [Fin.prod_univ_succ]
    refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    have hy' := ih (fun i ↦ I i.succ) (Submodule.comap (LinearMap.mulLeft R x) J) ?_ hy
    · simpa using hy'
    · intro a ha
      have h2 := h (Fin.cons x a) (Fin.cases hx ha)
      rw [Fin.prod_cons] at h2
      simpa using h2

variable [LinearOrder ι]

omit [NumberField K] in

theorem NumberField.exists_plucker_int {k : ℕ} {y : Fin k → (ι → K)}
    (hy : ∀ i, y i ∈ integralTuples K ι) (s : Set.powersetCard ι k) :
    ∃ z : 𝓞 K, (z : K) = plucker k y s := by
  choose w hw using fun i ↦ NumberField.mem_integralTuples.1 (hy i)
  refine ⟨plucker k w s, ?_⟩
  have hy' : y = fun i ↦ (algebraMap (𝓞 K) K) ∘ (w i) := by
    funext i l
    exact (hw i l).symm
  rw [hy', plucker_map (algebraMap (𝓞 K) K) k w s]

omit [Fintype ι] [LinearOrder ι] [NumberField K] in
private theorem coe_prod_fractionalIdeal : ∀ (n : ℕ) (I : Fin n → FractionalIdeal (𝓞 K)⁰ K),
    ((∏ i, I i : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
      = ∏ i, ((I i : Submodule (𝓞 K) K)) := by
  intro n
  induction n with
  | zero => intro I; simp
  | succ n ih =>
    intro I
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, FractionalIdeal.coe_mul, ih]

variable (V : Submodule K (ι → K)) {k : ℕ} {y : Fin k → (ι → K)}
  {𝔞 : Fin k → FractionalIdeal (𝓞 K)⁰ K} {p : Set.powersetCard ι k → 𝓞 K}

omit [Fintype ι] [LinearOrder ι] in

omit [NumberField K] in
private theorem smul_mem_integerPoints
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    {i : Fin k} {a : K} (ha : a ∈ 𝔞 i) : a • y i ∈ V.integerPoints := by
  classical
  refine (hchar _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using ha
    · simp [hj, (𝔞 j).zero_mem]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp


omit [NumberField K] in
theorem Submodule.prod_mul_plucker_le_one
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hp : ∀ s, (p s : K) = plucker k y s) :
    (∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  classical
  set P : Submodule (𝓞 K) K :=
    ((Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) with hP
  set Q : Submodule (𝓞 K) K :=
    { carrier := {x | ∀ z ∈ P, x * z ∈ (1 : Submodule (𝓞 K) K)}
      add_mem' := fun hx hy z hz ↦ by
        rw [add_mul]; exact Submodule.add_mem _ (hx z hz) (hy z hz)
      zero_mem' := fun z _ ↦ by rw [zero_mul]; exact Submodule.zero_mem _
      smul_mem' := fun r x hx z hz ↦ by
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hx z hz) } with hQ
  have hgen : ∀ (a : Fin k → K), (∀ i, a i ∈ 𝔞 i) → ∀ s,
      (∏ i, a i) * ((p s : K)) ∈ (1 : Submodule (𝓞 K) K) := by
    intro a ha s
    have hint : ∀ i, a i • y i ∈ integralTuples K ι := fun i ↦
      (smul_mem_integerPoints V hchar (ha i)).2
    obtain ⟨z, hz⟩ := NumberField.exists_plucker_int hint s
    refine Submodule.mem_one.2 ⟨z, ?_⟩
    rw [show (algebraMap (𝓞 K) K) z = (z : K) from rfl, hz, hp s, exteriorPower.plucker_smul]
  have hQle : (∏ i, ((𝔞 i : Submodule (𝓞 K) K))) ≤ Q := by
    refine prod_le_of_forall k _ _ fun a ha ↦ ?_
    intro z hz
    obtain ⟨z', hz', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hgen a ha s
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, mul_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm ((∏ i, a i)) _, mul_assoc]
      exact Submodule.smul_mem _ r hu
  rw [← FractionalIdeal.coe_le_coe, FractionalIdeal.coe_mul, coe_prod_fractionalIdeal,
    FractionalIdeal.coe_one]
  exact Submodule.mul_le.2 fun x hx z hz ↦ hQle hx z hz

omit [Fintype ι] [LinearOrder ι] [NumberField K] in
private theorem prod_mem_prod_fractionalIdeal : ∀ (n : ℕ) (I : Fin n → FractionalIdeal (𝓞 K)⁰ K)
    (a : Fin n → K), (∀ i, a i ∈ I i) → (∏ i, a i) ∈ (∏ i, I i) := by
  intro n
  induction n with
  | zero =>
    intro I a _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  | succ n ih =>
    intro I a ha
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact FractionalIdeal.mul_mem_mul (ha 0) (ih _ _ fun i ↦ ha i.succ)


theorem Submodule.prod_mul_plucker_eq_one
    (hy : LinearIndependent K y) (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hp : ∀ s, (p s : K) = plucker k y s) :
    (∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
  classical
  have hle := Submodule.prod_mul_plucker_le_one V hchar hp
  obtain ⟨𝔠₀, h𝔠₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  suffices h : 𝔠₀ = ⊤ by rw [← h𝔠₀, h]; simp
  by_contra hne
  obtain ⟨𝔮, h𝔮max, h𝔮le⟩ := Ideal.exists_le_maximal 𝔠₀ hne
  have h𝔮inst : 𝔮.IsMaximal := h𝔮max
  have hsm : ∀ (J : FractionalIdeal (𝓞 K)⁰ K) (r : 𝓞 K) (x : K), x ∈ J → (r : K) * x ∈ J :=
    fun J r x hx ↦ by
      have h := Submodule.smul_mem ((J : Submodule (𝓞 K) K)) r hx
      rwa [Algebra.smul_def] at h
  have h𝔮bot : 𝔮 ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField h𝔮max (NumberField.RingOfIntegers.not_isField K)
  have h𝔮ne : (𝔮 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    simp [h𝔮bot]
  -- choose `a i ∈ 𝔞 i` outside `𝔮 𝔞 i`
  have hstep : ∀ i, ∃ a ∈ 𝔞 i, a ∉ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by
    intro i
    by_contra hcon
    push Not at hcon
    have hle2 : 𝔞 i ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := hcon
    have hone : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) := by
      calc (1 : FractionalIdeal (𝓞 K)⁰ K) = 𝔞 i * (𝔞 i)⁻¹ := (mul_inv_cancel₀ (h𝔞 i)).symm
        _ ≤ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i) * (𝔞 i)⁻¹ := by
            gcongr
        _ = (𝔮 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [mul_assoc, mul_inv_cancel₀ (h𝔞 i), mul_one]
    rw [show (1 : FractionalIdeal (𝓞 K)⁰ K) = ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      by simp, FractionalIdeal.coeIdeal_le_coeIdeal] at hone
    exact h𝔮max.ne_top (top_le_iff.1 hone)
  choose a ha hanot using hstep
  have hint : ∀ i, a i • y i ∈ integralTuples K ι := fun i ↦
    (smul_mem_integerPoints V hchar (ha i)).2
  choose w hw using fun i ↦ NumberField.mem_integralTuples.1 (hint i)
  have hwy : (fun i ↦ (algebraMap (𝓞 K) K) ∘ (w i)) = fun i ↦ a i • y i := by
    funext i l; exact hw i l
  have hplk : ∀ s, ((plucker k w s : 𝓞 K) : K) = (∏ i, a i) * ((p s : K)) := by
    intro s
    have h1 := plucker_map (algebraMap (𝓞 K) K) k w s
    rw [hwy, exteriorPower.plucker_smul, ← hp s] at h1
    exact h1.symm
  have hq𝔮 : ∀ s, plucker k w s ∈ 𝔮 := by
    intro s
    have h1 : ((plucker k w s : 𝓞 K) : K) ∈
        ((∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K)) := by
      rw [hplk s]
      exact FractionalIdeal.mul_mem_mul (prod_mem_prod_fractionalIdeal k 𝔞 a ha)
        ((FractionalIdeal.mem_coeIdeal _).2 ⟨p s, Ideal.subset_span ⟨s, rfl⟩, rfl⟩)
    rw [← h𝔠₀] at h1
    obtain ⟨q', hq', hq'eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 h1
    have : q' = plucker k w s := by
      exact_mod_cast hq'eq
    exact h𝔮le (this ▸ hq')
  -- the reductions of the `a i • y i` are dependent over the residue field
  have hzero : plucker k (fun i ↦ (Ideal.Quotient.mk 𝔮) ∘ (w i)) = 0 := by
    funext s
    rw [plucker_map (Ideal.Quotient.mk 𝔮) k w s]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq𝔮 s)
  let _ : Field (𝓞 K ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  obtain ⟨cq, hcqsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1
    ((exteriorPower.plucker_eq_zero_iff (K := 𝓞 K ⧸ 𝔮) k _).1 hzero)
  choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (cq i)
  set u : ι → K := fun l ↦ ∑ i, ((c i : K) * a i) * (y i l) with hu
  have huV : u ∈ V.integerPoints := by
    refine (hchar u).2 ⟨fun i ↦ (c i : K) * a i, fun i ↦ ?_, ?_⟩
    · exact hsm (𝔞 i) (c i) _ (ha i)
    · funext l
      simp [hu, Finset.sum_apply]
  have huq : ∀ l, u l ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K)) := by
    intro l
    have h1 : (∑ i, c i * w i l : 𝓞 K) ∈ 𝔮 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have h2 := congrFun hcqsum l
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hc i]
    refine (FractionalIdeal.mem_coeIdeal _).2 ⟨∑ i, c i * w i l, h1, ?_⟩
    rw [hu, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, show (algebraMap (𝓞 K) K) (w i l) = ((w i l : 𝓞 K) : K) from rfl, hw i l]
      simp [mul_assoc]
  have hmul : ∀ t ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹, ∀ i, t * ((c i : K) * a i) ∈ 𝔞 i := by
    intro t ht
    have htu : t • u ∈ V.integerPoints := by
      refine ⟨V.smul_mem t huV.1, NumberField.mem_integralTuples.2 fun l ↦ ?_⟩
      have h3 : t * u l ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← inv_mul_cancel₀ h𝔮ne]
        exact FractionalIdeal.mul_mem_mul ht (huq l)
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).1 h3
      exact ⟨z, by simpa using hz⟩
    obtain ⟨d, hd, hdeq⟩ := (hchar _).1 htu
    have heq : ∀ i, d i - t * ((c i : K) * a i) = 0 := by
      refine Fintype.linearIndependent_iff.1 hy _ ?_
      have h4 : ∑ i, (t * ((c i : K) * a i)) • y i = t • u := by
        rw [hu]
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [sub_smul, Finset.sum_sub_distrib, h4, ← hdeq, sub_self]
    intro i
    rw [← sub_eq_zero.1 (heq i)]
    exact hd i
  have hcq : ∀ i, c i ∈ 𝔮 := by
    intro i
    by_contra hci
    have hsub : ((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i) ≤ 𝔞 i := by
      refine FractionalIdeal.mul_le.2 fun t ht z hz ↦ ?_
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hz
      rw [Algebra.smul_def, ← mul_assoc, mul_comm t _, mul_assoc]
      exact hsm (𝔞 i) r _ (hmul t ht i)
    have hmem : ((c i : K) * a i) ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K)) * 𝔞 i := by
      have h5 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)
          ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)
            = (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * (((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)) := by
              rw [← mul_assoc, mul_inv_cancel₀ h𝔮ne, one_mul]
          _ ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by gcongr
      exact h5 (FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨r, m, hm, hrm⟩ := Ideal.IsMaximal.exists_inv h𝔮max hci
    refine hanot i ?_
    have hai : a i = (r : K) * ((c i : K) * a i) + (m : K) * a i := by
      have : ((r * c i + m : 𝓞 K) : K) = 1 := by rw [hrm]; simp
      push_cast at this
      calc a i = (((r : K) * (c i : K) + (m : K))) * a i := by rw [this]; ring
        _ = (r : K) * ((c i : K) * a i) + (m : K) * a i := by ring
    rw [hai]
    refine Submodule.add_mem _ ?_ ?_
    · exact hsm ((𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i) r _ hmem
    · exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨m, hm, rfl⟩) (ha i)
  exact hi₀ (by rw [← hc i₀, Ideal.Quotient.eq_zero_iff_mem]; exact hcq i₀)

end Primitive



section Assembly

open exteriorPower Matrix

variable [LinearOrder ι]

omit [LinearOrder ι] [Fintype ι] in
open scoped Classical in

theorem NumberField.mixedPiMap_emb {k : ℕ} (y : Fin k → (ι → K)) (c : Fin k → K) :
    mixedPiMap ((Matrix.of y).map (mixedEmbedding K))
        (toMixedPi K (Fin k) (fun i ↦ mixedEmbedding K (c i)))
      = mixedPiEmb K ι (∑ i, c i • y i) := by
  rw [mixedPiMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply,
    mixedPiEmb_apply]
  congr 1
  funext l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

open scoped Classical in

theorem NumberField.det_mixedPiEnd_pos {k : ℕ} {y : Fin k → (ι → K)} (hy : LinearIndependent K y) :
    0 < LinearMap.det (mixedPiEnd ((Matrix.of y).map (mixedEmbedding K))) := by
  rw [det_mixedPiEnd, norm_det_gram]
  obtain ⟨s₀, hs₀⟩ : ∃ s, plucker k ((Matrix.of y).row) s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact exteriorPower.plucker_ne_zero hy (funext hcon)
  refine Finset.prod_pos fun w _ ↦ pow_pos ?_ _
  refine Finset.sum_pos' (fun s _ ↦ by positivity) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  exact pow_pos (w.1.pos hs₀) 2

omit [LinearOrder ι] in
open scoped Classical in

theorem NumberField.mixedPiMap_injective {k : ℕ} (Y : Matrix (Fin k) ι (mixedSpace K))
    (hdet : LinearMap.det (mixedPiEnd Y) ≠ 0) : Function.Injective (mixedPiMap Y) := by
  have hA : Function.Injective (mixedPiEnd Y) := by
    have h1 : IsUnit (mixedPiEnd Y) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 h1)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine hA ?_
  rw [map_zero]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left, ← inner_mixedPiMap Y x v, hx, inner_zero_left]

open Real NumberField.InfinitePlace in
open scoped Classical nonZeroDivisors in

private theorem covolume_of_data {k : ℕ} {V : Submodule K (ι → K)}
    (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal (𝓞 K)⁰ K)
    (hy : LinearIndependent K y) (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hyM : ∀ i, y i ∈ V.integerPoints)
    (hspanY : Submodule.span K (Set.range y) = V) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin k) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
          * V.arakelovMulHeight := by
  classical
  -- the integral Plücker coordinates
  have hint : ∀ i, y i ∈ integralTuples K ι := fun i ↦ (hyM i).2
  choose p hp using fun s ↦ NumberField.exists_plucker_int hint s
  -- a `ℤ`-basis of each fractional ideal, read in the euclidean mixed space
  choose a bi hab hspan_a hcov0 using fun i ↦
    NumberField.exists_idealBasis (Units.mk0 (𝔞 i) (h𝔞 i))
  have hcov : ∀ i, ZLattice.covolume (Submodule.span ℤ (Set.range (bi i)))
      = (FractionalIdeal.absNorm (𝔞 i) : ℝ)
        * (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K| := fun i ↦ by
    simpa using hcov0 i
  have ha𝔞 : ∀ i j, a i j ∈ 𝔞 i := fun i j ↦
    (hspan_a i (a i j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  -- the `ℝ`-basis of the euclidean space of `k`-tuples
  set bE : Basis (Fin (finrank ℚ K) × Fin k) ℝ (mixedPi K (Fin k)) :=
    (((Pi.basis (fun i ↦ bi i)).reindex
      ((Equiv.sigmaEquivProd (Fin k) (Fin (finrank ℚ K))).trans (Equiv.prodComm _ _))).map
      (WithLp.linearEquiv 2 ℝ (∀ _ : Fin k, euclidean.mixedSpace K)).symm) with hbEdef
  have hbE : ∀ (j : Fin (finrank ℚ K)) (i : Fin k),
      bE (j, i) = toMixedPi K (Fin k) (Pi.single i ((euclidean.toMixed K) (bi i j))) := by
    intro j i
    rw [hbEdef]
    simp only [Basis.map_apply, Basis.coe_reindex, Function.comp_apply, Equiv.symm_trans_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, toMixedPi_apply]
    refine congrArg _ (_root_.funext fun i' ↦ ?_)
    rcases eq_or_ne i' i with rfl | hne
    · simp
    · simp [Pi.single_eq_of_ne hne]
  -- the integral points are the `ℤ`-span of the products `a i j • y i`
  have haM : ∀ (i : Fin k) (j : Fin (finrank ℚ K)), (a i j) • y i ∈ V.integerPoints :=
    fun i j ↦ smul_mem_integerPoints V hchar (ha𝔞 i j)
  have hZ : V.integerPoints.restrictScalars ℤ
      = Submodule.span ℤ (Set.range (fun q : Fin (finrank ℚ K) × Fin k ↦ (a q.2 q.1) • y q.2)) := by
    refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar z).1 hz
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ j, n j • a i j = c i := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2 (hc i))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.2 q.1, ?_⟩
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      exact haM q.2 q.1
  -- the map attached to the family, and its image
  set Ym : Matrix (Fin k) ι (mixedSpace K) := (Matrix.of y).map (mixedEmbedding K) with hYm
  have hfbE : ∀ (j : Fin (finrank ℚ K)) (i : Fin k),
      mixedPiMap Ym (bE (j, i)) = mixedPiEmb K ι ((a i j) • y i) := by
    intro j i
    have h1 : (fun i' ↦ mixedEmbedding K ((Pi.single i (a i j) : Fin k → K) i'))
        = Pi.single i (mixedEmbedding K (a i j)) := by
      funext i'
      rcases eq_or_ne i' i with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne]
    have h2 : ∑ i', ((Pi.single i (a i j) : Fin k → K) i') • y i' = (a i j) • y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    rw [hbE j i, hab i j, hYm, ← h1, NumberField.mixedPiMap_emb y (Pi.single i (a i j)), h2]
  have hinj : Function.Injective (mixedPiMap Ym) :=
    NumberField.mixedPiMap_injective Ym (ne_of_gt (hYm ▸ NumberField.det_mixedPiEnd_pos hy))
  have hrange : LinearMap.range (mixedPiMap Ym) = V.mixedSpan := by
    refine le_antisymm ?_ ?_
    · rw [LinearMap.range_eq_map, ← bE.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      obtain ⟨j, i⟩ := q
      rw [hfbE j i]
      exact Submodule.subset_span ⟨(a i j) • y i, V.smul_mem _ (hyM i).1, rfl⟩
    · rw [Submodule.mixedSpan, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (by rw [hspanY]; exact hv)
      exact ⟨toMixedPi K (Fin k) (fun i ↦ mixedEmbedding K (c i)),
        NumberField.mixedPiMap_emb y c⟩
  set e : mixedPi K (Fin k) ≃ₗ[ℝ] ↥V.mixedSpan :=
    (LinearEquiv.ofInjective (mixedPiMap Ym) hinj).trans (LinearEquiv.ofEq _ _ hrange) with he
  have hbWcoe : ∀ q, (((bE.map e) q : ↥V.mixedSpan) : mixedPi K ι) = mixedPiMap Ym (bE q) := by
    intro q
    rw [Basis.map_apply, he]
    rfl
  have hLmap : Submodule.map ((V.mixedSpan.subtype).restrictScalars ℤ) V.mixedLattice
      = Submodule.span ℤ (Set.range (fun q ↦ (((bE.map e) q : ↥V.mixedSpan) : mixedPi K ι))) := by
    rw [Submodule.mixedLattice, Submodule.map_comap_eq_self, hZ, Submodule.map_span,
      ← Set.range_comp]
    · refine congrArg _ (congrArg Set.range (_root_.funext fun q ↦ ?_))
      obtain ⟨j, i⟩ := q
      rw [Function.comp_apply, hbWcoe (j, i), hfbE j i]
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨_, Submodule.subset_span ⟨z, hz.1, rfl⟩⟩, rfl⟩
  have hL : V.mixedLattice = Submodule.span ℤ (Set.range (bE.map e)) := by
    refine Submodule.map_injective_of_injective
      (f := (V.mixedSpan.subtype).restrictScalars ℤ) (Submodule.injective_subtype _) ?_
    rw [hLmap, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨bE.map e, hL, ?_⟩
  -- the squared covolume
  have hsq : ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) ^ 2
      = LinearMap.det (mixedPiEnd Ym)
        * (Matrix.of fun q q' ↦ inner ℝ (bE q) (bE q')).det :=
    ZLattice.covolume_sq_eq_det_gram_comp _ ((bE.map e).restrictScalars ℤ) (mixedPiMap Ym)
      (mixedPiEnd Ym) bE (inner_mixedPiMap Ym) (fun q ↦ by
        rw [Basis.restrictScalars_apply]; exact hbWcoe q)
  -- the Gram determinant of the product basis
  have hgram : (Matrix.of fun q q' ↦ inner ℝ (bE q) (bE q')).det
      = ∏ i, ((FractionalIdeal.absNorm (𝔞 i) : ℝ)
          * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|)) ^ 2 := by
    rw [NumberField.det_gram_pi bi (fun q ↦ bE q) (fun j i ↦ hbE j i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← hcov i, ZLattice.covolume_sq_eq_det_gram _ ((bi i).restrictScalars ℤ)]
    exact congrArg Matrix.det (Matrix.ext fun j j' ↦ by simp [Basis.restrictScalars_apply])
  -- the archimedean factor
  have hdet : LinearMap.det (mixedPiEnd Ym)
      = ∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ w.mult := by
    rw [hYm, det_mixedPiEnd, norm_det_gram (Matrix.of y)]
    rfl
  -- the finite factor
  have hplk0 : plucker k y ≠ 0 := exteriorPower.plucker_ne_zero hy
  have hpne : ∃ s, p s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hplk0 (_root_.funext fun s ↦ ?_)
    rw [← hp s, hcon s]
    simp
  have hnorm : (∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
      = ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ))⁻¹ := by
    have h := congrArg FractionalIdeal.absNorm
      (Submodule.prod_mul_plucker_eq_one V hy h𝔞 hchar hp)
    rw [map_mul, map_prod, FractionalIdeal.coeIdeal_absNorm, map_one] at h
    have h2 : (∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
        * ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ)) = 1 := by
      exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℝ)) h
    have hne : ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ)) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at h2
      exact zero_ne_one h2
    field_simp at h2 ⊢
    linarith [h2]
  have hH : V.arakelovMulHeight
      = (∏ w : NumberField.InfinitePlace K,
          (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ (w.mult / 2 : ℝ))
        * ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ))⁻¹ := by
    rw [← hspanY, Submodule.arakelovMulHeight_span_range hy,
      NumberField.arakelovMulHeight_eq hplk0]
    congr 1
    rw [← NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm hpne]
    exact finprod_congr fun v ↦ by simp only [hp]
  -- squaring the archimedean factor
  have hA2 : (∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ (w.mult / 2 : ℝ)) ^ 2
      = ∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ w.mult := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hx : (0 : ℝ) ≤ ∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ sq_nonneg _
    rw [← Real.rpow_natCast ((∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2)
        ^ ((w.mult : ℝ) / 2)) 2, ← Real.rpow_mul hx, ← Real.rpow_natCast _ w.mult]
    congr 1
    push_cast
    ring
  -- the product of the ideal norms
  have hp2 : ∏ i : Fin k, ((FractionalIdeal.absNorm (𝔞 i) : ℝ)
        * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|)) ^ 2
      = ((∏ i : Fin k, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
          * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k) ^ 2 := by
    rw [Finset.prod_pow]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- both sides have the same square
  have hsq2 : ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) ^ 2
      = (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
          * V.arakelovMulHeight) ^ 2 := by
    rw [hsq, hdet, hgram, hp2, hH, hnorm, ← hA2]
    ring
  have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
      * V.arakelovMulHeight := by
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) _)
      V.arakelovMulHeight_pos.le
  have hcovnn : 0 ≤ ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) :=
    (ZLattice.covolume_pos _ MeasureTheory.volume).le
  rw [← Real.sqrt_sq hcovnn, hsq2, Real.sqrt_sq hnn]

open scoped Classical in
private theorem exists_lattice_basis (V : Submodule K (ι → K)) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin (finrank K V)) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
            * √|NumberField.discr K|) ^ finrank K V * V.arakelovMulHeight := by
  obtain ⟨y, 𝔞, hy, h𝔞, hyM, hchar⟩ := V.exists_pseudoBasis_integerPoints
  have hle : Submodule.span K (Set.range y) ≤ V :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hyM i).1)
  have hrk : finrank K ↥(Submodule.span K (Set.range y)) = finrank K V := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  exact covolume_of_data y 𝔞 hy h𝔞 hchar hyM (Submodule.eq_of_le_of_finrank_eq hle hrk)

section Finiteness

omit [Fintype ι]

variable [Finite ι]

open scoped Classical in
theorem Submodule.mixedLattice_eq_span (V : Submodule K (ι → K)) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin (finrank K V)) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL, -⟩ := exists_lattice_basis V
  exact ⟨b, hL⟩

open scoped Classical in
instance instDiscreteTopologyMixedLattice (V : Submodule K (ι → K)) :
    DiscreteTopology V.mixedLattice := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL⟩ := V.mixedLattice_eq_span
  rw [hL]
  infer_instance

open scoped Classical in
instance instIsZLatticeMixedLattice (V : Submodule K (ι → K)) :
    IsZLattice ℝ V.mixedLattice := by
  constructor
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL⟩ := V.mixedLattice_eq_span
  rw [hL]
  exact ZSpan.span_top b

open scoped Classical in

theorem Submodule.finrank_mixedSpan (V : Submodule K (ι → K)) :
    finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := by
  obtain ⟨b, -⟩ := V.mixedLattice_eq_span
  simpa using finrank_eq_card_basis b

end Finiteness

open scoped Classical in

theorem Submodule.covolume_mixedLattice (V : Submodule K (ι → K)) :
    ZLattice.covolume V.mixedLattice
      = ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
          * √|NumberField.discr K|) ^ finrank K V * V.arakelovMulHeight := by
  obtain ⟨b, hL, hcov⟩ := exists_lattice_basis V
  rw [hL, hcov]

end Assembly



namespace NumberField.mixedEmbedding

open _root_.Module NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

open scoped Classical in

theorem finprod_finitePlace_le_one {x : ι → K} (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ 1 := by
  choose z hz using hint
  have hzne : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (_root_.funext fun i ↦ by rw [← hz i, hcon i]; simp)
  have heq : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
      = ∏ᶠ v : FinitePlace K, ⨆ i, v ((z i : K)) :=
    finprod_congr fun v ↦ iSup_congr fun i ↦ by rw [hz i]
  rw [heq, NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm hzne]
  have hI : Ideal.span (Set.range z) ≠ (⊥ : Ideal (𝓞 K)) := by
    obtain ⟨i, hi⟩ := hzne
    exact fun h ↦ hi ((Ideal.span_eq_bot.1 h) (z i) ⟨i, rfl⟩)
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span (Set.range z)) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h ↦ hI (Ideal.absNorm_eq_zero_iff.1 h))
  rw [inv_le_one_iff₀]
  exact Or.inr h1

omit [Finite ι] in
open scoped Classical in

theorem mem_mixedLattice_iff (V : Submodule K (ι → K)) {y : ↥V.mixedSpan} :
    y ∈ V.mixedLattice ↔ ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = (y : mixedPi K ι) := by
  rw [Submodule.mixedLattice, Submodule.mem_comap, Submodule.mem_map]
  simp

end NumberField.mixedEmbedding


end

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/MixedBall.lean
section




section

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*)


abbrev mixedIndex : Type _ :=
  ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × (κ ⊕ κ))


def toMixedTuple : (mixedIndex K κ → ℝ) ≃ₗ[ℝ] (κ → mixedSpace K) where
  toFun c := fun j ↦ (fun w ↦ c (.inl (w, j)),
    fun w ↦ ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩)
  invFun u := Sum.elim (fun p ↦ (u p.2).1 p.1)
    (fun q ↦ Sum.elim (fun j ↦ ((u j).2 q.1).re) (fun j ↦ ((u j).2 q.1).im) q.2)
  map_add' _ _ := rfl
  map_smul' r c := by
    ext j
    · rfl
    · simp [Complex.ext_iff, Complex.real_smul]
  left_inv c := by
    ext idx
    rcases idx with p | ⟨w, j | j⟩ <;> rfl
  right_inv u := by
    ext j
    · rfl
    · rfl

variable {K κ}

open scoped Classical in
theorem mixedTrace_star_mul_toMixedTuple (c c' : mixedIndex K κ → ℝ) (j : κ) :
    mixedTrace K (star ((toMixedTuple K κ c) j) * ((toMixedTuple K κ c') j))
      = (∑ w : {w : InfinitePlace K // IsReal w}, c (.inl (w, j)) * c' (.inl (w, j)))
        + ∑ w : {w : InfinitePlace K // IsComplex w},
            (c (.inr (w, .inl j)) * c' (.inr (w, .inl j))
              + c (.inr (w, .inr j)) * c' (.inr (w, .inr j))) := by
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : (star ((toMixedTuple K κ) c j) * (toMixedTuple K κ) c' j).2 w
      = (starRingEnd ℂ) ⟨c (.inr (w, .inl j)), c (.inr (w, .inr j))⟩ *
        ⟨c' (.inr (w, .inl j)), c' (.inr (w, .inr j))⟩ := rfl
  rw [h1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

variable [Fintype κ]

open scoped Classical in
theorem inner_toMixedPi_toMixedTuple (c c' : mixedIndex K κ → ℝ) :
    inner ℝ (toMixedPi K κ (toMixedTuple K κ c)) (toMixedPi K κ (toMixedTuple K κ c'))
      = ∑ idx, c idx * c' idx := by
  rw [inner_toMixedPi]
  simp only [mixedTrace_star_mul_toMixedTuple]
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]; exact Finset.sum_comm
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib]

variable (K κ)

open scoped Classical in

noncomputable def mixedPiIsometry :
    EuclideanSpace ℝ (mixedIndex K κ) ≃ₗᵢ[ℝ] mixedPi K κ :=
  LinearEquiv.isometryOfInner
    (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
      (toMixedPi K κ))
    (fun x y ↦ by
      rw [show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) x
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp x)) from rfl,
        show (((WithLp.linearEquiv 2 ℝ (mixedIndex K κ → ℝ)).trans (toMixedTuple K κ)).trans
            (toMixedPi K κ)) y
          = toMixedPi K κ (toMixedTuple K κ (WithLp.ofLp y)) from rfl,
        inner_toMixedPi_toMixedTuple, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change WithLp.ofLp x i * WithLp.ofLp y i = inner ℝ (WithLp.ofLp x i) (WithLp.ofLp y i)
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])





end NumberField.mixedEmbedding

namespace MeasureTheory



end MeasureTheory

namespace MeasureTheory

open Metric

theorem EuclideanSpace.sq_norm_toLp {α : Type*} [Fintype α] (a : α → ℝ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ α)‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

theorem EuclideanSpace.sq_norm_toLp_complex {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ α)‖ ^ 2 = ∑ j, Complex.normSq (z j) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm]









end MeasureTheory

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]

open scoped Classical in

noncomputable def realPart (w : {w : InfinitePlace K // IsReal w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℝ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

noncomputable def complexPart (w : {w : InfinitePlace K // IsComplex w}) :
    mixedPi K κ →ₗ[ℝ] EuclideanSpace ℂ κ where
  toFun x := WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype κ] in
open scoped Classical in
theorem realPart_apply (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    realPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).1 w) := rfl

omit [Fintype κ] in
open scoped Classical in
theorem complexPart_apply (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    complexPart K κ w x = WithLp.toLp 2 (fun j ↦ (((toMixedPi K κ).symm x) j).2 w) := rfl



variable {K κ}










open scoped Classical in
theorem realPart_mixedPiIsometry (w : {w : InfinitePlace K // IsReal w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    realPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ WithLp.ofLp c (.inl (w, j))) := rfl

open scoped Classical in
theorem complexPart_mixedPiIsometry (w : {w : InfinitePlace K // IsComplex w})
    (c : EuclideanSpace ℝ (mixedIndex K κ)) :
    complexPart K κ w (mixedPiIsometry K κ c)
      = WithLp.toLp 2 (fun j ↦ (⟨WithLp.ofLp c (.inr (w, .inl j)),
          WithLp.ofLp c (.inr (w, .inr j))⟩ : ℂ)) := rfl

open scoped Classical in
theorem norm_sq_mixedPi (x : mixedPi K κ) :
    ‖x‖ ^ 2 = (∑ w, ‖realPart K κ w x‖ ^ 2) + ∑ w, ‖complexPart K κ w x‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (mixedPiIsometry K κ).surjective x
  rw [(mixedPiIsometry K κ).norm_map]
  rw [show ‖c‖ ^ 2 = ∑ idx, (WithLp.ofLp c idx) ^ 2 by
    rw [← EuclideanSpace.sq_norm_toLp (WithLp.ofLp c), WithLp.toLp_ofLp]]
  simp only [realPart_mixedPiIsometry, complexPart_mixedPiIsometry,
    EuclideanSpace.sq_norm_toLp, EuclideanSpace.sq_norm_toLp_complex, Complex.normSq_mk]
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring













end NumberField.mixedEmbedding

namespace Matrix

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {ι : Type*} [Fintype ι]









end Matrix

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}

















end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace Matrix

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] {k : ℕ}



























end NumberField.mixedEmbedding

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module ArithmeticHeights/MixedCube.lean
section




section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace

variable (K : Type*) [Field K] [NumberField K] (κ : Type*) [Fintype κ]


def mixedBlock : mixedIndex K κ →
    ({w : InfinitePlace K // IsReal w} × κ) ⊕ ({w : InfinitePlace K // IsComplex w} × κ) :=
  Sum.elim Sum.inl fun q ↦ Sum.inr (q.1, Sum.elim id id q.2)

variable {K κ}

omit [Fintype κ] in

def realBlockEquiv (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Sum.inl (w, j), rfl⟩
  left_inv := by
    rintro ⟨idx | idx, hidx⟩
    · refine Subtype.ext ?_
      simpa [mixedBlock] using hidx.symm
    · simp [mixedBlock] at hidx
  right_inv _ := rfl

omit [Fintype κ] in

def complexBlockEquiv (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ≃ (Unit ⊕ Unit) where
  toFun a :=
    Sum.elim (fun _ ↦ Sum.inl ())
      (fun q ↦ Sum.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr ()) q.2) a.1
  invFun := Sum.elim (fun _ ↦ ⟨Sum.inr (w, Sum.inl j), rfl⟩)
    fun _ ↦ ⟨Sum.inr (w, Sum.inr j), rfl⟩
  left_inv := by
    rintro ⟨idx | ⟨w', s | s⟩, hidx⟩
    · simp [mixedBlock] at hidx
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inl,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
    · refine Subtype.ext ?_
      simp only [mixedBlock, Sum.elim_inr, Sum.inr.injEq, Prod.mk.injEq, Sum.elim_inr,
        id_eq] at hidx
      simp [hidx.1, hidx.2]
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl


open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} = 1 := by
  rw [Fintype.card_congr (realBlockEquiv w j), Fintype.card_punit]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem card_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}] :
    Fintype.card {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} = 2 := by
  rw [Fintype.card_congr (complexBlockEquiv w j)]
  simp

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_realBlock (w : {w : InfinitePlace K // IsReal w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}, f idx
      = f (Sum.inl (w, j)) := by
  rw [← Equiv.sum_comp (realBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)} ↦ f idx)]
  simp [realBlockEquiv]

open scoped Classical in
omit [Fintype κ] [NumberField K] in
theorem sum_complexBlock (w : {w : InfinitePlace K // IsComplex w}) (j : κ)
    [Fintype {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}]
    (f : mixedIndex K κ → ℝ) :
    ∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}, f idx
      = f (Sum.inr (w, Sum.inl j)) + f (Sum.inr (w, Sum.inr j)) := by
  rw [← Equiv.sum_comp (complexBlockEquiv w j).symm
    (fun idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)} ↦ f idx)]
  simp [complexBlockEquiv]

variable (K κ)

open scoped Classical in

noncomputable def realCoord (w : {w : InfinitePlace K // IsReal w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℝ where
  toFun x := realPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

noncomputable def complexCoord (w : {w : InfinitePlace K // IsComplex w}) (j : κ) :
    mixedPi K κ →ₗ[ℝ] ℂ where
  toFun x := complexPart K κ w x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in

def mixedCube : Set (mixedPi K κ) :=
  (⋂ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      realCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 1)) ∩
    ⋂ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      complexCoord K κ w j ⁻¹' Metric.closedBall 0 (ballRadius 2)

variable {K κ}

open scoped Classical in
omit [Fintype κ] in
theorem mem_mixedCube {x : mixedPi K κ} :
    x ∈ mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ ballRadius 2 := by
  simp [mixedCube, Real.norm_eq_abs]

private theorem sq_norm_complex_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]; ring

open scoped Classical in
theorem preimage_mixedCube_mixedPiIsometry :
    (mixedPiIsometry K κ) ⁻¹' mixedCube K κ = prodBall (mixedBlock K κ) := by
  ext c
  have hR : ∀ (w : {w : InfinitePlace K // IsReal w}) (j : κ),
      (|realCoord K κ w j (mixedPiIsometry K κ c)| ≤ ballRadius 1)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inl (w, j)}) ^ 2) := by
    intro w j
    rw [card_realBlock, sum_realBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_le_sq_iff_abs_le (ballRadius_pos 1).le]
    rfl
  have hC : ∀ (w : {w : InfinitePlace K // IsComplex w}) (j : κ),
      (‖complexCoord K κ w j (mixedPiIsometry K κ c)‖ ≤ ballRadius 2)
        ↔ (∑ idx : {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)},
              WithLp.ofLp c ↑idx ^ 2
            ≤ ballRadius (Fintype.card
                {idx : mixedIndex K κ // mixedBlock K κ idx = Sum.inr (w, j)}) ^ 2) := by
    intro w j
    rw [card_complexBlock, sum_complexBlock w j (fun idx ↦ WithLp.ofLp c idx ^ 2),
      ← sq_norm_complex_mk, sq_le_sq_iff_abs_le (ballRadius_pos 2).le, abs_norm]
    rfl
  rw [Set.mem_preimage, mem_mixedCube]
  change _ ↔ ∀ k, _
  rw [Sum.forall]
  refine and_congr ?_ ?_
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hR w j
  · rw [Prod.forall]
    exact forall_congr' fun w ↦ forall_congr' fun j ↦ hC w j


open scoped Classical in
theorem sq_norm_realPart (w : {w : InfinitePlace K // IsReal w}) (x : mixedPi K κ) :
    ‖realPart K κ w x‖ ^ 2 = ∑ j, realCoord K κ w j x ^ 2 := by
  rw [realPart_apply, EuclideanSpace.sq_norm_toLp]
  rfl

open scoped Classical in
theorem sq_norm_complexPart (w : {w : InfinitePlace K // IsComplex w}) (x : mixedPi K κ) :
    ‖complexPart K κ w x‖ ^ 2 = ∑ j, ‖complexCoord K κ w j x‖ ^ 2 := by
  rw [complexPart_apply, EuclideanSpace.sq_norm_toLp_complex]
  exact Finset.sum_congr rfl fun j _ ↦ (Complex.sq_norm _).symm

open scoped Classical in
omit [Fintype κ] in
theorem convex_mixedCube : Convex ℝ (mixedCube K κ) := by
  refine Convex.inter (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
    (convex_iInter fun w ↦ convex_iInter fun j ↦ ?_)
  · exact (convex_closedBall _ _).linear_preimage (realCoord K κ w j)
  · exact (convex_closedBall _ _).linear_preimage (complexCoord K κ w j)

open scoped Classical in
omit [Fintype κ] in
theorem neg_mem_mixedCube {x : mixedPi K κ} (hx : x ∈ mixedCube K κ) : -x ∈ mixedCube K κ := by
  rw [mem_mixedCube] at hx ⊢
  simpa using hx

open scoped Classical in
omit [Fintype κ] in
theorem isClosed_mixedCube [Finite κ] : IsClosed (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine IsClosed.inter (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun w ↦ isClosed_iInter fun j ↦ ?_)
  · exact Metric.isClosed_closedBall.preimage
      (realCoord K κ w j).continuous_of_finiteDimensional
  · exact Metric.isClosed_closedBall.preimage
      (complexCoord K κ w j).continuous_of_finiteDimensional

open scoped Classical in
omit [Fintype κ] in
theorem isBounded_mixedCube [Finite κ] : Bornology.IsBounded (mixedCube K κ) := by
  let _i : Fintype κ := Fintype.ofFinite κ
  rw [Metric.isBounded_iff_subset_closedBall 0]
  set c : ℝ := max (ballRadius 1) (ballRadius 2) with hc
  have hc0 : 0 ≤ c := le_trans (ballRadius_pos 1).le (le_max_left _ _)
  set R : ℝ := Real.sqrt
    (((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) * Fintype.card κ * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, ← abs_norm, ← sq_le_sq_iff_abs_le hR0]
  rw [mem_mixedCube] at hx
  have h1 : ∀ w, ‖realPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_realPart]
    calc ∑ j, realCoord K κ w j x ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hx.1 w j).trans (le_max_left _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  have h2 : ∀ w, ‖complexPart K κ w x‖ ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
    intro w
    rw [sq_norm_complexPart]
    calc ∑ j, ‖complexCoord K κ w j x‖ ^ 2 ≤ ∑ _j : κ, c ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) ((hx.2 w j).trans (le_max_right _ _)) 2
      _ = (Fintype.card κ : ℝ) * c ^ 2 := by simp
  rw [hRsq, norm_sq_mixedPi]
  have e1 : ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
      ≤ (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsReal w}, ‖realPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsReal w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h1 w
      _ = (nrRealPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrRealPlaces, mul_comm]
  have e2 : ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
      ≤ (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
    calc ∑ w : {w : InfinitePlace K // IsComplex w}, ‖complexPart K κ w x‖ ^ 2
        ≤ ∑ _w : {w : InfinitePlace K // IsComplex w}, (Fintype.card κ : ℝ) * c ^ 2 :=
          Finset.sum_le_sum fun w _ ↦ h2 w
      _ = (nrComplexPlaces K : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2) := by
          simp [nrComplexPlaces, mul_comm]
  push_cast
  nlinarith [e1, e2]

open scoped Classical in
omit [Fintype κ] in
theorem interior_mixedCube_nonempty [Finite κ] : (interior (mixedCube K κ)).Nonempty := by
  let _i : Fintype κ := Fintype.ofFinite κ
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine Filter.inter_mem (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
    (Filter.iInter_mem.2 fun w ↦ Filter.iInter_mem.2 fun j ↦ ?_)
  · refine (realCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℝ) (ballRadius_pos 1)
  · refine (complexCoord K κ w j).continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact Metric.closedBall_mem_nhds (0 : ℂ) (ballRadius_pos 2)



open scoped Classical in

theorem hasSliceBound_mixedCube :
    HasSliceBound (volume : Measure (mixedPi K κ)) gaussDensity (mixedCube K κ) := by
  have hmp : MeasurePreserving ((mixedPiIsometry K κ).symm) (volume : Measure (mixedPi K κ))
      (volume : Measure (EuclideanSpace ℝ (mixedIndex K κ))) :=
    LinearIsometryEquiv.measurePreserving _
  have h := HasSliceBound.of_measurePreserving (mixedPiIsometry K κ).symm.toLinearEquiv hmp
    (mixedPiIsometry K κ).continuous.measurable measurable_gaussDensity
    (measurableSet_prodBall (mixedBlock K κ)) (hasSliceBound_prodBall (mixedBlock K κ))
  have hdens : (fun x : mixedPi K κ ↦ gaussDensity ((mixedPiIsometry K κ).symm.toLinearEquiv x))
      = gaussDensity := by
    funext x
    rw [gaussDensity_def, gaussDensity_def,
      show ((mixedPiIsometry K κ).symm.toLinearEquiv) x = (mixedPiIsometry K κ).symm x from rfl,
      (mixedPiIsometry K κ).symm.norm_map]
  have hset : ((mixedPiIsometry K κ).symm.toLinearEquiv) ⁻¹' prodBall (mixedBlock K κ)
      = mixedCube K κ := by
    rw [← preimage_mixedCube_mixedPiIsometry, Set.preimage_preimage]
    simp
  rw [hdens, hset] at h
  exact h

open scoped Classical in

theorem one_le_volume_preimage_mixedCube (V : Submodule ℝ (mixedPi K κ)) :
    1 ≤ volume {y : V | (y : mixedPi K κ) ∈ mixedCube K κ} :=
  one_le_volume_subtype_mem (E := mixedPi K κ) (Q := mixedCube K κ)
    isClosed_mixedCube.measurableSet convex_mixedCube
    (fun _ hx ↦ neg_mem_mixedCube hx) hasSliceBound_mixedCube V


open scoped Classical in
omit [Fintype κ] in
theorem mem_smul_mixedCube {r : ℝ} (hr : 0 < r) {x : mixedPi K κ} :
    x ∈ r • mixedCube K κ ↔ (∀ w j, |realCoord K κ w j x| ≤ r * ballRadius 1) ∧
      ∀ w j, ‖complexCoord K κ w j x‖ ≤ r * ballRadius 2 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_mixedCube]
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, _root_.norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
end NumberField.mixedEmbedding

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/BombieriVaalerMaxNorm.lean
section




section

open scoped Real

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

open scoped Classical in
omit [Fintype ι] in
theorem abs_realCoord_mixedPiEmb (w : {w : InfinitePlace K // IsReal w}) (x : ι → K) (j : ι) :
    |realCoord K ι w j (mixedPiEmb K ι x)| = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : realCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).1 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).1 w‖ := by
    rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
  rw [hval, hs, hw, Real.norm_eq_abs]

open scoped Classical in
omit [Fintype ι] in
theorem norm_complexCoord_mixedPiEmb (w : {w : InfinitePlace K // IsComplex w}) (x : ι → K)
    (j : ι) : ‖complexCoord K ι w j (mixedPiEmb K ι x)‖ = w.1 (x j) := by
  have hs : (toMixedPi K ι).symm (mixedPiEmb K ι x) = fun l ↦ mixedEmbedding K (x l) := by
    rw [mixedPiEmb_apply]
    exact (toMixedPi K ι).symm_apply_apply _
  have hval : complexCoord K ι w j (mixedPiEmb K ι x)
      = (((toMixedPi K ι).symm (mixedPiEmb K ι x)) j).2 w := rfl
  have hw : w.1 (x j) = ‖(mixedEmbedding K (x j)).2 w‖ := by
    rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
  rw [hval, hs, hw]

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isReal {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsReal w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 1 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 1).le)
  rw [← abs_realCoord_mixedPiEmb w x j]
  exact hmem.1 w j

open scoped Classical in
omit [Fintype ι] in
theorem iSup_le_of_mem_smul_mixedCube_isComplex {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) (w : {w : InfinitePlace K // IsComplex w}) :
    (⨆ j, w.1 (x j)) ≤ r * ballRadius 2 := by
  rw [mem_smul_mixedCube hr] at hmem
  refine Real.iSup_le (fun j ↦ ?_) (mul_nonneg hr.le (ballRadius_pos 2).le)
  rw [← norm_complexCoord_mixedPiEmb w x j]
  exact hmem.2 w j

omit [Fintype ι] in
open scoped Classical in

theorem mulHeight_le_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ (r * ballRadius 1) ^ nrRealPlaces K
      * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
  have hb1 : (0 : ℝ) ≤ r * ballRadius 1 := mul_nonneg hr.le (ballRadius_pos 1).le
  have hb2 : (0 : ℝ) ≤ r * ballRadius 2 := mul_nonneg hr.le (ballRadius_pos 2).le
  have harch : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      ≤ (r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (InfinitePlace K))
      (fun v ↦ v.IsReal)]
    refine mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _)
      (by positivity)
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ v.IsReal), (r * ballRadius 1) := by
            refine Finset.prod_le_prod
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            rw [show v.mult = 1 from mult_isReal ⟨v, hv.2⟩, pow_one]
            exact iSup_le_of_mem_smul_mixedCube_isReal hr hmem ⟨v, hv.2⟩
        _ = (r * ballRadius 1) ^ nrRealPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
    · calc ∏ v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              (⨆ i, v (x i)) ^ v.mult
          ≤ ∏ _v ∈ Finset.univ.filter (fun v : InfinitePlace K ↦ ¬ v.IsReal),
              ((r * ballRadius 2) ^ 2) := by
            refine Finset.prod_le_prod
              (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _) fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            have hc : v.IsComplex := not_isReal_iff_isComplex.1 hv.2
            rw [show v.mult = 2 from mult_isComplex ⟨v, hc⟩]
            exact pow_le_pow_left₀ (Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
              (iSup_le_of_mem_smul_mixedCube_isComplex hr hmem ⟨v, hc⟩) 2
        _ = ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K := by
            rw [Finset.prod_const, ← Fintype.card_subtype]
            congr 1
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_isReal_iff_isComplex)
  have hfin := finprod_finitePlace_le_one hx hint
  have hfin0 : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  have harch0 : 0 ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
    Finset.prod_nonneg fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg _ _) _
  rw [NumberField.mulHeight_eq hx]
  calc (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)
      ≤ ((r * ballRadius 1) ^ nrRealPlaces K * ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K) * 1 :=
        mul_le_mul harch hfin hfin0 (by positivity)
    _ = _ := mul_one _

end NumberField.mixedEmbedding

namespace NumberField.mixedEmbedding

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
open scoped Classical in
theorem mulHeight_le_pow_of_mem_smul_mixedCube [Finite ι] {r : ℝ} (hr : 0 < r) {x : ι → K}
    (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l)
    (hmem : mixedPiEmb K ι x ∈ r • mixedCube K ι) :
    Height.mulHeight x ≤ ((2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K)
      * r ^ finrank ℚ K := by
  refine (mulHeight_le_of_mem_smul_mixedCube hr hx hint hmem).trans (le_of_eq ?_)
  have hb2 : (ballRadius 2) ^ 2 = (π : ℝ)⁻¹ := by
    rw [ballRadius_two, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le, inv_eq_one_div]
  have e1 : (r * ballRadius 1) ^ nrRealPlaces K
      = (2 : ℝ)⁻¹ ^ nrRealPlaces K * r ^ nrRealPlaces K := by
    rw [ballRadius_one, mul_pow, one_div]; ring
  have e2 : ((r * ballRadius 2) ^ 2) ^ nrComplexPlaces K
      = (π : ℝ)⁻¹ ^ nrComplexPlaces K * r ^ (2 * nrComplexPlaces K) := by
    rw [mul_pow, hb2, mul_pow, ← pow_mul]; ring
  rw [e1, e2, ← InfinitePlace.card_add_two_mul_card_eq_rank K, pow_add]
  ring

section Span

variable [LinearOrder ι] (V : Submodule K (ι → K))

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem convex_preimage_mixedCube :
    Convex ℝ ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  convex_mixedCube.linear_preimage (V.mixedSpan.subtype)

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem neg_mem_preimage_mixedCube {x : ↥V.mixedSpan}
    (hx : x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :
    -x ∈ (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι := by
  simpa using neg_mem_mixedCube hx

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isClosed_preimage_mixedCube [Finite ι] :
    IsClosed ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) :=
  isClosed_mixedCube.preimage continuous_subtype_val

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem isBounded_preimage_mixedCube [Finite ι] :
    Bornology.IsBounded ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : mixedPi K ι)).1 (isBounded_mixedCube (K := K))
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨M, fun x hx ↦ ?_⟩
  have h := hM hx
  rw [mem_closedBall_zero_iff] at h ⊢
  exact h

omit [Fintype ι] [LinearOrder ι] in
open scoped Classical in
theorem interior_preimage_mixedCube_nonempty [Finite ι] :
    (interior ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).Nonempty := by
  let _i : Fintype ι := Fintype.ofFinite ι
  refine ⟨0, ?_⟩
  rw [mem_interior_iff_mem_nhds]
  refine continuous_subtype_val.continuousAt.preimage_mem_nhds ?_
  exact convex_mixedCube.mem_nhds_zero_of_symmetric (fun x hx ↦ neg_mem_mixedCube hx)
    interior_mixedCube_nonempty

open scoped Classical in

theorem prod_successiveMinimum_mixedCube_le :
    (∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
        ZLattice.successiveMinimum V.mixedLattice
          ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i)
      ≤ (2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight) := by
  have hmink := ZLattice.prod_successiveMinimum_mul_measure_le V.mixedLattice volume
    (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
    (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
  rw [V.finrank_mixedSpan, Submodule.covolume_mixedLattice] at hmink
  have hfinite : volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) ≠ ⊤ :=
    (isBounded_preimage_mixedCube V).measure_lt_top.ne
  have hvol1 : (1 : ℝ)
      ≤ (volume ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι)).toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hfinite (one_le_volume_preimage_mixedCube _)
  have hprod0 : 0 ≤ ∏ i ∈ Finset.range (finrank ℚ K * finrank K V),
      ZLattice.successiveMinimum V.mixedLattice
        ((Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι) i :=
    Finset.prod_nonneg fun i hi ↦ (ZLattice.successiveMinimum_pos V.mixedLattice
      (convex_preimage_mixedCube V) (fun x hx ↦ neg_mem_preimage_mixedCube V hx)
      (interior_preimage_mixedCube_nonempty V) (isBounded_preimage_mixedCube V)
      (by rw [V.finrank_mixedSpan]; exact Finset.mem_range.1 hi)).le
  refine le_trans ?_ hmink
  nlinarith [hprod0, hvol1]

end Span

end NumberField.mixedEmbedding
namespace NumberField

open _root_.Module MeasureTheory NumberField NumberField.InfinitePlace Matrix
open NumberField.mixedEmbedding
open scoped Pointwise

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

section Main

variable [LinearOrder ι] (V : Submodule K (ι → K))

open scoped Classical in

theorem exists_basis_prod_mulHeight_le :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, Height.mulHeight (x l))
        ≤ (2 / π) ^ (finrank K V * nrComplexPlaces K)
            * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
  set B : Set ↥V.mixedSpan := (Subtype.val : ↥V.mixedSpan → mixedPi K ι) ⁻¹' mixedCube K ι with hB
  have hconv := convex_preimage_mixedCube V
  have hsymm : ∀ z ∈ B, -z ∈ B := fun z hz ↦ neg_mem_preimage_mixedCube V hz
  have hintn := interior_preimage_mixedCube_nonempty V
  have hbdd := isBounded_preimage_mixedCube V
  have hcl := isClosed_preimage_mixedCube V
  obtain ⟨v, hvL, hvind, hvmem⟩ :=
    ZLattice.exists_linearIndependent_mem_smul_successiveMinimum V.mixedLattice hconv hsymm hintn
      hbdd hcl
  have hfr : finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := V.finrank_mixedSpan
  set e : Fin (finrank ℚ K * finrank K V) ≃ Fin (finrank ℝ ↥V.mixedSpan) := finCongr hfr.symm
    with he
  have hlift : ∀ j, ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = ((v (e j) : mixedPi K ι)) :=
    fun j ↦ (mem_mixedLattice_iff V).1 (hvL (e j))
  choose x hxmem hxemb using hlift
  set fQ : (ι → K) →ₗ[ℚ] mixedPi K ι := (mixedPiEmb K ι).toAddMonoidHom.toRatLinearMap with hfQ
  have hindR : LinearIndependent ℝ (fQ ∘ x) := by
    have h1 : LinearIndependent ℝ (fun j ↦ v (e j)) := hvind.comp e e.injective
    have h2 : LinearIndependent ℝ (fun j ↦ ((v (e j) : mixedPi K ι))) :=
      h1.map' (V.mixedSpan.subtype) (Submodule.ker_subtype _)
    have hfQapp : ∀ z, fQ z = mixedPiEmb K ι z := fun z ↦ rfl
    simpa only [Function.comp_def, hfQapp, hxemb] using h2
  obtain ⟨s, hsind, hsle⟩ :=
    LinearIndependent.exists_linearIndependent_comp_finrank_mul (F := ℚ) (E := ℝ) fQ hindR
  refine ⟨x ∘ s, hsind, fun l ↦ hxmem _, ?_⟩
  set lam : ℕ → ℝ := ZLattice.successiveMinimum V.mixedLattice B with hlam
  set C : ℝ := (2 : ℝ)⁻¹ ^ nrRealPlaces K * (π : ℝ)⁻¹ ^ nrComplexPlaces K with hC
  have hCpos : 0 < C := by
    have := Real.pi_pos
    positivity
  have hdpos : 0 < finrank ℚ K := Module.finrank_pos
  have hlampos : ∀ i, i < finrank ℚ K * finrank K V → 0 < lam i := fun i hi ↦
    ZLattice.successiveMinimum_pos V.mixedLattice hconv hsymm hintn hbdd (by rw [hfr]; exact hi)
  have hlamnn : ∀ i, 0 ≤ lam i := by
    intro i
    rcases lt_or_ge i (finrank ℚ K * finrank K V) with h | h
    · exact (hlampos i h).le
    · rw [hlam, ZLattice.successiveMinimum_eq_zero_of_le _ _ (by rw [hfr]; exact h)]
  have hlammono : ∀ i j, i ≤ j → j < finrank ℚ K * finrank K V → lam i ≤ lam j :=
    fun i j hij hj ↦
      ZLattice.successiveMinimum_le_of_le hij (by rw [hfr]; exact hj) hconv hsymm hintn
  have hsmulcoe : ∀ (r : ℝ) (z : ↥V.mixedSpan), z ∈ r • B →
      (z : mixedPi K ι) ∈ r • mixedCube K ι := by
    rintro r z ⟨b, hb, rfl⟩
    exact ⟨(b : mixedPi K ι), hb, by simp⟩
  have hheight : ∀ l : Fin (finrank K V),
      Height.mulHeight ((x ∘ s) l) ≤ C * lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
    intro l
    have hsl : (s l).val < finrank ℚ K * finrank K V := (s l).isLt
    have hdl : finrank ℚ K * l.val < finrank ℚ K * finrank K V :=
      (Nat.mul_lt_mul_left hdpos).2 l.isLt
    have hmem : mixedPiEmb K ι (x (s l)) ∈ (lam (s l).val) • mixedCube K ι := by
      have h := hsmulcoe _ _ (hvmem (e (s l)))
      rwa [← hxemb (s l)] at h
    have hintg : ∀ j, ∃ z : 𝓞 K, (z : K) = (x (s l)) j :=
      (Submodule.mem_integerPoints.1 (hxmem (s l))).2
    have h1 : Height.mulHeight (x (s l)) ≤ C * (lam (s l).val) ^ finrank ℚ K :=
      mulHeight_le_pow_of_mem_smul_mixedCube (hlampos _ hsl) (hsind.ne_zero l) hintg hmem
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlampos _ hsl).le (hlammono _ _ (hsle l) hdl) _) hCpos.le
  have key : ∀ (t h : ℝ) (a b k : ℕ),
      ((2 : ℝ)⁻¹ ^ a * (π : ℝ)⁻¹ ^ b) ^ k * ((2 : ℝ) ^ ((a + 2 * b) * k)
          * (((2 : ℝ)⁻¹ ^ b * t) ^ k * h))
        = (2 / π : ℝ) ^ (k * b) * (t ^ k * h) := by
    intro t h a b k
    have hπ : π ≠ 0 := Real.pi_ne_zero
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, div_pow]
    simp only [inv_pow]
    field_simp
    ring
  calc (∏ l, Height.mulHeight ((x ∘ s) l))
      ≤ ∏ l : Fin (finrank K V), C * lam (finrank ℚ K * l.val) ^ finrank ℚ K :=
        Finset.prod_le_prod (fun l _ ↦ (Height.mulHeight_pos _).le) fun l _ ↦ hheight l
    _ = C ^ finrank K V * ∏ l : Fin (finrank K V), lam (finrank ℚ K * l.val) ^ finrank ℚ K := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ C ^ finrank K V * ∏ j ∈ Finset.range (finrank ℚ K * finrank K V), lam j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ lam (finrank ℚ K * i) ^ finrank ℚ K)]
        exact Finset.prod_pow_le_prod_range hlamnn hlammono _ _ le_rfl
    _ ≤ C ^ finrank K V * ((2 : ℝ) ^ (finrank ℚ K * finrank K V)
          * (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|)
              ^ finrank K V * V.arakelovMulHeight)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact prod_successiveMinimum_mixedCube_le V
    _ = (2 / π) ^ (finrank K V * nrComplexPlaces K)
          * (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V * V.arakelovMulHeight) := by
        rw [hC, ← InfinitePlace.card_add_two_mul_card_eq_rank K]
        exact key _ _ _ _ _

open scoped Classical in

theorem exists_basis_prod_absMulHeight_le' :
    ∃ x : Fin (finrank K V) → (ι → K), LinearIndependent K x ∧
      (∀ l, x l ∈ V.integerPoints) ∧
      (∏ l, absMulHeight (x l))
        ≤ (2 / π) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K))
          * V.arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨x, hind, hmem, hle⟩ := exists_basis_prod_mulHeight_le V
  refine ⟨x, hind, hmem, ?_⟩
  have hdne : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
  have hHpos := V.arakelovMulHeight_pos
  have hprod : (∏ l, absMulHeight (x l))
      = (∏ l, Height.mulHeight (x l)) ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [← Real.finsetProd_rpow _ _ (fun l _ ↦ (Height.mulHeight_pos _).le) _]
    exact Finset.prod_congr rfl fun l _ ↦ absMulHeight_eq _
  rw [hprod]
  have hstep := Real.rpow_le_rpow (Finset.prod_nonneg fun l _ ↦ (Height.mulHeight_pos _).le)
    hle (by positivity : (0 : ℝ) ≤ (finrank ℚ K : ℝ)⁻¹)
  refine hstep.trans (le_of_eq ?_)
  have hD : (Real.sqrt |(NumberField.discr K : ℝ)| ^ finrank K V) ^ ((finrank ℚ K : ℝ))⁻¹
      = |(NumberField.discr K : ℝ)| ^ ((finrank K V : ℝ) / (2 * finrank ℚ K)) := by
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (|(NumberField.discr K : ℝ)| ^ (1 / 2 : ℝ)) (finrank K V),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hpi : ((2 / π : ℝ) ^ (finrank K V * nrComplexPlaces K)) ^ ((finrank ℚ K : ℝ))⁻¹
      = (2 / π : ℝ) ^ ((finrank K V * nrComplexPlaces K : ℝ) / finrank ℚ K) := by
    have h0 : (0 : ℝ) ≤ 2 / π := by positivity
    rw [← Real.rpow_natCast (2 / π : ℝ) (finrank K V * nrComplexPlaces K), ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hD, hpi]
  ring




end Main

section Kernel

variable [LinearOrder ι] {m : ℕ}

open scoped Classical in

theorem exists_basis_ker_prod_absMulHeight_le' {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        (2 / π) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K)
          * |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  subst hk
  obtain ⟨x, hind, hmem, hle⟩ :=
    exists_basis_prod_absMulHeight_le' (LinearMap.ker A.mulVecLin)
  have hxV : ∀ l, x l ∈ LinearMap.ker A.mulVecLin :=
    fun l ↦ (Submodule.mem_integerPoints.1 (hmem l)).1
  have hind' : LinearIndependent K (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin))) :=
    LinearIndependent.of_comp (LinearMap.ker A.mulVecLin).subtype hind
  have hsp : Submodule.span K
      (Set.range (fun l ↦ (⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hind', Fintype.card_fin]
  refine ⟨Basis.mk hind' (le_of_eq hsp.symm), ?_, ?_⟩
  · intro l j
    rw [Basis.coe_mk]
    obtain ⟨z, hz⟩ := (Submodule.mem_integerPoints.1 (hmem l)).2 j
    rw [show ((⟨x l, hxV l⟩ : ↥(LinearMap.ker A.mulVecLin)) : ι → K) j = x l j from rfl, ← hz]
    exact z.2
  · rw [Basis.coe_mk, ← Matrix.arakelovMulHeight_ker_mulVecLin A]
    exact hle

open scoped Classical in

theorem exists_basis_ker_prod_absMulHeight_le {μ : Type*} (A : Matrix μ ι K) {k : ℕ}
    (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight (fun j ↦ (b l : ι → K) j)) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le' A hk
  refine ⟨b, hint, hle.trans ?_⟩
  have hpi1 : (2 / π : ℝ) ^ ((k * nrComplexPlaces K : ℝ) / finrank ℚ K) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
      * (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹ :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (Submodule.arakelovMulHeight_pos _).le _)
  rw [mul_assoc]
  exact mul_le_of_le_one_left hpos hpi1

end Kernel


end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/Hadamard.lean
section




section

namespace Matrix

open _root_.Module exteriorPower



section Submatrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}


theorem plucker_row_submatrix {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ R) (f : ι ↪o κ) (s : Set.powersetCard ι q) :
    plucker q (B.submatrix id f).row s
      = plucker q B.row ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
          simp [Set.powersetCard.card_eq s])⟩ := by
  rw [plucker_apply, plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  congr 1
  funext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.row]
  congr 1
  exact congrFun (Finset.orderEmbOfFin_unique _
    (fun x ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ x))
    (f.strictMono.comp (Finset.orderEmbOfFin _ _).strictMono)) j

end Submatrix



section Monotone

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {q : ℕ}


theorem det_mul_transpose_self_submatrix_le {κ : Type*} [Fintype κ] [LinearOrder κ]
    (B : Matrix (Fin q) κ K) (f : ι ↪o κ) :
    ((B.submatrix id f) * (B.submatrix id f)ᵀ).det ≤ (B * Bᵀ).det := by
  classical
  rw [det_mul_transpose_self_eq_sum_sq, det_mul_transpose_self_eq_sum_sq]
  set F : Set.powersetCard ι q → Set.powersetCard κ q := fun s ↦
    ⟨(s : Finset ι).map f.toEmbedding, Set.powersetCard.mem_iff.2 (by
      simp [Set.powersetCard.card_eq s])⟩ with hFdef
  have hF : Function.Injective F := fun s t h ↦
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  calc ∑ s : Set.powersetCard ι q, plucker q (B.submatrix id f).row s ^ 2
      = ∑ s : Set.powersetCard ι q, plucker q B.row (F s) ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_submatrix]
    _ = ∑ t ∈ Finset.image F Finset.univ, plucker q B.row t ^ 2 :=
        (Finset.sum_image (f := fun t ↦ plucker q B.row t ^ 2) fun x _ y _ h ↦ hF h).symm
    _ ≤ ∑ t : Set.powersetCard κ q, plucker q B.row t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _


theorem det_mul_transpose_self_le_det_add (V W : Matrix (Fin q) ι K) :
    (V * Vᵀ).det ≤ (V * Vᵀ + W * Wᵀ).det := by
  set B : Matrix (Fin q) (ι ⊕ₗ ι) K := Matrix.of fun i j ↦ Sum.elim (V i) (W i) (ofLex j) with hB
  have h1 : B.submatrix id (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl)
      Sum.Lex.inl_strictMono) = V := rfl
  have h2 : B * Bᵀ = V * Vᵀ + W * Wᵀ := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      show (∑ c : ι ⊕ₗ ι, B i c * Bᵀ c j) = ∑ c : ι ⊕ ι, B i (toLex c) * Bᵀ (toLex c) j from
        Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
    rfl
  have h := det_mul_transpose_self_submatrix_le B
    (OrderEmbedding.ofStrictMono (⇑toLex ∘ Sum.inl) Sum.Lex.inl_strictMono)
  rwa [h1, h2] at h

end Monotone



section Hadamard

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {p q : ℕ}


theorem det_mul_transpose_self_fromRows_le (A : Matrix (Fin p) ι K) (B : Matrix (Fin q) ι K) :
    ((fromRows A B) * (fromRows A B)ᵀ).det ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rcases eq_or_ne (A * Aᵀ).det 0 with hA | hA
  · -- The first block is degenerate: both sides vanish.
    rw [hA, zero_mul]
    refine le_of_eq ?_
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hA
    have hx : (c ᵥ* A) ᵥ* Aᵀ = 0 := by rw [Matrix.vecMul_vecMul]; exact hc
    have h2 : (c ᵥ* A) ⬝ᵥ (c ᵥ* A) = 0 := by
      nth_rewrite 2 [← Matrix.mulVec_transpose]
      rw [Matrix.dotProduct_mulVec, hx, zero_dotProduct]
    have hcA : c ᵥ* A = 0 := dotProduct_self_eq_zero.1 h2
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim c 0, ?_, ?_⟩
    · exact fun h ↦ hc0 (_root_.funext fun i ↦ congrFun h (Sum.inl i))
    · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_fromRows]
      simp [hcA]
  · -- Project the second block orthogonally to the first.
    have hAu : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 hA
    set X : Matrix (Fin q) (Fin p) K := B * Aᵀ * (A * Aᵀ)⁻¹ with hX
    set B' : Matrix (Fin q) ι K := B - X * A with hB'
    have hXA : X * (A * Aᵀ) = B * Aᵀ := by
      rw [hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu, Matrix.mul_one]
    have hB'A : B' * Aᵀ = 0 := by
      rw [hB', Matrix.sub_mul, Matrix.mul_assoc, hXA, sub_self]
    have hAB' : A * B'ᵀ = 0 := by
      have h := congrArg Matrix.transpose hB'A
      rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h
    -- The projection is a row operation of determinant `1`.
    have hUdet : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      simp
    have hUM : (fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 (-X) 1) * fromRows A B
        = fromRows A B' := by
      rw [Matrix.fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
        Matrix.one_mul, Matrix.neg_mul, hB']
      congr 1
      abel
    have key : ((fromRows A B') * (fromRows A B')ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
      rw [Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, hAB',
        Matrix.det_fromBlocks_zero₁₂]
    have hdetM : ((fromRows A B) * (fromRows A B)ᵀ).det
        = ((fromRows A B') * (fromRows A B')ᵀ).det := by
      rw [← hUM, Matrix.transpose_mul, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ (fromRows A B) _, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, hUdet, one_mul, mul_one]
    -- The projected block has the smaller Gram determinant.
    have hBeq : B = B' + X * A := by rw [hB']; abel
    have hY1 : B' * (X * A)ᵀ = 0 := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hB'A, Matrix.zero_mul]
    have hY2 : (X * A) * B'ᵀ = 0 := by rw [Matrix.mul_assoc, hAB', Matrix.mul_zero]
    have hsplit : B * Bᵀ = B' * B'ᵀ + (X * A) * (X * A)ᵀ := by
      conv_lhs => rw [hBeq]
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hY1, hY2]
      abel
    calc ((fromRows A B) * (fromRows A B)ᵀ).det = (A * Aᵀ).det * (B' * B'ᵀ).det := by
          rw [hdetM, key]
      _ ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
          refine mul_le_mul_of_nonneg_left ?_ (det_mul_transpose_self_nonneg A)
          rw [hsplit]
          exact det_mul_transpose_self_le_det_add B' (X * A)




theorem det_mul_transpose_self_le_prod {m : ℕ} (A : Matrix (Fin m) ι K) :
    (A * Aᵀ).det ≤ ∏ i, A.row i ⬝ᵥ A.row i := by
  induction m with
  | zero => simp
  | succ m ih =>
      set A' : Matrix (Fin m) ι K := A.submatrix Fin.castSucc id with hA'
      set a : Matrix (Fin 1) ι K := A.submatrix (fun _ ↦ Fin.last m) id with ha
      have hfr : fromRows A' a = A.submatrix finSumFinEquiv id := by
        ext (i | i) j
        · rfl
        · have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          rfl
      have hre : (A.submatrix finSumFinEquiv id) * (A.submatrix finSumFinEquiv id)ᵀ
          = (A * Aᵀ).submatrix finSumFinEquiv finSumFinEquiv := by
        ext i j
        simp [Matrix.mul_apply]
      have h1 : (a * aᵀ).det = A.row (Fin.last m) ⬝ᵥ A.row (Fin.last m) := by
        rw [Matrix.det_fin_one]
        rfl
      calc (A * Aᵀ).det = ((fromRows A' a) * (fromRows A' a)ᵀ).det := by
            rw [hfr, hre, Matrix.det_submatrix_equiv_self]
        _ ≤ (A' * A'ᵀ).det * (a * aᵀ).det := det_mul_transpose_self_fromRows_le A' a
        _ ≤ (∏ i : Fin m, A'.row i ⬝ᵥ A'.row i) * (a * aᵀ).det := by
            refine mul_le_mul_of_nonneg_right (ih A') ?_
            rw [h1]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        _ = ∏ i : Fin (m + 1), A.row i ⬝ᵥ A.row i := by
            rw [Fin.prod_univ_castSucc, h1]
            rfl

end Hadamard













section Complex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m n : ℕ}


def reGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).re * (B a' j).re + (B a j).im * (B a' j).im)


def imGram (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a a' ↦ ∑ j, ((B a j).im * (B a' j).re - (B a j).re * (B a' j).im)


def realify (B : Matrix (Fin m) ι ℂ) : Matrix (Fin m ⊕ Fin m) (ι ⊕ₗ ι) ℝ :=
  Matrix.of fun i j ↦
    Sum.elim (fun a ↦ Sum.elim (fun b ↦ (B a b).re) (fun b ↦ (B a b).im) (ofLex j))
      (fun a ↦ Sum.elim (fun b ↦ -(B a b).im) (fun b ↦ (B a b).re) (ofLex j)) i

omit [LinearOrder ι] in

private theorem sum_lex_mul (f g f' g' : ι → ℝ) :
    (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = (∑ b, f b * f' b) + ∑ b, g b * g' b := by
  rw [show (∑ j : ι ⊕ₗ ι, Sum.elim f g (ofLex j) * Sum.elim f' g' (ofLex j))
      = ∑ c : ι ⊕ ι, Sum.elim f g c * Sum.elim f' g' c from
    Fintype.sum_equiv (toLex (α := ι ⊕ ι)) _ _ fun c ↦ rfl, Fintype.sum_sum_type]
  simp

omit [LinearOrder ι] in

theorem realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    realify B * (realify B)ᵀ =
      Matrix.fromBlocks (reGram B) (imGram B) (-(imGram B)) (reGram B) := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [realify, Matrix.of_apply, Matrix.transpose_apply]
  cases i with
  | inl a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₁₁]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
    | inr a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₁₂]
        simp only [imGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
  | inr a => cases k with
    | inl a' =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₂₁]
        simp only [imGram, Matrix.neg_apply, Matrix.of_apply]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    | inr a' =>
        simp only [Sum.elim_inr]
        rw [sum_lex_mul, Matrix.fromBlocks_apply₂₂]
        simp only [reGram, Matrix.of_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
private theorem mul_conj_eq (z w : ℂ) :
    z * (starRingEnd ℂ) w
      = ((z.re * w.re + z.im * w.im : ℝ) : ℂ)
        + Complex.I * ((z.im * w.re - z.re * w.im : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

omit [LinearOrder ι] in

theorem gram_eq_reGram_add (B : Matrix (Fin m) ι ℂ) :
    B * Bᴴ = (reGram B).map (↑) + Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_conj_eq _ _

omit [LinearOrder ι] in

theorem gram_transpose_eq_reGram_sub (B : Matrix (Fin m) ι ℂ) :
    (B * Bᴴ)ᵀ = (reGram B).map (↑) - Complex.I • (imGram B).map (↑) := by
  ext a a'
  rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  simp only [reGram, imGram, Matrix.of_apply, Complex.ofReal_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show Bᴴ j a = (starRingEnd ℂ) (B a j) from rfl, mul_conj_eq]
  push_cast
  ring


theorem det_fromBlocks_neg_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks X Y (-Y) X).det
      = (X - Complex.I • Y).det * (X + Complex.I • Y).det := by
  set L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) 0 1 with hLdef
  set R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 0 1 with hRdef
  have hL : L.det = 1 := by rw [hLdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hR : R.det = 1 := by rw [hRdef, Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : L * Matrix.fromBlocks X Y (-Y) X * R
      = Matrix.fromBlocks (X - Complex.I • Y) 0 (-Y) (X + Complex.I • Y) := by
    rw [hLdef, hRdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, Complex.I_mul_I] <;> module
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₁₂] at h
  exact h

omit [LinearOrder ι] in
private theorem map_fromBlocks_cast (P Q : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks P Q (-Q) P).map ((↑) : ℝ → ℂ)
      = Matrix.fromBlocks (P.map (↑)) (Q.map (↑)) (-(Q.map (↑))) (P.map (↑)) := by
  ext i j
  cases i <;> cases j <;> simp

omit [LinearOrder ι] in

theorem det_realify_mul_transpose (B : Matrix (Fin m) ι ℂ) :
    (((realify B * (realify B)ᵀ).det : ℝ) : ℂ) = (B * Bᴴ).det ^ 2 := by
  rw [show (((realify B * (realify B)ᵀ).det : ℝ) : ℂ)
      = ((realify B * (realify B)ᵀ).map ((↑) : ℝ → ℂ)).det from
    Complex.ofRealHom.map_det _, realify_mul_transpose, map_fromBlocks_cast,
    det_fromBlocks_neg_comm, ← gram_transpose_eq_reGram_sub, ← gram_eq_reGram_add,
    Matrix.det_transpose, sq]

omit [LinearOrder ι] in
private theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply]

omit [LinearOrder ι] in

theorem row_dotProduct_realify (B : Matrix (Fin m) ι ℂ) (i : Fin m ⊕ Fin m) :
    (realify B).row i ⬝ᵥ (realify B).row i = ∑ j, ‖B (Sum.elim id id i) j‖ ^ 2 := by
  cases i with
  | inl a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inl, id_eq]
      rw [sum_lex_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (norm_sq_eq _).symm
  | inr a =>
      change (∑ j : ι ⊕ₗ ι, _) = _
      simp only [realify, Matrix.row, Matrix.of_apply, Sum.elim_inr, id_eq]
      rw [sum_lex_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sq_eq]
      ring


theorem sum_sq_norm_plucker_row_le_prod (B : Matrix (Fin m) ι ℂ) :
    ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 ≤ ∏ i, ∑ j, ‖B i j‖ ^ 2 := by
  set S : ℝ := ∑ s : Set.powersetCard ι m, ‖plucker m B.row s‖ ^ 2 with hS
  set T : ℝ := ∏ i, ∑ j, ‖B i j‖ ^ 2 with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun s _ ↦ by positivity
  have hT0 : 0 ≤ T := Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  set D : Matrix (Fin (m + m)) (ι ⊕ₗ ι) ℝ :=
    (realify B).submatrix ⇑finSumFinEquiv.symm id with hD
  have hDD : D * Dᵀ = (realify B * (realify B)ᵀ).submatrix
      ⇑finSumFinEquiv.symm ⇑finSumFinEquiv.symm := by
    ext i k
    simp [hD, Matrix.mul_apply]
  have hdet : (D * Dᵀ).det = S ^ 2 := by
    have h := det_realify_mul_transpose B
    rw [Matrix.det_mul_conjTranspose_self_eq_sum_sq_norm] at h
    rw [hDD, Matrix.det_submatrix_equiv_self, hS]
    exact Complex.ofReal_inj.mp (by push_cast at h ⊢; exact h)
  have hprod : ∏ i, D.row i ⬝ᵥ D.row i = T ^ 2 := by
    rw [show (∏ i, D.row i ⬝ᵥ D.row i)
        = ∏ i : Fin m ⊕ Fin m, (realify B).row i ⬝ᵥ (realify B).row i from
      Fintype.prod_equiv finSumFinEquiv.symm _ _ fun i ↦ rfl, Fintype.prod_sum_type]
    simp only [row_dotProduct_realify, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hT, sq]
  have hle : S ^ 2 ≤ T ^ 2 := by
    rw [← hdet, ← hprod]
    exact Matrix.det_mul_transpose_self_le_prod D
  nlinarith [hle, hS0, hT0]

end Complex


end Matrix













end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/RowEntryHeight.lean
section




section

open Finset Matrix Module NumberField Real

namespace Function


theorem hasFiniteMulSupport_prod {α β M : Type*} [CommMonoid M] (s : Finset β) (f : β → α → M)
    (h : ∀ b ∈ s, (f b).HasFiniteMulSupport) :
    (fun a ↦ ∏ b ∈ s, f b a).HasFiniteMulSupport := by
  classical
  induction s using Finset.induction with
  | empty => simp [Function.HasFiniteMulSupport]
  | insert b s hb ih =>
      have h1 := (h b (Finset.mem_insert_self b s)).mul
        (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))
      simp only [Finset.prod_insert hb]
      exact h1

end Function

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}


theorem iSup_plucker_le_prod {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (X : Fin k → (ι → K)) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ ∏ i, ⨆ j, v (X i j) := by
  have hnn : ∀ i, (0 : ℝ) ≤ ⨆ j, v (X i j) := fun i ↦ Real.iSup_nonneg fun j ↦ v.nonneg _
  refine Real.iSup_le (fun s ↦ ?_) (Finset.prod_nonneg fun i _ ↦ hnn i)
  rw [plucker_apply, Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  calc ∏ i, v (Matrix.of (fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)) (σ i) i)
      ≤ ∏ i, ⨆ j, v (X (σ i) j) :=
        Finset.prod_le_prod (fun i _ ↦ v.nonneg _) fun i _ ↦ Finite.le_ciSup_of_le _ le_rfl
    _ = ∏ i, ⨆ j, v (X i j) := Equiv.prod_comp σ fun i ↦ ⨆ j, v (X i j)

end exteriorPower

namespace Matrix

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

omit [NumberField K] in

theorem sum_sq_plucker_row_le_prod (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 ≤ ∏ i, ∑ j, v (A i j) ^ 2 := by
  have h := Matrix.sum_sq_norm_plucker_row_le_prod (A.map v.embedding)
  simpa only [Matrix.plucker_row_map, Matrix.map_apply, InfinitePlace.norm_embedding_eq] using h

omit [NumberField K] in

theorem row_ne_zero_of_plucker_row_ne_zero {A : Matrix (Fin m) ι K}
    (h0 : plucker m A.row ≠ 0) (i : Fin m) : A i ≠ 0 := by
  intro hi
  apply h0
  funext s
  rw [Pi.zero_apply, Matrix.plucker_row_eq_det_submatrix]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
  rw [Matrix.submatrix_apply]
  exact congrFun hi _


theorem arakelovMulHeight_plucker_row_le_prod (A : Matrix (Fin m) ι K) :
    NumberField.arakelovMulHeight (plucker m A.row)
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  rcases eq_or_ne (plucker m A.row) 0 with h0 | h0
  · rw [h0, NumberField.arakelovMulHeight_zero]
    exact Finset.one_le_prod fun _ _ ↦ NumberField.one_le_arakelovMulHeight _
  have hrow : ∀ i, A i ≠ 0 := row_ne_zero_of_plucker_row_ne_zero h0
  have hfinp : (fun v : FinitePlace K ↦
      ⨆ s : Set.powersetCard ι m, v (plucker m A.row s)).HasFiniteMulSupport :=
    Height.finiteAbsoluteSupport h0
  have hfini : ∀ i, (fun v : FinitePlace K ↦ ⨆ j, v (A i j)).HasFiniteMulSupport :=
    fun i ↦ Height.finiteAbsoluteSupport (hrow i)
  have hexp : (∏ i, NumberField.arakelovMulHeight (A i))
      = (∏ i, ∏ v : InfinitePlace K, (∑ j, v (A i j) ^ 2) ^ (v.mult / 2 : ℝ))
        * ∏ i, ∏ᶠ v : FinitePlace K, ⨆ j, v (A i j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ NumberField.arakelovMulHeight_eq (hrow i)
  rw [NumberField.arakelovMulHeight_eq h0, hexp]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [Finset.prod_comm]
    refine Finset.prod_le_prod (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [Real.finsetProd_rpow _ _ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) _]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ by positivity)
      (sum_sq_plucker_row_le_prod v A) (by positivity)
  · rw [← finprod_prod_comm Finset.univ (fun (v : FinitePlace K) i ↦ ⨆ j, v (A i j))
      fun i _ ↦ hfini i]
    refine finprod_le_finprod hfinp (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (Function.hasFiniteMulSupport_prod _ _ fun i _ ↦ hfini i) fun v ↦ ?_
    exact iSup_plucker_le_prod (NumberField.FinitePlace.add_le v) A.row
  · exact _root_.finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity


theorem arakelovMulHeight_span_range_row_le_prod {A : Matrix (Fin m) ι K}
    (hA : LinearIndependent K A.row) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  rw [Matrix.arakelovMulHeight_span_range_row hA]
  refine le_trans (le_of_eq ?_) (arakelovMulHeight_plucker_row_le_prod A)
  exact congrArg _ (_root_.funext fun s ↦ (Matrix.plucker_row_eq_det_submatrix A s).symm)



omit [Fintype ι] [LinearOrder ι] in

theorem mulHeight_row_le [Finite ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    Height.mulHeight (A i) ≤ Matrix.mulHeight A := by
  rw [Matrix.mulHeight]
  exact Height.mulHeight_comp_le (fun j ↦ (i, j)) fun q : Fin m × ι ↦ A q.1 q.2

omit [LinearOrder ι] in

theorem arakelovMulHeight_row_le [Nonempty ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    NumberField.arakelovMulHeight (A i)
      ≤ (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A :=
  (NumberField.arakelovMulHeight_le_mulHeight (A i)).trans
    (mul_le_mul_of_nonneg_left (mulHeight_row_le A i) (by positivity))


theorem arakelovMulHeight_span_range_row_le_pow [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ((Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A) ^ A.rank
    := by
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  rw [← hspan, hR]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      ≤ ∏ _i : Fin R, (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2)
          * Matrix.mulHeight A :=
        Finset.prod_le_prod (fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          fun i _ ↦ arakelovMulHeight_row_le A (f i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Matrix

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]



end Submodule

end

end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module ArithmeticHeights/BombieriVaalerEntries.lean
section




section

open Finset Matrix Module NumberField Real

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}


theorem finrank_ker_mulVecLin {μ : Type*} (A : Matrix μ ι K) :
    finrank K (LinearMap.ker A.mulVecLin) = Fintype.card ι - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at h
  omega

end Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


theorem arakelovMulHeight_span_range_row_rpow_le [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
  set X : ℝ := (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * A.mulHeight with hXdef
  have hX0 : 0 < X := by rw [hXdef]; positivity
  have hXrpow : X ^ (finrank ℚ K : ℝ)⁻¹
      = Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [hXdef, Real.mul_rpow (by positivity) hH.le, ← Real.rpow_mul hcard.le,
      totalWeight_eq_finrank, Real.sqrt_eq_rpow]
    congr 2
    have : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    field_simp
  have hpow : (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ = (X ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
    rw [← Real.rpow_natCast X A.rank, ← Real.rpow_natCast (X ^ (finrank ℚ K : ℝ)⁻¹) A.rank,
      ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le, mul_comm]
  calc (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Submodule.arakelovMulHeight_pos _).le
          (Matrix.arakelovMulHeight_span_range_row_le_pow A) (by positivity)
    _ = _ := by rw [hpow, hXrpow]

open scoped Classical in

theorem exists_basis_ker_prod_absMulHeight_le_entries [Nonempty ι] (A : Matrix (Fin m) ι K)
    {k : ℕ} (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight fun j ↦ (b l : ι → K) j) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le A hk
  refine ⟨b, hint, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (arakelovMulHeight_span_range_row_rpow_le A)
    (Real.rpow_nonneg (abs_nonneg _) _)





end NumberField













end

end

section

open Finset Matrix Module NumberField Real

section

namespace NumberField
end NumberField

open NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in
/-- **Layer 5.5 — a single small solution** (Bombieri–Gubler, Corollary 2.9.9). With `N` columns,
`m < N` independent rows and `d = [K : ℚ]`, the system `A x = 0` has a nonzero solution with
coordinates integral over `ℤ` and

`H(x) ≤ |D| ^ (1 / (2 d)) · (√N · H(A)) ^ (m / (N − m))`,

absolute heights throughout. Over `ℚ` this is the classical Siegel lemma with `√N` in place of
`N`. -/
theorem solution (A : Matrix (Fin m) ι K)
    (hm : A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.zero_le A.rank |>.trans_lt hm)
  set k : ℕ := Fintype.card ι - A.rank with hkdef
  have hk : finrank K (LinearMap.ker A.mulVecLin) = k := Matrix.finrank_ker_mulVecLin A
  have hk0 : 0 < k := by omega
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le_entries A hk
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk0
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l : Fin k ↦ absMulHeight fun j ↦ (b l : ι → K) j
  set C : ℝ := Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ with hCdef
  have hC0 : 0 < C := by
    rw [hCdef]
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
    positivity
  set H : ℝ := absMulHeight fun j ↦ (b l₀ : ι → K) j with hHdef
  have hH1 : 1 ≤ H := one_le_absMulHeight _
  have hpow : H ^ k ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K)) * C ^ A.rank
      := by
    refine le_trans ?_ hle
    calc H ^ k = ∏ _l : Fin k, H := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, absMulHeight fun j ↦ (b l : ι → K) j :=
          Finset.prod_le_prod (fun l _ ↦ by positivity) fun l _ ↦ hl₀ l
  have hfinal : H ≤ |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
      * C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
    have hstep := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by linarith) hk0.ne'] at hstep
    refine hstep.trans (le_of_eq ?_)
    have hD : (|(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))) ^ ((k : ℝ)⁻¹)
        = |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    have hCk : (C ^ A.rank) ^ ((k : ℝ)⁻¹)
        = C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
      rw [← Real.rpow_natCast C A.rank, ← Real.rpow_mul hC0.le]
      congr 1
      rw [hkdef, Nat.cast_sub hm.le]
      field_simp
    rw [Real.mul_rpow (by positivity) (by positivity), hD, hCk]
  refine ⟨fun j ↦ (b l₀ : ι → K) j, ?_, ?_, hint l₀, hfinal⟩
  · intro h0
    refine b.ne_zero l₀ ?_
    ext j
    exact congrFun h0 j
  · have hmem := (b l₀).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem

end

end
