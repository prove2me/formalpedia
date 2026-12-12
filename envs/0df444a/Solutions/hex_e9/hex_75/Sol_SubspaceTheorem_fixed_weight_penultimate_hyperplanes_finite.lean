-- Prove2me | solution 1 for SubspaceTheorem.fixed_weight_penultimate_hyperplanes_finite
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T07:57:17.915676+00:00
-- url     : https://prove2.me/submissions/b0a03297-5f95-4c2e-b6ba-1efaa2e55cda

import Mathlib
import Definitions.hex_0e.hex_46.Def_Stephan_subspace_height_data
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice
import Theorems.hex_39.hex_a3.Thm_NumberField_exists_finset_submodule_of_integer_of_affineProd_le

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

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
Modified for Lean 4.33.1 and Mathlib 0df444a in the Collatz verification project.
-/

-- Source module DiophantineApproximation/PlacesOverFinite.lean
section




section

open IsDedekindDomain NumberField

namespace NumberField.FinitePlace

variable {F : Type*} [Field F] [NumberField F]


theorem mk_le_one_iff (P : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk P x ≤ 1 ↔ P.valuation F x ≤ 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
    ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal P)


theorem apply_intCast_le_one (v : FinitePlace F) (n : ℤ) : v (n : F) ≤ 1 := by
  rw [← v.norm_embedding_eq, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_intCast_le_one F v.maximalIdeal n


theorem mk_lt_one_iff_mem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) < 1 ↔ y ∈ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F P y


theorem mk_eq_one_iff_notMem (P : HeightOneSpectrum (𝓞 F)) (y : 𝓞 F) :
    FinitePlace.mk P (y : F) = 1 ↔ y ∉ P.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_eq_one_iff_notMem F P y







end NumberField.FinitePlace

namespace AbsoluteValue

section Ideal

variable {F : Type*} [Field F] {w : AbsoluteValue F ℝ}


def integerLtIdeal (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) : Ideal (𝓞 F) where
  carrier := {y : 𝓞 F | w (y : F) < 1}
  add_mem' {a b} ha hb := by
    have ha' : w (a : F) < 1 := ha
    have hb' : w (b : F) < 1 := hb
    change w ((a + b : 𝓞 F) : F) < 1
    refine lt_of_le_of_lt ?_ (max_lt ha' hb')
    push_cast
    exact hna (a : F) (b : F)
  zero_mem' := by change w ((0 : 𝓞 F) : F) < 1; simp
  smul_mem' c y hy := by
    have hy' : w (y : F) < 1 := hy
    change w ((c • y : 𝓞 F) : F) < 1
    rw [smul_eq_mul]
    push_cast
    rw [map_mul]
    calc w (c : F) * w (y : F) ≤ 1 * w (y : F) :=
          mul_le_mul_of_nonneg_right (hle c) (w.nonneg _)
      _ < 1 := by rw [one_mul]; exact hy'

@[simp] theorem mem_integerLtIdeal {hna : IsNonarchimedean (w : F → ℝ)}
    {hle : ∀ y : 𝓞 F, w (y : F) ≤ 1} {y : 𝓞 F} :
    y ∈ w.integerLtIdeal hna hle ↔ w (y : F) < 1 := Iff.rfl

theorem isPrime_integerLtIdeal (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) : (w.integerLtIdeal hna hle).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : 𝓞 F) ∈ w.integerLtIdeal hna hle := htop ▸ Submodule.mem_top
    rw [mem_integerLtIdeal] at h1
    simp at h1
  · intro a b hab
    rw [mem_integerLtIdeal] at hab
    push_cast at hab
    rw [map_mul] at hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    rw [mem_integerLtIdeal] at ha hb
    have ha1 : (1 : ℝ) ≤ w (a : F) := le_of_not_gt ha
    have hb1 : (1 : ℝ) ≤ w (b : F) := le_of_not_gt hb
    nlinarith [w.nonneg (a : F), w.nonneg (b : F)]

end Ideal

variable {F : Type*} [Field F] [NumberField F] {w : AbsoluteValue F ℝ}






theorem exists_heightOneSpectrum_rpow_eq (hna : IsNonarchimedean (w : F → ℝ))
    (hle : ∀ y : 𝓞 F, w (y : F) ≤ 1) (hnt : ∃ y : 𝓞 F, y ≠ 0 ∧ w (y : F) < 1) :
    ∃ (P : HeightOneSpectrum (𝓞 F)) (t : ℝ), 0 < t ∧
      ∀ y : F, w y = FinitePlace.mk P y ^ t := by
  obtain ⟨y₀, hy₀0, hy₀1⟩ := hnt
  have hIbot : w.integerLtIdeal hna hle ≠ ⊥ := by
    intro h
    have hmem : y₀ ∈ w.integerLtIdeal hna hle := hy₀1
    rw [h, Ideal.mem_bot] at hmem
    exact hy₀0 hmem
  set P : HeightOneSpectrum (𝓞 F) :=
    ⟨w.integerLtIdeal hna hle, isPrime_integerLtIdeal hna hle, hIbot⟩ with hPdef
  have hmemP : ∀ y : 𝓞 F, y ∈ P.asIdeal ↔ w (y : F) < 1 := fun _ => Iff.rfl
  have himp : ∀ x : F, (FinitePlace.mk P).1 x < 1 → w x < 1 := by
    intro x hx
    have hx' : FinitePlace.mk P x < 1 := hx
    obtain ⟨n, d, hnd⟩ :=
      P.exists_primeCompl_mul_eq_of_integer x ((FinitePlace.mk_le_one_iff P x).mp hx'.le)
    have hd_notin : (d : 𝓞 F) ∉ P.asIdeal := d.2
    have hwd1 : w ((d : 𝓞 F) : F) = 1 :=
      le_antisymm (hle d) (le_of_not_gt fun h => hd_notin ((hmemP _).mpr h))
    have hWd1 : FinitePlace.mk P ((d : 𝓞 F) : F) = 1 :=
      (FinitePlace.mk_eq_one_iff_notMem P _).mpr hd_notin
    have hWn : FinitePlace.mk P ((n : 𝓞 F) : F) < 1 := by
      have h1 : FinitePlace.mk P x * FinitePlace.mk P ((d : 𝓞 F) : F)
          = FinitePlace.mk P ((n : 𝓞 F) : F) := by
        rw [← map_mul]; exact congrArg (FinitePlace.mk P) hnd
      rw [hWd1, mul_one] at h1
      rw [← h1]
      exact hx'
    have hwn : w ((n : 𝓞 F) : F) < 1 :=
      (hmemP _).mp ((FinitePlace.mk_lt_one_iff_mem P n).mp hWn)
    have hxd : w x * w ((d : 𝓞 F) : F) = w ((n : 𝓞 F) : F) := by
      rw [← map_mul]; exact congrArg w hnd
    rw [hwd1, mul_one] at hxd
    rw [hxd]
    exact hwn
  have hWnt : (FinitePlace.mk P).1.IsNontrivial := by
    refine ⟨(y₀ : F), by simpa using hy₀0, ?_⟩
    exact ne_of_lt ((FinitePlace.mk_lt_one_iff_mem P y₀).mpr ((hmemP _).mpr hy₀1))
  obtain ⟨t, ht, hfun⟩ := isEquiv_iff_exists_rpow_eq.mp (isEquiv_of_lt_one_imp hWnt himp)
  exact ⟨P, t, ht, fun y => (congrFun hfun y).symm⟩

end AbsoluteValue

namespace AbsoluteValue



end AbsoluteValue

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]









end NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]





end NumberField

end
end

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/

-- Source module DiophantineApproximation/RationalPlaces.lean
section




section

open NumberField Height

namespace Rat


theorem exists_prime_rpow_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ c : ℝ, 0 < c ∧ ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x := by
  have hbdd : ∀ n : ℕ, v.1 (n : ℚ) ≤ 1 := fun n ↦ by
    rw [← NumberField.FinitePlace.coe_apply]
    simpa using NumberField.FinitePlace.apply_intCast_le_one v (n : ℤ)
  have hnt : v.1.IsNontrivial := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    refine ⟨((y : 𝓞 ℚ) : ℚ), ?_, ?_⟩
    · exact_mod_cast fun h ↦ hy0 (by exact_mod_cast h)
    · have h1 : NumberField.FinitePlace.mk v.maximalIdeal ((y : 𝓞 ℚ) : ℚ) < 1 :=
        (NumberField.FinitePlace.mk_lt_one_iff_mem v.maximalIdeal y).mpr hy
      rw [NumberField.FinitePlace.mk_maximalIdeal] at h1
      exact ne_of_lt h1
  obtain ⟨p, ⟨hp, heq⟩, -⟩ := AbsoluteValue.equiv_padic_of_bounded hnt hbdd
  obtain ⟨c, hc, hfun⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨p, hp, c, hc, fun x ↦ congrFun hfun x⟩


theorem _root_.NumberField.FinitePlace.eq_of_lt_one_iff {F : Type*} [Field F] [NumberField F]
    {v w : FinitePlace F} (h : ∀ y : F, v y < 1 ↔ w y < 1) : v = w := by
  refine NumberField.FinitePlace.maximalIdeal_injective ?_
  refine IsDedekindDomain.HeightOneSpectrum.ext (SetLike.ext fun y ↦ ?_)
  rw [← NumberField.FinitePlace.mk_lt_one_iff_mem, ← NumberField.FinitePlace.mk_lt_one_iff_mem,
    NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal]
  exact h _


theorem finitePlace_eq_of_rpow_padic_eq {v w : FinitePlace ℚ} {p : ℕ} [Fact p.Prime] {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hv : ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x)
    (hw : ∀ x : ℚ, w x ^ c' = AbsoluteValue.padic p x) : v = w := by
  refine NumberField.FinitePlace.eq_of_lt_one_iff fun y ↦ ?_
  have h1 : v y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hv y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc).symm
  have h2 : w y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hw y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc').symm
  rw [h1, h2]


theorem exists_prime_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, v.1 = AbsoluteValue.padic p := by
  obtain ⟨p, hp, c, hc, hv⟩ := exists_prime_rpow_padic_eq v
  refine ⟨p, hp, ?_⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  -- the height of `p⁻¹` is `p`, and only `v` contributes to its finite part
  have hother : ∀ w : FinitePlace ℚ, w ≠ v → max (w ((p : ℚ)⁻¹)) 1 = 1 := by
    intro w hwv
    obtain ⟨q, hq, c', hc', hw⟩ := exists_prime_rpow_padic_eq w
    have hqp : q ≠ p := by
      rintro rfl
      exact hwv (finitePlace_eq_of_rpow_padic_eq hc' hc hw hv)
    have hwp : w ((p : ℚ)) = 1 := by
      have h1 : w ((p : ℚ)) ^ c' = 1 := by
        rw [hw]
        have : padicNorm q (p : ℚ) = 1 := by
          rw [show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.nat_eq_one_iff]
          exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd)
        simp [AbsoluteValue.padic_eq_padicNorm, this]
      have h0 : 0 ≤ w ((p : ℚ)) := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h1 (ne_of_lt (Real.rpow_lt_one h0 hlt hc'))
      · exact absurd h1 (ne_of_gt (Real.one_lt_rpow hgt hc'))
    have hinv : w ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, map_inv₀, ← NumberField.FinitePlace.coe_apply, hwp,
        inv_one]
    rw [hinv, max_self]
  have hheight : mulHeight₁ ((p : ℚ)⁻¹) = (p : ℝ) := by
    rw [Height.mulHeight₁_inv, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num,
      Rat.mulHeight₁_natCast]
  rw [NumberField.mulHeight₁_eq] at hheight
  have harch : (∏ u : InfinitePlace ℚ, max (u ((p : ℚ)⁻¹)) 1 ^ u.mult) = 1 := by
    refine Finset.prod_eq_one fun u _ ↦ ?_
    have hone : max (u ((p : ℚ)⁻¹)) 1 = 1 := by
      rw [Rat.infinitePlace_apply, max_eq_right]
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
      have hq1 : |((p : ℚ))⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        rw [inv_le_one₀ (by linarith)]
        exact hp1
      exact_mod_cast hq1
    rw [hone, one_pow]
  rw [harch, one_mul, finprod_eq_single _ v hother] at hheight
  have hvp : v ((p : ℚ)⁻¹) = (p : ℝ) := by
    rcases max_cases (v ((p : ℚ)⁻¹)) 1 with ⟨h, -⟩ | ⟨h, hlt⟩
    · rw [← h]; exact hheight
    · rw [h] at hheight; linarith
  have hvp' : v ((p : ℚ)) = ((p : ℝ))⁻¹ := by
    have h1 : v ((p : ℚ)) * v ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply, ← map_mul,
        mul_inv_cancel₀ (show ((p : ℚ)) ≠ 0 by exact_mod_cast hp.out.ne_zero), map_one]
    rw [hvp] at h1
    field_simp at h1 ⊢
    linarith
  have hc1 : c = 1 := by
    have h1 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ := by
      have := hv ((p : ℚ))
      rw [hvp'] at this
      rw [this, AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hne : ((p : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    have h2 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ ^ (1 : ℝ) := by rw [Real.rpow_one]; exact h1
    exact (Real.rpow_right_inj (by positivity) hne).mp h2
  refine AbsoluteValue.ext fun x ↦ ?_
  have := hv x
  rw [hc1, Real.rpow_one] at this
  rw [← this, NumberField.FinitePlace.coe_apply]


theorem exists_finitePlace_val_eq_padic (p : ℕ) [Fact p.Prime] :
    ∃ v : FinitePlace ℚ, v.1 = AbsoluteValue.padic p := by
  have hp0 : ((p : ℚ)) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have hna : IsNonarchimedean ((AbsoluteValue.padic p : AbsoluteValue ℚ ℝ) : ℚ → ℝ) := by
    intro x y
    simpa [AbsoluteValue.padic_eq_padicNorm] using
      (show ((padicNorm p (x + y) : ℚ) : ℝ) ≤ ((max (padicNorm p x) (padicNorm p y) : ℚ) : ℝ) by
        exact_mod_cast padicNorm.nonarchimedean (p := p))
  have hle : ∀ y : 𝓞 ℚ, AbsoluteValue.padic p ((y : ℚ)) ≤ 1 := fun y ↦ by
    have hy : ((y : ℚ)) = ((Rat.ringOfIntegersEquiv y : ℤ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_apply_coe y).symm
    rw [hy]
    exact AbsoluteValue.padic_le_one p _
  have hnt : ∃ y : 𝓞 ℚ, y ≠ 0 ∧ AbsoluteValue.padic p ((y : ℚ)) < 1 := by
    refine ⟨Rat.ringOfIntegersEquiv.symm (p : ℤ), ?_, ?_⟩
    · simpa using fun h ↦ (Fact.out (p := p.Prime)).ne_zero (by exact_mod_cast h)
    · rw [Rat.ringOfIntegersEquiv_symm_apply_coe]
      simpa [AbsoluteValue.padic_eq_padicNorm] using
        (show ((padicNorm p ((p : ℤ) : ℚ) : ℚ) : ℝ) < 1 by
          rw [show (((p : ℤ) : ℚ)) = ((p : ℕ) : ℚ) by push_cast; ring]
          exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  obtain ⟨P, t, ht, hPt⟩ := AbsoluteValue.exists_heightOneSpectrum_rpow_eq hna hle hnt
  obtain ⟨q, hq, hqv⟩ := exists_prime_padic_eq (NumberField.FinitePlace.mk P)
  have hkey : ∀ x : ℚ, AbsoluteValue.padic p x = AbsoluteValue.padic q x ^ t := fun x ↦ by
    rw [hPt x, ← hqv, NumberField.FinitePlace.coe_apply]
  have hqp : q = p := by
    have h1 : AbsoluteValue.padic q ((p : ℚ)) ^ t = ((p : ℝ))⁻¹ := by
      rw [← hkey, AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hlt : AbsoluteValue.padic q ((p : ℚ)) < 1 := by
      by_contra hcon
      push Not at hcon
      have : (1 : ℝ) ≤ AbsoluteValue.padic q ((p : ℚ)) ^ t := Real.one_le_rpow hcon ht.le
      rw [h1] at this
      rw [le_inv_comm₀ (by norm_num) (by linarith)] at this
      linarith
    rw [AbsoluteValue.padic_eq_padicNorm, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num] at hlt
    have hdvd : q ∣ p := by
      by_contra hcon
      rw [show ((1 : ℝ)) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at hlt
      exact absurd ((padicNorm.nat_eq_one_iff (p := q) p).mpr hcon) (ne_of_lt hlt)
    exact (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out (p := p.Prime))).mp hdvd
  subst hqp
  have ht1 : t = 1 := by
    have hp2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
    have h1 : ((q : ℝ))⁻¹ ^ t = ((q : ℝ))⁻¹ ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have := hkey ((q : ℚ))
      rw [AbsoluteValue.padic_eq_padicNorm, show ((q : ℚ)) = ((q : ℕ) : ℚ) by norm_num,
        padicNorm.padicNorm_p_of_prime] at this
      push_cast at this
      rw [← this]
    have hne : ((q : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    exact (Real.rpow_right_inj (by positivity) hne).mp h1
  subst ht1
  exact ⟨NumberField.FinitePlace.mk P, by simpa using hqv⟩

end Rat


instance Nat.Primes.instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

namespace Rat


noncomputable def finitePlace (p : Nat.Primes) : FinitePlace ℚ :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose

@[simp] theorem finitePlace_val (p : Nat.Primes) :
    (finitePlace p).1 = AbsoluteValue.padic (p : ℕ) :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose_spec

theorem finitePlace_apply (p : Nat.Primes) (x : ℚ) :
    finitePlace p x = ((padicNorm (p : ℕ) x : ℚ) : ℝ) := by
  rw [NumberField.FinitePlace.coe_apply, finitePlace_val]
  rfl

theorem finitePlace_injective : Function.Injective finitePlace := by
  intro p q hpq
  by_contra hne
  have hpq' : AbsoluteValue.padic (p : ℕ) = AbsoluteValue.padic (q : ℕ) := by
    rw [← finitePlace_val p, ← finitePlace_val q, hpq]
  have h1 : padicNorm (p : ℕ) ((p : ℕ) : ℚ) = padicNorm (q : ℕ) ((p : ℕ) : ℚ) := by
    have h := congrFun (congrArg (fun v : AbsoluteValue ℚ ℝ ↦ (v : ℚ → ℝ)) hpq') ((p : ℕ) : ℚ)
    simp only [AbsoluteValue.padic_eq_padicNorm] at h
    exact_mod_cast h
  rw [padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff (p := (q : ℕ)) (p : ℕ)).mpr
      (fun hdvd ↦ hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hdvd).symm))] at h1
  have hp2 : (2 : ℚ) ≤ ((p : ℕ) : ℚ) := by exact_mod_cast p.2.two_le
  rw [inv_eq_one] at h1
  linarith


theorem infinitePlace_val_ne_padic (p : Nat.Primes) :
    Rat.infinitePlace.1 ≠ AbsoluteValue.padic (p : ℕ) := by
  intro hcon
  have h1 : Rat.infinitePlace.1 ((p : ℕ) : ℚ) = ((p : ℕ) : ℝ) := by
    rw [← NumberField.InfinitePlace.coe_apply, Rat.infinitePlace_apply,
      abs_of_nonneg (by positivity)]
    push_cast
    ring
  have h2 : AbsoluteValue.padic (p : ℕ) ((p : ℕ) : ℚ) = (((p : ℕ) : ℝ))⁻¹ := by
    rw [AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    ring
  rw [hcon, h2] at h1
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]
    linarith
  linarith




















end Rat

end

end

-- Source module Absolute/Keys.lean
section




set_option autoImplicit false

namespace SyracuseAbsolute

open NumberField


noncomputable def key (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Unit ⊕ ↥S → AbsoluteValue ℚ ℝ :=
  Sum.elim (fun _ => Rat.infinitePlace.1) (fun p => (Rat.finitePlace ⟨p.1, hS _ p.2⟩).1)


noncomputable def primeIdeal (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (p : ↥S) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.finitePlace ⟨p.1, hS _ p.2⟩).maximalIdeal


theorem key_injective (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Function.Injective (key S hS) := by
  rintro (u | p) (v | q) h
  · exact congrArg Sum.inl (Subsingleton.elim u v)
  · change Rat.infinitePlace.1 = (Rat.finitePlace ⟨q.1, hS _ q.2⟩).1 at h
    exact False.elim ((Rat.infinitePlace_val_ne_padic ⟨q.1, hS _ q.2⟩)
      (h.trans (Rat.finitePlace_val _)))
  · change (Rat.finitePlace ⟨p.1, hS _ p.2⟩).1 = Rat.infinitePlace.1 at h
    exact False.elim ((Rat.infinitePlace_val_ne_padic ⟨p.1, hS _ p.2⟩)
      (h.symm.trans (Rat.finitePlace_val _)))
  · have hv : Rat.finitePlace ⟨p.1, hS _ p.2⟩ = Rat.finitePlace ⟨q.1, hS _ q.2⟩ :=
      Subtype.ext h
    have hpq : p = q := Subtype.ext
      (congrArg (fun r : Nat.Primes => r.1) (Rat.finitePlace_injective hv))
    exact congrArg Sum.inr hpq


theorem primeIdeal_injective (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Function.Injective (primeIdeal S hS) := by
  intro p q h
  have hv : Rat.finitePlace ⟨p.1, hS _ p.2⟩ = Rat.finitePlace ⟨q.1, hS _ q.2⟩ :=
    FinitePlace.maximalIdeal_injective h
  exact Subtype.ext (congrArg (fun r : Nat.Primes => r.1) (Rat.finitePlace_injective hv))


theorem key_mk (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (p : ↥S) :
    (FinitePlace.mk (primeIdeal S hS p)).1 = key S hS (.inr p) :=
  congrArg (fun v : FinitePlace ℚ => v.1) (FinitePlace.mk_maximalIdeal (Rat.finitePlace
    ⟨p.1, hS _ p.2⟩))


theorem key_real (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (q : ℚ) :
    key S hS (.inl ()) q = |(q : ℝ)| := by
  change Rat.infinitePlace q = |(q : ℝ)|
  simp


theorem key_padic (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (p : ↥S) (q : ℚ) :
    haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    key S hS (.inr p) q = ‖(q : ℚ_[p.1])‖ := by
  let : Fact p.1.Prime := ⟨hS p.1 p.2⟩
  change Rat.finitePlace ⟨p.1, hS _ p.2⟩ q = ‖(q : ℚ_[p.1])‖
  exact (Rat.finitePlace_apply ⟨p.1, hS _ p.2⟩ q).trans (Padic.eq_padicNorm (p := p.1) q).symm


theorem infinite_eq (v : InfinitePlace ℚ) : v = Rat.infinitePlace :=
  Subsingleton.elim v Rat.infinitePlace


theorem infinite_mult : Rat.infinitePlace.mult = 1 :=
  Rat.isReal_infinitePlace.mult_eq_one

end SyracuseAbsolute

end

-- Source module Absolute/Rows.lean
section




set_option autoImplicit false

namespace SyracuseAbsolute


noncomputable def forms {n : ℕ} {F : Type} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (i : Fin n) : Module.Dual F (Fin n → F) :=
  (LinearMap.proj i).comp A.mulVecLin


theorem forms_apply {n : ℕ} {F : Type} [Field F] (A : Matrix (Fin n) (Fin n) F)
    (i : Fin n) (x : Fin n → F) : forms A i x = A.mulVec x i :=
  rfl


theorem forms_independent {n : ℕ} {F : Type} [Field F]
    {A : Matrix (Fin n) (Fin n) F} (h : A.det ≠ 0) :
    LinearIndependent F (forms A) := by
  have hs (y : Fin n → F) : A.mulVec (A⁻¹.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  let y : Fin n → F := Pi.single i 1
  have he := congrArg
    (fun f : Module.Dual F (Fin n → F) => f (A⁻¹.mulVec y)) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, forms_apply, hs,
    LinearMap.zero_apply, smul_eq_mul] at he
  simpa [y, Pi.single_apply] using he

end SyracuseAbsolute

end

-- Source module Absolute/Common.lean
section




set_option autoImplicit false

namespace SyracuseAbsolute


theorem extend_rational_embedding
    {G F C : Type} [Field G] [CharZero G] [Field F] [CharZero F]
    [Field C] [CharZero C] [IsAlgClosed C] [FiniteDimensional ℚ F]
    (e : G →ₐ[ℚ] F) (j : G →ₐ[ℚ] C) :
    ∃ σ : F →ₐ[ℚ] C, σ.comp e = j := by
  let : Algebra G F := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ G F := IsScalarTower.of_algebraMap_eq fun q => (e.commutes q).symm
  let : Algebra.IsAlgebraic G F := Algebra.IsAlgebraic.tower_top (K := ℚ) G
  exact IntermediateField.exists_algHom_of_splits' (E := F) j
    fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩


private theorem common_embedded_field {ι : Type} [Finite ι] (G : ι → Type)
    [∀ i, Field (G i)] [∀ i, CharZero (G i)] [∀ i, FiniteDimensional ℚ (G i)] :
    ∃ F : IntermediateField ℚ (AlgebraicClosure ℚ),
      FiniteDimensional ℚ F ∧ Nonempty (∀ i, G i →ₐ[ℚ] F) := by
  let φ (i : ι) : G i →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) := ⨆ i, (φ i).fieldRange
  let ψ (i : ι) : G i ≃ₐ[ℚ] (φ i).fieldRange :=
    AlgEquiv.ofBijective (φ i).rangeRestrict
      ⟨(φ i).rangeRestrict.injective, fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
  let (i : ι) : FiniteDimensional ℚ (φ i).fieldRange :=
    (ψ i).toLinearEquiv.finiteDimensional
  refine ⟨F, IntermediateField.finiteDimensional_iSup_of_finite, ⟨fun i => ?_⟩⟩
  exact (IntermediateField.inclusion (le_iSup (fun j => (φ j).fieldRange) i)).comp
    (ψ i).toAlgHom


theorem common_algebraic_normed_forms
    {ι : Type} [Finite ι] {n : ℕ} (C : ι → Type)
    [∀ i, NormedField (C i)] [∀ i, CharZero (C i)]
    [∀ i, IsAlgClosed (C i)]
    (B : ∀ i, Matrix (Fin n) (Fin n) (C i))
    (hAlg : ∀ i j k, IsAlgebraic ℚ (B i j k))
    (hDet : ∀ i, (B i).det ≠ 0) :
    ∃ (F : IntermediateField ℚ (AlgebraicClosure ℚ))
      (A : ι → Matrix (Fin n) (Fin n) F) (w : ι → AbsoluteValue F ℝ),
      FiniteDimensional ℚ F ∧
      (∀ i, (A i).det ≠ 0) ∧
      (∀ (i : ι) (q : ℚ), w i (algebraMap ℚ F q) = ‖algebraMap ℚ (C i) q‖) ∧
      (∀ i (x : Fin n → ℚ) j,
        w i ((A i).mulVec (fun u => algebraMap ℚ F (x u)) j) =
          ‖(B i).mulVec (fun u => algebraMap ℚ (C i) (x u)) j‖) := by
  let entries (i : ι) : Set (C i) := Set.range fun a : Fin n × Fin n => B i a.1 a.2
  let G (i : ι) : IntermediateField ℚ (C i) := IntermediateField.adjoin ℚ (entries i)
  let (i : ι) : FiniteDimensional ℚ (G i) := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨⟨j, k⟩, rfl⟩
    exact (hAlg i j k).isIntegral
  obtain ⟨F, hF, ⟨e⟩⟩ := common_embedded_field (fun i => ↥(G i))
  let : FiniteDimensional ℚ F := hF
  let D (i : ι) : Matrix (Fin n) (Fin n) (G i) :=
    fun j k => ⟨B i j k, IntermediateField.subset_adjoin ℚ _ ⟨(j, k), rfl⟩⟩
  let A (i : ι) : Matrix (Fin n) (Fin n) F := (D i).map (e i)
  choose σ hσ using fun i => extend_rational_embedding (e i) (G i).val
  let w (i : ι) : AbsoluteValue F ℝ := (NormedField.toAbsoluteValue (C i)).comp (σ i).injective
  have hentry (i : ι) (j k : Fin n) : σ i (A i j k) = B i j k :=
    DFunLike.congr_fun (hσ i) (D i j k)
  refine ⟨F, A, w, hF, ?_, ?_, ?_⟩
  · intro i hzero
    apply hDet i
    have hmap : (σ i).mapMatrix (A i) = B i := by
      ext j k
      exact hentry i j k
    rw [← hmap, ← (σ i).map_det, hzero, map_zero]
  · intro i q
    change ‖σ i (algebraMap ℚ F q)‖ = _
    rw [(σ i).commutes]
  · intro i x j
    change ‖σ i ((A i).mulVec (fun u => algebraMap ℚ F (x u)) j)‖ = _
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hentry, AlgHom.commutes]

end SyracuseAbsolute

end

-- Source module Absolute/Realization.lean
section




set_option autoImplicit false

namespace SyracuseAbsolute


private def realizationTarget (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Unit ⊕ ↥S → Type
  | .inl _ => ℂ
  | .inr p =>
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    PadicAlgCl p.1


private noncomputable instance realizationTargetNormed (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (a : Unit ⊕ ↥S) :
    NormedField (realizationTarget S hS a) :=
  match a with
  | .inl _ => inferInstanceAs (NormedField ℂ)
  | .inr p =>
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    inferInstanceAs (NormedField (PadicAlgCl p.1))


private instance realizationTargetCharZero (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (a : Unit ⊕ ↥S) :
    CharZero (realizationTarget S hS a) :=
  match a with
  | .inl _ => inferInstanceAs (CharZero ℂ)
  | .inr p =>
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    inferInstanceAs (CharZero (PadicAlgCl p.1))


private instance realizationTargetAlgClosed (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (a : Unit ⊕ ↥S) :
    IsAlgClosed (realizationTarget S hS a) :=
  match a with
  | .inl _ => inferInstanceAs (IsAlgClosed ℂ)
  | .inr p =>
    letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    inferInstanceAs (IsAlgClosed (PadicAlgCl p.1))


private noncomputable def realizationRealMap : ℝ →ₐ[ℚ] ℂ :=
  Complex.ofRealAm.restrictScalars ℚ


private noncomputable def realizationPadicMap (p : ℕ) [Fact p.Prime] :
    ℚ_[p] →ₐ[ℚ] PadicAlgCl p :=
  IsScalarTower.toAlgHom ℚ ℚ_[p] (PadicAlgCl p)


private theorem realization_map_det_ne_zero {K C : Type} [Field K] [Field C]
    [CharZero K] [CharZero C] (f : K →ₐ[ℚ] C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (h : B.det ≠ 0) : (f.mapMatrix B).det ≠ 0 := by
  rw [← f.map_det, map_ne_zero_iff f f.injective]
  exact h


private theorem realization_map_int_eval {K C : Type} [Field K] [Field C]
    [CharZero K] [CharZero C] (f : K →ₐ[ℚ] C) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (x : Fin n → ℤ) (i : Fin n) :
    (f.mapMatrix B).mulVec (fun j => (x j : C)) i =
      f (B.mulVec (fun j => (x j : K)) i) := by
  simp only [AlgHom.mapMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    map_sum, map_mul, map_intCast]


theorem realize_systems
    {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j, IsAlgebraic ℚ (L i j)) (dL : L.det ≠ 0)
    (M : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hM : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (M p i j))
    (dM : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (M p).det ≠ 0) :
    ∃ (F : IntermediateField ℚ (AlgebraicClosure ℚ))
      (A : Unit ⊕ ↥S → Matrix (Fin n) (Fin n) F)
      (w : Unit ⊕ ↥S → AbsoluteValue F ℝ),
      FiniteDimensional ℚ F ∧ (∀ i, (A i).det ≠ 0) ∧
      (∀ q : ℚ, w (.inl ()) (algebraMap ℚ F q) = |(q : ℝ)|) ∧
      (∀ (p : ↥S) (q : ℚ),
        haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        w (.inr p) (algebraMap ℚ F q) = ‖(q : ℚ_[p.1])‖) ∧
      (∀ (x : Fin n → ℤ) i, w (.inl ())
        ((A (.inl ())).mulVec (fun u => (x u : F)) i) =
          |L.mulVec (fun u => (x u : ℝ)) i|) ∧
      (∀ (p : ↥S) (x : Fin n → ℤ) i,
        haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
        w (.inr p) ((A (.inr p)).mulVec (fun u => (x u : F)) i) =
          ‖(M p.1).mulVec (fun u => (x u : ℚ_[p.1])) i‖) := by
  let C := realizationTarget S hS
  let B (a : Unit ⊕ ↥S) : Matrix (Fin n) (Fin n) (C a) :=
    match a with
    | .inl _ => realizationRealMap.mapMatrix L
    | .inr p =>
      letI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      (realizationPadicMap p.1).mapMatrix (M p.1)
  have hB (a : Unit ⊕ ↥S) (i j : Fin n) : IsAlgebraic ℚ (B a i j) := by
    cases a with
    | inl _ => exact (hL i j).algHom realizationRealMap
    | inr p =>
      let : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      exact (hM p.1 p.2 i j).algHom (realizationPadicMap p.1)
  have hd (a : Unit ⊕ ↥S) : (B a).det ≠ 0 := by
    cases a with
    | inl _ => exact realization_map_det_ne_zero realizationRealMap L dL
    | inr p =>
      let : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      exact realization_map_det_ne_zero (realizationPadicMap p.1) (M p.1) (dM p.1 p.2)
  obtain ⟨F, A, w, hF, hA, hq, hx⟩ := common_algebraic_normed_forms C B hB hd
  refine ⟨F, A, w, hF, hA, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hq]
    change ‖(q : ℂ)‖ = _
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  · intro p q
    let : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    rw [hq]
    change ‖(q : PadicAlgCl p.1)‖ = _
    rw [← map_ratCast (algebraMap ℚ_[p.1] (PadicAlgCl p.1))]
    exact PadicAlgCl.norm_extends p.1 _
  · intro x i
    have h := hx (.inl ()) (fun u => (x u : ℚ)) i
    simp only [map_intCast] at h
    rw [h]
    change ‖(realizationRealMap.mapMatrix L).mulVec (fun u => (x u : ℂ)) i‖ = _
    rw [realization_map_int_eval]
    exact (Complex.norm_real _).trans (Real.norm_eq_abs _)
  · intro p x i
    let : Fact p.1.Prime := ⟨hS p.1 p.2⟩
    have h := hx (.inr p) (fun u => (x u : ℚ)) i
    simp only [map_intCast] at h
    rw [h]
    change ‖((realizationPadicMap p.1).mapMatrix (M p.1)).mulVec
      (fun u => (x u : PadicAlgCl p.1)) i‖ = _
    rw [realization_map_int_eval]
    exact PadicAlgCl.norm_extends p.1 _

end SyracuseAbsolute

end

-- Source module Absolute/Height.lean
section




set_option autoImplicit false

open scoped BigOperators

namespace SyracuseAbsolute


noncomputable def integerMaxAbs {n : ℕ} (x : Fin n → ℤ) : ℝ :=
  ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ)


def IntegerAffineCover {n : ℕ} (P : (Fin n → ℤ) → ℝ) (δ : ℝ) : Prop :=
  ∃ T : Finset (Submodule ℚ (Fin n → ℚ)),
    (∀ V ∈ T, V ≠ ⊤) ∧
    ∀ x : Fin n → ℤ, x ≠ 0 →
      P x ≤ Height.mulHeight (fun i => (x i : ℚ)) ^ (-δ) →
      ∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V


private theorem finitePlace_intCast_le_one (v : NumberField.FinitePlace ℚ) (z : ℤ) :
    v (z : ℚ) ≤ 1 := by
  have hnat (m : ℕ) : v (m : ℚ) ≤ 1 := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [Nat.cast_succ]
      exact (NumberField.FinitePlace.add_le v _ _).trans (max_le hm (by simp))
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using hnat m
  · simpa only [Int.cast_neg, Int.cast_natCast, NumberField.FinitePlace.coe_apply,
      AbsoluteValue.map_neg] using hnat m


theorem mulHeight_intCast_le_maxAbs {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    Height.mulHeight (fun i => (x i : ℚ)) ≤ integerMaxAbs x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  let : Nonempty (Fin n) := ⟨i⟩
  have hxq : (fun i => (x i : ℚ)) ≠ 0 := by
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    change (x i : ℚ) ≠ 0
    exact_mod_cast hi
  have hfin : (∏ᶠ v : NumberField.FinitePlace ℚ, ⨆ j, v (x j : ℚ)) ≤ 1 := by
    refine (finprod_induction (fun a : ℝ => 0 ≤ a ∧ a ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) ?_).2
    intro v
    exact ⟨le_ciSup_of_le (Finite.bddAbove_range _) i (apply_nonneg v _),
      ciSup_le fun j => finitePlace_intCast_le_one v (x j)⟩
  let : Unique (NumberField.InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩, fun v => by ext; simp⟩
  have hm : Rat.infinitePlace.mult = 1 := by
    unfold NumberField.InfinitePlace.mult
    exact if_pos Rat.isReal_infinitePlace
  rw [NumberField.mulHeight_eq hxq, Fintype.prod_unique,
    show (default : NumberField.InfinitePlace ℚ) = Rat.infinitePlace from rfl, hm, pow_one]
  have hinf₀ : 0 ≤ ⨆ j, Rat.infinitePlace (x j : ℚ) :=
    le_ciSup_of_le (Finite.bddAbove_range _) i (apply_nonneg Rat.infinitePlace _)
  refine (mul_le_of_le_one_right hinf₀ hfin).trans ?_
  refine ciSup_le fun j => ?_
  have hj : (x j).natAbs ≤ Finset.univ.sup (fun k : Fin n => (x k).natAbs) :=
    Finset.le_sup (f := fun k : Fin n => (x k).natAbs) (Finset.mem_univ j)
  simpa only [integerMaxAbs, Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast,
    Nat.cast_natAbs, Int.cast_abs] using (Nat.cast_le.mpr hj : ((x j).natAbs : ℝ) ≤ integerMaxAbs x)


theorem integer_cover_of_affine_cover {n : ℕ} (P : (Fin n → ℤ) → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hcover : IntegerAffineCover P δ) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 → P x < integerMaxAbs x ^ (-δ) →
        ∃ V ∈ T, (fun i => (x i : ℚ)) ∈ V := by
  obtain ⟨T, hT, hcover⟩ := hcover
  refine ⟨T, hT, fun x hx hP => hcover x hx ?_⟩
  exact hP.le.trans (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos _)
    (mulHeight_intCast_le_maxAbs hx) (neg_nonpos.mpr hδ.le))

end SyracuseAbsolute

end

-- Source module Sparse/Places.lean
section




set_option autoImplicit false

namespace SyracuseSparse


def subspace : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det ≠ 0)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det ≠ 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∏ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i|) *
          (∏ p : {p : ℕ // p ∈ S},
            haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
            ∏ i : Fin n, ‖(L_p p.1).mulVec (fun j => (x j : ℚ_[p.1])) i‖) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V



end SyracuseSparse

end

-- Source module Absolute/Systems.lean
section




set_option autoImplicit false

namespace SyracuseAbsolute


def affine_systems : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (F : IntermediateField ℚ (AlgebraicClosure ℚ))
    (A : Unit ⊕ ↥S → Matrix (Fin n) (Fin n) F)
    (w : Unit ⊕ ↥S → AbsoluteValue F ℝ),
    FiniteDimensional ℚ F → (∀ i, (A i).det ≠ 0) →
    (∀ q : ℚ, w (.inl ()) (algebraMap ℚ F q) = |(q : ℝ)|) →
    (∀ (p : ↥S) (q : ℚ),
      haveI : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      w (.inr p) (algebraMap ℚ F q) = ‖(q : ℚ_[p.1])‖) →
    ∀ δ : ℝ, 0 < δ →
    IntegerAffineCover (fun x : Fin n → ℤ =>
      (∏ i, w (.inl ()) ((A (.inl ())).mulVec (fun u => (x u : F)) i)) *
      ∏ p : ↥S, ∏ i, w (.inr p) ((A (.inr p)).mulVec (fun u => (x u : F)) i)) δ


theorem subspace_of_affine_systems (h : affine_systems) : SyracuseSparse.subspace := by
  intro n hn S hS L hL dL M hM dM δ hδ
  obtain ⟨F, A, w, hF, hA, hqReal, hqPadic, hReal, hPadic⟩ :=
    realize_systems S hS L hL dL M hM dM
  obtain ⟨T, hT, hcover⟩ := integer_cover_of_affine_cover _ δ hδ
    (h n hn S hS F A w hF hA hqReal hqPadic δ hδ)
  refine ⟨T, hT, fun x hx hprod => hcover x hx ?_⟩
  simpa only [hReal, hPadic, integerMaxAbs] using hprod

end SyracuseAbsolute

end

-- Source module Absolute/Transfer.lean
section




set_option autoImplicit false

open NumberField IsDedekindDomain Module

namespace SyracuseAbsolute


def rational_affine_cover : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 2 ≤ n →
    ∀ (T : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ),
      (∀ v : InfinitePlace ℚ, (w v.1).LiesOver v.1) →
      (∀ v ∈ T, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1) →
      ∀ L : AbsoluteValue ℚ ℝ → Fin n → Dual F (Fin n → F),
        (∀ v : InfinitePlace ℚ, LinearIndependent F (L v.1)) →
        (∀ v ∈ T, LinearIndependent F (L (FinitePlace.mk v).1)) →
        ∀ δ : ℝ, 0 < δ →
        ∃ E : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ E, V ≠ ⊤) ∧
          ∀ x : Fin n → ℚ, x ≠ 0 →
            (∀ j, x j ∈ (T : Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) →
            (∏ v : InfinitePlace ℚ, (∏ i, w v.1
              (L v.1 i fun j => algebraMap ℚ F (x j))) ^ v.mult) *
              (∏ v ∈ T, ∏ i, w (FinitePlace.mk v).1
                (L (FinitePlace.mk v).1 i fun j => algebraMap ℚ F (x j))) ≤
                  Height.mulHeight x ^ (-δ) →
            ∃ V ∈ E, x ∈ V


noncomputable def placeFamily {α : Type} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a : Unit ⊕ ↥S → α) : AbsoluteValue ℚ ℝ → α :=
  Function.extend (key S hS) a (fun _ => a (.inl ()))


theorem placeFamily_key {α : Type} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a : Unit ⊕ ↥S → α) (j : Unit ⊕ ↥S) :
    placeFamily S hS a (key S hS j) = a j :=
  (key_injective S hS).extend_apply a _ j

open scoped Classical in

theorem product_at_integer {n : ℕ} {F : Type} [Field F] [NumberField F]
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (A : Unit ⊕ ↥S → Matrix (Fin n) (Fin n) F)
    (w : Unit ⊕ ↥S → AbsoluteValue F ℝ) (x : Fin n → ℤ) :
    let W := placeFamily S hS w
    let L := placeFamily S hS (fun j => forms (A j))
    (∏ v : InfinitePlace ℚ, (∏ i, W v.1
        (L v.1 i fun j => algebraMap ℚ F (x j : ℚ))) ^ v.mult) *
      (∏ v ∈ Finset.univ.image (primeIdeal S hS), ∏ i, W (FinitePlace.mk v).1
        (L (FinitePlace.mk v).1 i fun j => algebraMap ℚ F (x j : ℚ))) =
      (∏ i, w (.inl ()) ((A (.inl ())).mulVec (fun u => (x u : F)) i)) *
        ∏ p : ↥S, ∏ i, w (.inr p) ((A (.inr p)).mulVec (fun u => (x u : F)) i) := by
  classical
  dsimp only
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, infinite_mult, pow_one,
    Finset.prod_image (primeIdeal_injective S hS).injOn]
  have hi : Rat.infinitePlace.1 = key S hS (.inl ()) := rfl
  simp only [hi, key_mk, placeFamily_key, forms_apply, map_intCast]


theorem affine_systems_of_rational (h : rational_affine_cover) : affine_systems := by
  classical
  intro n hn S hS F A w hF hA hw₀ hwp δ hδ
  let : FiniteDimensional ℚ F := hF
  let : NumberField F := ⟨⟩
  let T := Finset.univ.image (primeIdeal S hS)
  let W := placeFamily S hS w
  let L := placeFamily S hS (fun j => forms (A j))
  have hWi (v : InfinitePlace ℚ) : (W v.1).LiesOver v.1 := by
    rw [infinite_eq v]
    change (placeFamily S hS w (key S hS (.inl ()))).LiesOver (key S hS (.inl ()))
    rw [placeFamily_key]
    refine ⟨AbsoluteValue.ext fun q => ?_⟩
    exact (hw₀ q).trans (key_real S hS q).symm
  have hWf (v) (hv : v ∈ T) :
      (W (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1 := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    unfold W
    rw [key_mk, placeFamily_key]
    refine ⟨AbsoluteValue.ext fun q => ?_⟩
    exact (hwp p q).trans (key_padic S hS p q).symm
  have hLi (v : InfinitePlace ℚ) : LinearIndependent F (L v.1) := by
    rw [infinite_eq v]
    change LinearIndependent F (placeFamily S hS (fun j => forms (A j)) (key S hS (.inl ())))
    rw [placeFamily_key]
    exact forms_independent (hA _)
  have hLf (v) (hv : v ∈ T) :
      LinearIndependent F (L (FinitePlace.mk v).1) := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    unfold L
    rw [key_mk, placeFamily_key]
    exact forms_independent (hA _)
  obtain ⟨E, hE, he⟩ := h F n hn T W hWi hWf L hLi hLf δ hδ
  refine ⟨E, hE, ?_⟩
  intro x hx hp
  have hxq : (fun i => (x i : ℚ)) ≠ 0 := by
    intro hc
    apply hx
    funext i
    have hi : (x i : ℚ) = 0 := congrFun hc i
    exact_mod_cast hi
  refine he _ hxq (fun i => Subalgebra.intCast_mem _ (x i)) ?_
  exact (product_at_integer S hS A w x).trans_le hp

end SyracuseAbsolute

end

-- Source module Absolute/Affine.lean
section




set_option autoImplicit false

namespace SyracuseAbsolute


theorem affine_cover : rational_affine_cover := by
  intro F _ _ n hn T w hwInf hwFin L hLInf hLFin δ hδ
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact NumberField.exists_finset_submodule_of_integer_of_affineProd_le
    T w hwInf hwFin L hLInf hLFin hδ


theorem p_adic_subspace_theorem : SyracuseSparse.subspace :=
  subspace_of_affine_systems (affine_systems_of_rational affine_cover)

end SyracuseAbsolute

end

/-!
# A bounded combination detecting a finite family of subspaces
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- Among one more scalar than the number of subspaces, one detects the new vector. -/
private theorem detect_scalar {M : Type} [AddCommGroup M] [Module ℚ M]
    (T : Finset (Submodule ℚ M)) (x z : M) :
    ∃ a : ℕ, a ≤ T.card ∧ ∀ V ∈ T, x + (a : ℚ) • z ∈ V → z ∈ V := by
  classical
  let scalars := Finset.range (T.card + 1)
  let bad (V : Submodule ℚ M) : Finset ℕ :=
    scalars.filter fun (a : ℕ) => x + (a : ℚ) • z ∈ V ∧ z ∉ V
  have hbad (V : Submodule ℚ M) : (bad V).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨haV, hnV⟩ := (Finset.mem_filter.mp ha).2
    have hbV := (Finset.mem_filter.mp hb).2.1
    by_contra hab
    have hs : ((a : ℚ) - (b : ℚ)) • z ∈ V := by
      rw [sub_smul, show (a : ℚ) • z - (b : ℚ) • z =
        (x + (a : ℚ) • z) - (x + (b : ℚ) • z) by abel]
      exact V.sub_mem haV hbV
    have hn : (a : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have hz := V.smul_mem ((a : ℚ) - (b : ℚ))⁻¹ hs
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hz
    exact hnV hz
  have hu : (T.biUnion bad).card ≤ T.card := calc
    _ ≤ ∑ V ∈ T, (bad V).card := Finset.card_biUnion_le
    _ ≤ ∑ _V ∈ T, 1 := Finset.sum_le_sum fun V _ => hbad V
    _ = T.card := by simp
  have hlt : (T.biUnion bad).card < scalars.card := by
    simpa only [scalars, Finset.card_range] using Nat.lt_succ_of_le hu
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, Nat.le_of_lt_succ (Finset.mem_range.mp ha), ?_⟩
  intro V hV hx
  by_contra hz
  exact hav (Finset.mem_biUnion.mpr ⟨V, hV, Finset.mem_filter.mpr ⟨ha, hx, hz⟩⟩)

/-- One bounded combination detects which subspaces contain the entire family. -/
theorem detect_combination {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M]
    (T : Finset (Submodule ℚ M)) (w : ι → M) :
    ∃ c : ι → ℕ, (∀ j, c j ≤ T.card) ∧
      ∀ V ∈ T, (∑ j, (c j : ℚ) • w j) ∈ V ↔ ∀ j, w j ∈ V := by
  classical
  have h (s : Finset ι) : ∃ c : ι → ℕ, (∀ j, c j ≤ T.card) ∧
      ∀ V ∈ T, (∑ j ∈ s, (c j : ℚ) • w j) ∈ V ↔ ∀ j ∈ s, w j ∈ V := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
    | @insert i s his ih =>
      obtain ⟨c, hc, hdet⟩ := ih
      let y := ∑ j ∈ s, (c j : ℚ) • w j
      obtain ⟨a, ha, hnew⟩ := detect_scalar T y (w i)
      let d := Function.update c i a
      have hsum : (∑ j ∈ insert i s, (d j : ℚ) • w j) = y + (a : ℚ) • w i := by
        have hs : (∑ j ∈ s, (d j : ℚ) • w j) = y := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun h => his (h ▸ hj)
          simp only [d, Function.update_of_ne hji]
        rw [Finset.sum_insert his, hs, show d i = a from Function.update_self i a c, add_comm]
      refine ⟨d, fun j => ?_, ?_⟩
      · by_cases he : j = i
        · subst j
          simpa only [d, Function.update_self] using ha
        · simpa only [d, Function.update_of_ne he] using hc j
      · intro V hV
        rw [hsum]
        constructor
        · intro hy j hj
          have hz := hnew V hV hy
          have hy' : y ∈ V := by simpa using V.sub_mem hy (V.smul_mem (a : ℚ) hz)
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hz
          · exact (hdet V hV).mp hy' j hj
        · intro hv
          refine V.add_mem ((hdet V hV).mpr fun j hj => hv j (Finset.mem_insert_of_mem hj)) ?_
          exact V.smul_mem _ (hv i (Finset.mem_insert_self _ _))
  simpa only [Finset.mem_univ, true_implies] using h Finset.univ

/-- A nonzero bounded combination of an independent penultimate family detects its span. -/
theorem detect_penultimate {N : ℕ} (hN : 2 ≤ N)
    (T : Finset (Submodule ℚ (Fin N → ℚ))) (hT : ∀ V ∈ T, V ≠ ⊤)
    (w : Fin (N - 1) → Fin N → ℚ) (hw : LinearIndependent ℚ w) :
    ∃ c : Fin (N - 1) → ℕ, (∀ j, c j ≤ T.card + 1) ∧
      (∑ j, (c j : ℚ) • w j) ≠ 0 ∧
      ∀ V ∈ T, (∑ j, (c j : ℚ) • w j) ∈ V →
        Submodule.span ℚ (Set.range w) = V := by
  classical
  obtain ⟨c, hc, hd⟩ := detect_combination (insert ⊥ T) w
  refine ⟨c, fun j => (hc j).trans (Finset.card_insert_le _ _), ?_, ?_⟩
  · intro hy
    have hbot : (∑ j, (c j : ℚ) • w j) ∈ (⊥ : Submodule ℚ (Fin N → ℚ)) := by
      rw [hy]
      exact Submodule.zero_mem _
    let j : Fin (N - 1) := ⟨0, by omega⟩
    apply hw.ne_zero j
    simpa using (hd ⊥ (Finset.mem_insert_self _ _)).mp hbot j
  · intro V hV hy
    have hall := (hd V (Finset.mem_insert_of_mem hV)).mp hy
    have hle : Submodule.span ℚ (Set.range w) ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
    have hs : Module.finrank ℚ (Submodule.span ℚ (Set.range w)) = N - 1 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hw
    have ht : Module.finrank ℚ V < N := by simpa using Submodule.finrank_lt (hT V hV)
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)

end SubspaceTheorem

/-!
# The fixed local rows and their product
-/

set_option autoImplicit false

namespace SubspaceTheorem

variable {N : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
  (L : Matrix (Fin N) (Fin N) ℝ)
  (P : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
  (e : Fin N → ℚ) (f : ℕ → Fin N → ℚ) (δ : ℝ)

/-- The weighted constraints on a single rational vector, with a real multiplier. -/
def weightedTest (Q : ℕ) (B : ℝ) (y : Fin N → ℚ) : Prop :=
  (∀ i, |L.mulVec (fun r => (y r : ℝ)) i| ≤ B * (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e i : ℝ)) ∧
  ∀ (p : ℕ) (hp : p ∈ S),
    haveI : Fact p.Prime := ⟨hS p hp⟩
    ∀ i, ‖(P p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (f p i : ℝ)

/-- The full product over the selected places before dividing by any heights. -/
noncomputable def placeProduct (y : Fin N → ℚ) : ℝ :=
  (∏ i, |L.mulVec (fun r => (y r : ℝ)) i|) *
    ∏ p : ↥S,
      haveI : Fact p.1.Prime := ⟨hS _ p.2⟩
      ∏ i, ‖(P p.1).mulVec (fun r => (y r : ℚ_[p.1])) i‖

end SubspaceTheorem

/-!
# Integer combinations at the finite places

A common positive denominator for a finite family is obtained
from the product of its individual denominators. The ultrametric
inequality bounds the norm of the corresponding integer sum.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- Integer combinations preserve integrality away from the allowed denominator primes. -/
theorem shift_integral_sum {N : ℕ} {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (w : ι → Fin N → ℚ) (a : ι → ℤ) (hint : ∀ j, IsSIntVec S (w j)) :
    IsSIntVec S (fun t => ∑ j, (a j : ℚ) * w j t) := by
  classical
  choose d hd hdS hz using hint
  choose z hz using hz
  let D := ∏ j, d j
  have hdiv (j : ι) : d j ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  choose e he using hdiv
  refine ⟨D, Finset.prod_pos (fun j _ => hd j), ?_, ?_⟩
  · intro p hp hpD
    obtain ⟨j, _, hj⟩ := hp.prime.exists_mem_finset_dvd hpD
    exact hdS j p hp hj
  · intro t
    refine ⟨∑ j, a j * (e j : ℤ) * z j t, ?_⟩
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [he j, Nat.cast_mul]
    push_cast
    calc
      _ = (a j : ℚ) * (e j : ℚ) * ((d j : ℚ) * w j t) := by ring
      _ = _ := by rw [hz]

/-- An integer combination of p-adically bounded terms preserves the common bound. -/
theorem shift_padic_sum_le {ι : Type*} [Fintype ι] (p : ℕ) [Fact p.Prime]
    (a : ι → ℤ) (x : ι → ℚ_[p]) (T : ℝ) (hT : 0 ≤ T) (h : ∀ j, ‖x j‖ ≤ T) :
    ‖∑ j, (a j : ℚ_[p]) * x j‖ ≤ T := by
  classical
  have hall (s : Finset ι) : ‖∑ j ∈ s, (a j : ℚ_[p]) * x j‖ ≤ T := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, norm_zero] using hT
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      apply (Padic.nonarchimedean _ _).trans (max_le ?_ ih)
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖x j‖ := mul_le_mul_of_nonneg_right (Padic.norm_int_le_one _) (norm_nonneg _)
        _ ≤ T := by simpa only [one_mul] using h j
  exact hall Finset.univ

end SubspaceTheorem

/-!
# Weighted local tests for integer combinations
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

variable {N : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
  (L : Matrix (Fin N) (Fin N) ℝ)
  (P : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
  (e : Fin N → ℚ) (f : ℕ → Fin N → ℚ) (δ : ℝ)

/-- Matrix rows commute with integer combinations after casting the rational coordinates. -/
private theorem weighted_row_sum {K : Type} [Field K] [CharZero K]
    (A : Matrix (Fin N) (Fin N) K) (w : Fin (N - 1) → Fin N → ℚ)
    (c : Fin (N - 1) → ℕ) (i : Fin N) :
    A.mulVec (fun r => ((∑ j, (c j : ℚ) • w j) r : K)) i =
      ∑ j, (c j : K) * A.mulVec (fun r => (w j r : K)) i := by
  have h : (fun r => ((∑ j, (c j : ℚ) • w j) r : K)) =
      ∑ j, (c j : K) • (fun r => (w j r : K)) := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
  rw [h]
  change (A.mulVecLin (∑ j, (c j : K) • (fun r => (w j r : K)))) i = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.mulVecLin_apply, smul_eq_mul]

/-- An integer combination of admissible vectors satisfies the combined real bound and all the
original finite bounds. -/
theorem weightedTest_sum (Q M : ℕ) (hQ : 0 < Q) (w : Fin (N-1) → Fin N → ℚ)
    (hi : ∀ j, IsSIntVec S (w j)) (hw : ∀ j, weightedTest S hS L P e f δ Q 1 (w j))
    (c : Fin (N-1) → ℕ) (hc : ∀ j, c j ≤ M) :
    let y := ∑ j, (c j : ℚ) • w j
    IsSIntVec S y ∧ weightedTest S hS L P e f δ Q (((N-1 : ℕ) : ℝ) * (M : ℝ)) y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hy : (∑ j, (c j : ℚ) • w j) = (fun t => ∑ j, ((c j : ℤ) : ℚ) * w j t) := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
    rw [hy]
    exact shift_integral_sum S w (fun j => (c j : ℤ)) hi
  · intro i
    rw [weighted_row_sum]
    calc
      _ ≤ ∑ j, |(c j : ℝ) * L.mulVec (fun r => (w j r : ℝ)) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (N - 1), (M : ℝ) * (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e i : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
        exact mul_le_mul (by exact_mod_cast hc j) (by simpa only [one_mul] using (hw j).1 i)
          (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring
  · intro p hp
    let : Fact p.Prime := ⟨hS p hp⟩
    intro i
    rw [weighted_row_sum]
    simpa only [Int.cast_natCast] using
      shift_padic_sum_le p (fun j => (c j : ℤ))
        (fun j => (P p).mulVec (fun r => (w j r : ℚ_[p])) i) _
        (Real.rpow_nonneg (by exact_mod_cast hQ.le) _)
        (fun j => (hw j).2 p hp i)

end SubspaceTheorem

/-!
# Coordinate growth for the weighted tests

Bounds for the transformed vectors give bounds for their coordinates by
applying the inverse local matrices.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- A row sum of the inverse matrix bounds the corresponding coordinate norm. -/
private theorem norm_coord_le_inverse_row {K : Type*} [NormedField K] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) (ha : A.det ≠ 0) (x : Fin N → K) (T : ℝ)
    (hx : ∀ j, ‖A.mulVec x j‖ ≤ T) (i : Fin N) :
    ‖x i‖ ≤ (∑ j, ‖(A⁻¹) i j‖) * T := by
  have he : A⁻¹.mulVec (A.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
      Matrix.one_mulVec]
  calc
    ‖x i‖ = ‖∑ j, (A⁻¹) i j * (A.mulVec x j)‖ := by
      exact congrArg (fun z : Fin N → K => ‖z i‖) he.symm
    _ ≤ ∑ j, ‖(A⁻¹) i j * (A.mulVec x j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖(A⁻¹) i j‖ * T :=
      Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- A finite family of real numbers has a common natural upper bound. -/
private theorem exists_nat_bound {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∃ C : ℕ, ∀ i, a i ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := exists_nat_gt (∑ i, |a i|)
  refine ⟨C, fun i => (le_abs_self _).trans (le_trans ?_ hC.le)⟩
  exact Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)

variable {N : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
  (L : Matrix (Fin N) (Fin N) ℝ)
  (P : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
  (e : Fin N → ℚ) (f : ℕ → Fin N → ℚ) (δ : ℝ)

/-- A fixed power controls the coordinates of every vector satisfying the weighted test. -/
theorem coordinate_growth (hL : L.det = 1)
    (hP : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (P p).det = 1) (hδ : 0 < δ) :
    ∃ A Q₀ : ℕ, 0 < A ∧ 2 ≤ Q₀ ∧
      ∀ (Q : ℕ), Q₀ ≤ Q → ∀ (B : ℝ), 1 ≤ B → ∀ y : Fin N → ℚ,
        weightedTest S hS L P e f δ Q B y →
        (∀ i, |(y i : ℝ)| ≤ B * (Q : ℝ)^A) ∧
        ∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i, ‖(y i : ℚ_[p])‖ ≤ (Q : ℝ)^A := by
  let exponent : Fin N ⊕ (↥S × Fin N) → ℝ
    | .inl i => e i
    | .inr (p, i) => f p.1 i
  let row : Fin N ⊕ (↥S × Fin N) → ℝ
    | .inl i => ∑ j, ‖(L⁻¹) i j‖
    | .inr (p, i) =>
      let : Fact p.1.Prime := ⟨hS p.1 p.2⟩
      ∑ j, ‖((P p.1)⁻¹) i j‖
  obtain ⟨a, ha⟩ := exists_nat_bound exponent
  obtain ⟨C, hC⟩ := exists_nat_bound row
  refine ⟨a + 1, max 2 C, Nat.succ_pos a, le_max_left _ _, ?_⟩
  intro Q hQ B hB y hy
  rcases hy with ⟨hreal, hfinite⟩
  have hQ1 : (1 : ℝ) ≤ Q := by
    exact_mod_cast (show 1 ≤ Q from (by decide : 1 ≤ (2 : ℕ)).trans ((le_max_left 2 C).trans hQ))
  have hCQ : (C : ℝ) ≤ Q := by exact_mod_cast (le_max_right 2 C).trans hQ
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hpowers (v : Fin N ⊕ (↥S × Fin N)) : (Q : ℝ) ^ exponent v ≤ (Q : ℝ)^a := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hQ1 (ha v)
  have hsmall : (Q : ℝ) ^ (-δ) ≤ 1 := by
    calc
      _ ≤ (Q : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (neg_nonpos.mpr hδ.le)
      _ = 1 := Real.rpow_zero _
  refine ⟨?_, ?_⟩
  · intro i
    have htest (j : Fin N) : ‖L.mulVec (fun r => (y r : ℝ)) j‖ ≤ B * (Q : ℝ)^a := by
      rw [Real.norm_eq_abs]
      exact (hreal j).trans (mul_le_mul (mul_le_of_le_one_right hB0 hsmall)
        (hpowers (.inl j)) (by positivity) hB0)
    calc
      |(y i : ℝ)| = ‖(y i : ℝ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ row (.inl i) * (B * (Q : ℝ)^a) :=
        norm_coord_le_inverse_row L (by rw [hL]; exact one_ne_zero) _ _ htest i
      _ ≤ (Q : ℝ) * (B * (Q : ℝ)^a) :=
        mul_le_mul_of_nonneg_right ((hC (.inl i)).trans hCQ) (by positivity)
      _ = B * (Q : ℝ)^(a + 1) := by rw [pow_succ']; ring
  · intro p hp
    let : Fact p.Prime := ⟨hS p hp⟩
    intro i
    have htest (j : Fin N) : ‖(P p).mulVec (fun r => (y r : ℚ_[p])) j‖ ≤ (Q : ℝ)^a :=
      (hfinite p hp j).trans (hpowers (.inr (⟨p, hp⟩, j)))
    calc
      _ ≤ row (.inr (⟨p, hp⟩, i)) * (Q : ℝ)^a :=
        norm_coord_le_inverse_row (P p) (by rw [hP p hp]; exact one_ne_zero) _ _ htest i
      _ ≤ (Q : ℝ) * (Q : ℝ)^a :=
        mul_le_mul_of_nonneg_right ((hC (.inr (⟨p, hp⟩, i))).trans hCQ) (by positivity)
      _ = (Q : ℝ)^(a + 1) := (pow_succ' _ _).symm

end SubspaceTheorem

/-!
# Denominator bounds for the grid

At a prime dividing a reduced denominator, the local norm is the
corresponding prime-power factor of the denominator.
-/

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-- A prime factor of the reduced denominator determines the entire local norm. -/
private theorem grid_norm_of_dvd_den (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ≠ 0)
    (hd : p ∣ x.den) : ‖(x : ℚ_[p])‖ = (p : ℝ) ^ (x.den.factorization p) := by
  have hp : p.Prime := Fact.out
  have hn : ¬ p ∣ x.num.natAbs :=
    fun h => Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hd x.reduced
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hx, padicValRat_def, padicValInt,
    padicValNat.eq_zero_of_not_dvd hn, Nat.factorization_def _ hp]
  simp only [Nat.cast_zero, zero_sub, neg_neg, zpow_natCast, Rat.cast_pow, Rat.cast_natCast]

/-- Uniform local bounds control every reduced denominator of an integral vector away from the listed primes. -/
theorem sIntVec_den_le_pow {N : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (w : Fin N → ℚ)
    (hw : IsSIntVec S w) (U : ℝ) (hU : 1 ≤ U)
    (hn : ∀ (p : ℕ) (hp : p ∈ S),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ i : Fin N, ‖(w i : ℚ_[p])‖ ≤ U) :
    ∀ i : Fin N, ((w i).den : ℝ) ≤ U ^ S.card := by
  intro i
  obtain ⟨d, hd, hdS, hz⟩ := hw
  obtain ⟨z, hz⟩ := hz i
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hfrac : w i = (z : ℚ) / (d : ℚ) :=
    (eq_div_iff hdq).mpr (by rwa [mul_comm])
  have hzdiv : w i = Rat.divInt z (d : ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hfrac
  have hdvd : (w i).den ∣ d := by
    rw [hzdiv]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z (d : ℤ))
  have hmem (p : ℕ) (hp : p ∈ (w i).den.primeFactors) :
      p.Prime ∧ p ∣ (w i).den := (Nat.mem_primeFactors_of_ne_zero (w i).den_nz).mp hp
  have hsub : (w i).den.primeFactors ⊆ S := by
    intro p hp
    obtain ⟨hpp, hpd⟩ := hmem p hp
    exact hdS p hpp (hpd.trans hdvd)
  calc
    ((w i).den : ℝ) =
        ∏ p ∈ (w i).den.primeFactors, (p : ℝ) ^ ((w i).den.factorization p) := by
      have hf : (w i).den.factorization.prod (· ^ ·) = (w i).den := by
        simp [(w i).den_nz]
      simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun n : ℕ => (n : ℝ)) hf.symm
    _ ≤ ∏ _ ∈ (w i).den.primeFactors, U := by
      refine Finset.prod_le_prod (fun p _ => by positivity) ?_
      intro p hp
      obtain ⟨hpp, hpd⟩ := hmem p hp
      let : Fact p.Prime := ⟨hS p (hsub hp)⟩
      have hi : w i ≠ 0 := by
        intro he
        rw [he, Rat.den_zero] at hpd
        exact hpp.ne_one (Nat.dvd_one.mp hpd)
      rw [← grid_norm_of_dvd_den p (w i) hi hpd]
      exact hn p (hsub hp) i
    _ = U ^ (w i).den.primeFactors.card := Finset.prod_const U
    _ ≤ _ := pow_le_pow_right₀ hU (Finset.card_le_card hsub)

end SubspaceTheorem

/-!
# Clearing denominators at the selected places

The product of the reduced coordinate denominators clears an integral
vector away from the selected primes and preserves its local product.
-/

set_option autoImplicit false

open scoped BigOperators

namespace SubspaceTheorem

variable {N : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
  (L : Matrix (Fin N) (Fin N) ℝ)
  (P : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])

/-- The norm of an ordinary natural number at one of the selected primes. -/
private noncomputable def selectedNorm (D : ℕ) (p : ↥S) : ℝ :=
  let : Fact p.val.Prime := ⟨hS p.val p.property⟩
  ‖(D : ℚ_[p.val])‖

/-- The finite norms multiply to the reciprocal of a positive denominator supported on the selected primes. -/
private theorem selectedNorm_prod (D : ℕ) (hD : D ≠ 0)
    (hs : D.primeFactors ⊆ S) :
    (∏ p : ↥S, selectedNorm S hS D p) = (D : ℝ)⁻¹ := by
  classical
  have hnorm (p : ↥S) :
      selectedNorm S hS D p = ((p.val : ℝ) ^ D.factorization p.val)⁻¹ := by
    let : Fact p.val.Prime := ⟨hS p.val p.property⟩
    change ‖(D : ℚ_[p.val])‖ = _
    rw [← Rat.cast_natCast, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hD),
      padicValRat.of_nat, ← Nat.factorization_def _ (hS p.val p.property), zpow_neg, zpow_natCast]
    simp
  have hfactor : (∏ p ∈ D.primeFactors, (p : ℝ) ^ D.factorization p) = (D : ℝ) := by
    have h : D.factorization.prod (· ^ ·) = D := by simp [hD]
    simpa only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun n : ℕ => (n : ℝ)) h
  have hSfactor : (∏ p ∈ S, (p : ℝ) ^ D.factorization p) = (D : ℝ) := by
    rw [← hfactor]
    symm
    apply Finset.prod_subset hs
    intro p _ hp
    have hz : D.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rw [hz, pow_zero]
  simp_rw [hnorm]
  rw [Finset.prod_inv_distrib,
    Finset.prod_coe_sort S (fun p : ℕ => (p : ℝ) ^ D.factorization p), hSfactor]

/-- The product of the local rows at one selected finite place. -/
private noncomputable def selectedRows (y : Fin N → ℚ) (p : ↥S) : ℝ :=
  let : Fact p.val.Prime := ⟨hS p.val p.property⟩
  ∏ i, ‖(P p.val).mulVec (fun r => (y r : ℚ_[p.val])) i‖

/-- Multiplying by a positive natural with selected prime factors leaves the full product unchanged. -/
private theorem placeProduct_nat_smul (D : ℕ) (hD : 0 < D) (hs : D.primeFactors ⊆ S)
    (y : Fin N → ℚ) :
    placeProduct S hS L P (fun i => (D : ℚ) * y i) = placeProduct S hS L P y := by
  let scaled : Fin N → ℚ := fun i => (D : ℚ) * y i
  have hre : (∏ i, |L.mulVec (fun j => (scaled j : ℝ)) i|) =
      (D : ℝ)^N * ∏ i, |L.mulVec (fun j => (y j : ℝ)) i| := by
    have hcast : (fun j => (scaled j : ℝ)) = (D : ℝ) • (fun j => (y j : ℝ)) := by
      funext j
      simp [scaled]
    rw [hcast, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfin (p : ↥S) : selectedRows S hS P scaled p =
      selectedNorm S hS D p ^ N * selectedRows S hS P y p := by
    let : Fact p.val.Prime := ⟨hS p.val p.property⟩
    have hcast : (fun j => (scaled j : ℚ_[p.val])) =
        (D : ℚ_[p.val]) • (fun j => (y j : ℚ_[p.val])) := by
      funext j
      simp [scaled]
    change (∏ i, ‖(P p.val).mulVec (fun r => (scaled r : ℚ_[p.val])) i‖) =
      ‖(D : ℚ_[p.val])‖^N * ∏ i, ‖(P p.val).mulVec (fun r => (y r : ℚ_[p.val])) i‖
    rw [hcast, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  change (∏ i, |L.mulVec (fun j => (scaled j : ℝ)) i|) *
      (∏ p, selectedRows S hS P scaled p) =
    (∏ i, |L.mulVec (fun j => (y j : ℝ)) i|) * (∏ p, selectedRows S hS P y p)
  rw [hre]
  simp_rw [hfin]
  rw [Finset.prod_mul_distrib, Finset.prod_pow, selectedNorm_prod S hS D hD.ne' hs,
    mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ (by positivity : (D : ℝ) ≠ 0), one_pow, one_mul]

/-- The reduced coordinate denominators have no prime factors outside the allowed set. -/
private theorem clear_den_supported (y : Fin N → ℚ) (hi : IsSIntVec S y) :
    ∀ (i : Fin N) (p : ℕ), p.Prime → p ∣ (y i).den → p ∈ S := by
  obtain ⟨d, hd, hs, hz⟩ := hi
  intro i p hprime hp
  obtain ⟨z, hz⟩ := hz i
  have hfrac : y i = (z : ℚ) / (d : ℚ) :=
    (eq_div_iff (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0)).mpr (by rwa [mul_comm])
  have hdiv : (y i).den ∣ d := by
    rw [show y i = Rat.divInt z (d : ℤ) by simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hfrac]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z (d : ℤ))
  exact hs p hprime (hp.trans hdiv)

/-- Clearing the reduced denominators preserves the local product and bounds the integral height. -/
theorem clear_coordinates (A Q : ℕ) (hQ : 1 ≤ Q) (B : ℝ) (hB : 1 ≤ B)
    (y : Fin N → ℚ) (hy : y ≠ 0) (hi : IsSIntVec S y)
    (hr : ∀ i, |(y i : ℝ)| ≤ B * (Q : ℝ)^A)
    (hp : ∀ (p : ℕ) (hp : p ∈ S),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ i, ‖(y i : ℚ_[p])‖ ≤ (Q : ℝ)^A) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧
      placeProduct S hS L P (fun i => (x i : ℚ)) = placeProduct S hS L P y ∧
      ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ≤ B * (Q : ℝ)^(A*(S.card*N+1)) ∧
      ∀ V : Submodule ℚ (Fin N → ℚ), (fun i => (x i : ℚ)) ∈ V → y ∈ V := by
  classical
  let D := ∏ i : Fin N, (y i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (y i).pos
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdvd (i : Fin N) : (y i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hDsupport : D.primeFactors ⊆ S := by
    have hsupport (s : Finset (Fin N)) :
        ∀ p, p.Prime → p ∣ ∏ i ∈ s, (y i).den → p ∈ S := by
      induction s using Finset.induction_on with
      | empty =>
        intro p hprime hp
        rw [Finset.prod_empty] at hp
        exact (hprime.ne_one (Nat.dvd_one.mp hp)).elim
      | @insert i s hi' ih =>
        intro p hprime hp
        rw [Finset.prod_insert hi'] at hp
        exact (hprime.dvd_mul.mp hp).elim (clear_den_supported S y hi i p hprime) (ih p hprime)
    intro p hp
    obtain ⟨hprime, hpd⟩ := (Nat.mem_primeFactors_of_ne_zero hD.ne').mp hp
    exact hsupport Finset.univ p hprime hpd
  let x : Fin N → ℤ := fun i => (y i).num * (D / (y i).den : ℕ)
  have hxcast (i : Fin N) : (x i : ℚ) = (D : ℚ) * y i := by
    have hd : ((y i).den : ℚ) ≠ 0 := by exact_mod_cast (y i).den_nz
    simp only [x, Int.cast_mul, Int.cast_natCast]
    calc
      ((y i).num : ℚ) * ((D / (y i).den : ℕ) : ℚ) =
          (D : ℚ) * (((y i).num : ℚ) / ((y i).den : ℚ)) := by
        rw [← mul_div_assoc]
        apply (eq_div_iff hd).mpr
        rw [mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (hdvd i), mul_comm]
      _ = (D : ℚ) * y i := by rw [Rat.num_div_den]
  have hx : x ≠ 0 := by
    intro h
    apply hy
    funext i
    have he := hxcast i
    rw [h, Pi.zero_apply, Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hDq
  have hden : (D : ℝ) ≤ (Q : ℝ)^(A*(S.card*N)) := by
    have hU : 1 ≤ (Q : ℝ)^A := one_le_pow₀ (by exact_mod_cast hQ)
    calc
      (D : ℝ) = ∏ i : Fin N, ((y i).den : ℝ) := by simp only [D, Nat.cast_prod]
      _ ≤ ∏ _ : Fin N, ((Q : ℝ)^A)^S.card := Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i _ => sIntVec_den_le_pow hS y hi _ hU hp i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_assoc]
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · simp_rw [hxcast]
    exact placeProduct_nat_smul S hS L P D hD hDsupport y
  · obtain ⟨i, hi'⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
      (fun j => (x j).natAbs)
    have hcast : (x j : ℝ) = (D : ℝ) * (y j : ℝ) := by exact_mod_cast hxcast j
    rw [hj, Nat.cast_natAbs, Int.cast_abs, hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    calc
      _ ≤ (D : ℝ) * (B * (Q : ℝ)^A) := mul_le_mul_of_nonneg_left (hr j) (by positivity)
      _ ≤ (Q : ℝ)^(A*(S.card*N)) * (B * (Q : ℝ)^A) :=
        mul_le_mul_of_nonneg_right hden (mul_nonneg (zero_le_one.trans hB) (by positivity))
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
  · intro V hV
    have hscaled : (D : ℚ) • y ∈ V := by
      have hfn : (fun i => (x i : ℚ)) = (D : ℚ) • y := funext hxcast
      rwa [← hfn]
    simpa only [smul_smul, inv_mul_cancel₀ hDq, one_smul] using V.smul_mem (D : ℚ)⁻¹ hscaled

end SubspaceTheorem

/-!
# The product bound in the fixed-weight problem

The exponent is fixed before the finite cover. The coefficient
bound of the detector affects only the subsequent cutoff.
-/

set_option autoImplicit false

namespace SubspaceTheorem

variable {N : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
  (L : Matrix (Fin N) (Fin N) ℝ)
  (P : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
  (e : Fin N → ℚ) (f : ℕ → Fin N → ℚ) (δ : ℝ)

/-- The sum of the weights vanishes on precisely the selected primes. -/
private theorem weight_product_one
    (hsum : (∑ i, e i) + (∑ p ∈ S, ∑ i, f p i) = 0) {q : ℝ} (hq : 0 < q) :
    (∏ i, q ^ (e i : ℝ)) * (∏ p : ↥S, ∏ i, q ^ (f p.1 i : ℝ)) = 1 := by
  have ht : (∑ i, (e i : ℝ)) + (∑ p ∈ S, ∑ i, (f p i : ℝ)) = 0 := by
    exact_mod_cast hsum
  rw [Finset.prod_coe_sort S (fun p => ∏ i, q ^ (f p i : ℝ))]
  simp_rw [← Real.rpow_sum_of_pos hq]
  rw [← Real.rpow_add hq, ht, Real.rpow_zero]

/-- A single test gives a product saving independent of the size of its coordinates. -/
theorem weightedTest_product
    (hsum : (∑ i, e i) + (∑ p ∈ S, ∑ i, f p i) = 0)
    {Q : ℕ} (hQ : 0 < Q) {B : ℝ} (hB : 0 ≤ B) {y : Fin N → ℚ}
    (ht : weightedTest S hS L P e f δ Q B y) :
    placeProduct S hS L P y ≤ B ^ N * (Q : ℝ) ^ (-(N : ℝ) * δ) := by
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  unfold placeProduct
  calc
    _ ≤ (∏ i, B * (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e i : ℝ)) *
        ∏ p : ↥S, ∏ i, (Q : ℝ) ^ (f p.1 i : ℝ) := by
      refine mul_le_mul ?_ ?_ ?_ ?_
      · exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ht.1 i)
      · refine Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _)) ?_
        intro p _
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ht.2 p.1 p.2 i)
      · exact Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      · exact Finset.prod_nonneg (fun _ _ => by positivity)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_assoc, weight_product_one S e f hsum hq, mul_one, mul_pow,
        ← Real.rpow_mul_natCast hq.le, neg_mul, neg_mul, mul_comm δ]

open Filter in
/-- One positive exponent absorbs every fixed coefficient bound for all large scales. -/
theorem test_exponent {n E : ℕ} (hn : 0 < n) (hE : 0 < E)
    {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℝ, 1 ≤ B →
      ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → 0 < Q → ∀ H : ℝ, 0 < H →
        H ≤ B * (Q : ℝ) ^ E →
        B ^ n * (Q : ℝ) ^ (-(n : ℝ) * d) < H ^ (-ε) := by
  let t := (n : ℝ) * d / 2
  let ε := t / (E : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε, he, ?_⟩
  intro B hB
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hlim : Tendsto (fun Q : ℕ => (Q : ℝ) ^ t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q₀, hlarge⟩ := eventually_atTop.1 (hlim.eventually (eventually_gt_atTop (B^n * B^ε)))
  refine ⟨Q₀, ?_⟩
  intro Q hQ hq H hp hH
  have hq' : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hε : (E : ℝ) * ε = t := mul_div_cancel₀ t (by positivity)
  refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_nonpos hp hH (neg_nonpos.mpr he.le))
  rw [Real.rpow_neg (by positivity), ← one_div, lt_div_iff₀ (by positivity)]
  rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_natCast_mul hq'.le, hε,
    mul_mul_mul_comm, ← Real.rpow_add hq',
    show -(n : ℝ) * d + t = -t by unfold t; ring,
    Real.rpow_neg hq'.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  exact hlarge Q hQ

end SubspaceTheorem

/-!
# Propositions in the finite-subspaces reduction

Each proposition reproduces the specified public signature,
including the generated weight shift in the final target.
They introduce no facts about the matrices.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- Algebraic compound forms and recovery of the small subspace from its hyperplane.
Source https://prove2.me/theorems/7e14447c-110a-4195-9dbd-b4f93d73ed01 -/
def minors_and_recovery : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (k : ℕ) (_hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (_hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1),
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    2 ≤ N ∧
    (compoundMatrixFin (r := r) L_inf).det = 1 ∧
    (∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) L_inf i j)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      (compoundMatrixFin (r := r) (L_p p)).det = 1 ∧
      ∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) (L_p p) i j)) ∧
    ∃ recover : Submodule ℚ (Fin N → ℚ) → Submodule ℚ (Fin n → ℚ),
      ∀ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v →
        recover (compoundHyperplaneFin hkn v) = Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ∧
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤

/-- The compound-frame construction and its final gap.
Source https://prove2.me/theorems/04259a3d-6139-5225-9e4a-5810b76aea53 -/
def compound_gap : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (k : ℕ) (_hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (_htilde_sum : (∑ i : Fin n, e_tilde i) + (∑ p ∈ S, ∑ i : Fin n, (e_p p i : ℝ)) = 0)
    (C0 c1 δ1 : ℝ) (_hC0 : 0 < C0) (_hc1 : 0 < c1) (_hδ1 : 0 < δ1),
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    let E_inf : Fin N → ℝ := compoundWeightReal e_tilde
    let E_p : ℕ → Fin N → ℚ := fun p => compoundWeightRat (e_p p)
    ((∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0) ∧
    ∃ (hN : 2 ≤ N) (Q_sep : ℕ) (C0' c1' : ℝ),
      2 ≤ Q_sep ∧ 0 < C0' ∧ 0 < c1' ∧
      ∀ (Q : ℕ), Q_sep ≤ Q → ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        Monotone lam →
        (∏ j : Fin n, lam j ≤ C0) →
        (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun s => (v j s : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun s => (v j s : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
          LinearIndependent ℚ w ∧
          (∀ j : Fin N, 0 < μ j) ∧
          Monotone μ ∧
          (∏ j : Fin N, μ j ≤ C0') ∧
          (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) ∧
          (∀ j : Fin N, IsSIntVec S (w j)) ∧
          (∀ j i : Fin N, |(compoundMatrixFin (r := r) L_inf).mulVec (fun s => (w j s : ℝ)) i| ≤
            μ j * (Q : ℝ) ^ (E_inf i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin N, ‖(compoundMatrixFin (r := r) (L_p p)).mulVec (fun s => (w j s : ℚ_[p])) i‖ ≤
              (Q : ℝ) ^ (E_p p i : ℝ)) ∧
          Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) = compoundHyperplaneFin hkn v

/-- Integer changes of basis and a product-one archimedean scaling.
Source https://prove2.me/theorems/952ed9d5-f577-5739-a999-b8b20770221a -/
def scale_selection : Prop :=
  ∀
    (N : ℕ) (_hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (_hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' c1' δ1 : ℝ) (_hC0' : 0 < C0') (_hc1' : 0 < c1') (_hδ1 : 0 < δ1),
    ∃ (Q_shift : ℕ) (C3 : ℝ),
      2 ≤ Q_shift ∧ 0 < C3 ∧
      ∀ (Q : ℕ), Q_shift ≤ Q → ∀ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
        LinearIndependent ℚ w →
        (∀ j : Fin N, 0 < μ j) →
        Monotone μ →
        (∏ j : Fin N, μ j ≤ C0') →
        (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) →
        (∀ j : Fin N, IsSIntVec S (w j)) →
        (∀ j i : Fin N, |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ μ j * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin N, ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        ∃ (ρ : Fin N → ℝ) (w' : Fin (N - 1) → Fin N → ℚ),
          (∀ i : Fin N, 0 < ρ i) ∧
          (∏ i : Fin N, ρ i = 1) ∧
          (∀ i : Fin N, μ ⟨0, by omega⟩ ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ ⟨0, by omega⟩ ^ N) ∧
          LinearIndependent ℚ w' ∧
          Submodule.span ℚ (Set.range w') = Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) ∧
          (∀ j : Fin (N - 1), IsSIntVec S (w' j)) ∧
          (∀ j : Fin (N - 1), ∀ i : Fin N,
            |L_inf.mulVec (fun r => (w' j r : ℝ)) i| ≤
              C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j : Fin (N - 1), ∀ i : Fin N,
              ‖(L_p p).mulVec (fun r => (w' j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ))

/-- Finiteness of the penultimate hyperplanes at a fixed rational weight.
Source https://prove2.me/theorems/e9754e80-116f-513f-94fe-1c1750bb86f9 -/
def finite_hyperplanes : Prop :=
  ∀
    (N : ℕ) (_hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin N → ℚ) (e_p : ℕ → Fin N → ℚ)
    (_hsum : (∑ i : Fin N, e_inf i) + (∑ p ∈ S, ∑ i : Fin N, e_p p i) = 0)
    (δ : ℝ) (_hδ : 0 < δ),
    ∃ (Q0 : ℕ) (ℋ : Finset (Submodule ℚ (Fin N → ℚ))),
      2 ≤ Q0 ∧
      (∀ H ∈ ℋ, H ≠ ⊤) ∧
      ∀ (Q : ℕ), Q0 ≤ Q → ∀ (w : Fin (N - 1) → Fin N → ℚ),
        LinearIndependent ℚ w →
        (∀ j : Fin (N - 1), IsSIntVec S (w j)) →
        (∀ j : Fin (N - 1), ∀ i : Fin N,
          |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j : Fin (N - 1), ∀ i : Fin N,
            ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        Submodule.span ℚ (Set.range w) ∈ ℋ

/-- The bounded-range gap result for all ranks in the original space.
Source https://prove2.me/theorems/fd7ca8e7-80d2-5ca8-9575-4e778e6cb8ac -/
def bounded_scales : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (_hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 Q_max : ℕ) (_hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (_hC0 : 0 < C0) (_hc1 : 0 < c1) (_hδ1 : 0 < δ1),
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T_small : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T_small, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q → Q < Q_max →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, IsSIntVec S (v j)) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          ∃ V ∈ T_small, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V

/-- Finiteness of gap subspaces in the original space at every scale.
Source https://prove2.me/theorems/7b66a341-050a-49c4-bd05-809f4e81e520 -/
def finite_subspaces : Prop :=
  ∀
    (n : ℕ) (_hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (_hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (_hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (_hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (_hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (_hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 : ℕ) (_hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (_hC0 : 0 < C0) (_hc1 : 0 < c1) (_hδ1 : 0 < δ1),
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) →
          ∃ V ∈ T, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V

end SubspaceTheorem

/-!
# Finitely many penultimate spans at fixed weights

Apply the integer-vector theorem at an exponent independent of the
coefficient bound used to detect simultaneous membership. The choice
of scale comes after that of the finite family of subspaces.
-/

set_option autoImplicit false

namespace SubspaceTheorem

/-- The largest absolute coordinate of a nonzero integer vector is positive. -/
private theorem positive_maximum {N : ℕ} {x : Fin N → ℤ} (hx : x ≠ 0) :
    0 < ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hp : 0 < (x i).natAbs := Int.natAbs_pos.mpr hi
  exact Nat.cast_pos.mpr (hp.trans_le (Finset.le_sup
    (f := fun i => (x i).natAbs) (Finset.mem_univ i)))

/-- The integer-vector theorem yields the fixed-weight penultimate hyperplane conclusion. -/
theorem finite_hyperplanes_of_subspace (hc : SyracuseSparse.subspace) : finite_hyperplanes := by
  classical
  intro N hN S hS L hLa hL P hPa hP e f hsum δ hδ
  obtain ⟨A, q, hA, hq, hg⟩ := coordinate_growth S hS L P e f δ hL hP hδ
  have hE : 0 < A * (S.card * N + 1) := by positivity
  obtain ⟨ε, hε, he⟩ := test_exponent (n := N) (by omega) hE hδ
  obtain ⟨T, hT, hcov⟩ := hc N hN S hS L hLa (by rw [hL]; exact one_ne_zero)
    P hPa (fun p _ hp => by rw [hP p hp]; exact one_ne_zero) ε hε
  let M := T.card + 1
  let B := ((N-1 : ℕ) : ℝ) * (M : ℝ)
  have hB : 1 ≤ B := by
    have h : (1 : ℕ) ≤ (N-1) * M := Nat.mul_pos (by omega) (Nat.succ_pos _)
    unfold B
    exact_mod_cast h
  obtain ⟨r, hr⟩ := he B hB
  refine ⟨max q r, T, hq.trans (le_max_left _ _), hT, ?_⟩
  intro Q hQ w hw hi hR hp
  have hqQ := (max_le_iff.mp hQ).1
  have hQ' : 0 < Q := by omega
  obtain ⟨c, hcoeff, hne, hdet⟩ := detect_penultimate hN T hT w hw
  let y := ∑ j, (c j : ℚ) • w j
  have ht (j) : weightedTest S hS L P e f δ Q 1 (w j) := by
    refine ⟨fun i => ?_, fun p h => hp p h j⟩
    rw [one_mul]
    exact hR j i
  obtain ⟨hiy, hty⟩ := weightedTest_sum S hS L P e f δ Q M hQ' w hi ht c hcoeff
  obtain ⟨hry, hpy⟩ := hg Q hqQ B hB y hty
  obtain ⟨x, hx, heq, hsize, hmem⟩ :=
    clear_coordinates S hS L P A Q hQ' B hB y hne hiy hry hpy
  have hprod := weightedTest_product S hS L P e f δ hsum hQ' (zero_le_one.trans hB) hty
  have hs := hr Q (max_le_iff.mp hQ).2 hQ' _ (positive_maximum hx) hsize
  have hsmall := heq.trans_le hprod |>.trans_lt hs
  obtain ⟨V, hV, hv⟩ := hcov x hx (by simpa only [placeProduct, Rat.cast_intCast] using hsmall)
  exact (hdet V hV (hmem V hv)).symm ▸ hV

end SubspaceTheorem

open SubspaceTheorem

theorem solution
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin N → ℚ) (e_p : ℕ → Fin N → ℚ)
    (hsum : (∑ i : Fin N, e_inf i) + (∑ p ∈ S, ∑ i : Fin N, e_p p i) = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Q0 : ℕ) (ℋ : Finset (Submodule ℚ (Fin N → ℚ))),
      2 ≤ Q0 ∧
      (∀ H ∈ ℋ, H ≠ ⊤) ∧
      ∀ (Q : ℕ), Q0 ≤ Q → ∀ (w : Fin (N - 1) → Fin N → ℚ),
        LinearIndependent ℚ w →
        (∀ j : Fin (N - 1), IsSIntVec S (w j)) →
        (∀ j : Fin (N - 1), ∀ i : Fin N,
          |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ (Q : ℝ) ^ (-δ) * (Q : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j : Fin (N - 1), ∀ i : Fin N,
            ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        Submodule.span ℚ (Set.range w) ∈ ℋ :=
  finite_hyperplanes_of_subspace SyracuseAbsolute.p_adic_subspace_theorem
    N hN S hS L_inf hL_inf_alg hL_inf_det L_p hL_p_alg hL_p_det e_inf e_p hsum δ hδ
