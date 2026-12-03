-- Prove2me | solution 1 for one_way_pure_level_product_moment
-- status  : ACCEPTED   (prove)
-- author  : @Abhishek Anand
-- created : 2026-12-03T02:26:52.219613+00:00
-- url     : https://prove2.me/submissions/25dc0469-c954-4650-a418-fd30b9911142

import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.SymmDiff
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
set_option maxHeartbeats 1800000
/-
This is a subset of Rares Buhai's SumOfSquares library.
Copyright 2026 Rares Buhai. Licensed under Apache 2.0. See LICENSE.
https://github.com/raresbuhai/sos-lean/tree/5a99d854396fd0c28fbf8af0346983e46400f655

We found the proof through Lean Pool. We used the original repository
at the commit above to minimize dependencies. The 26 source files
are the import closure of Toolkit/Product/Hypercontractivity.lean.
upstream.sha256 records the original bytes. compatibility.diff
records the proof script changes for Lean 4.33.1. The declarations'
mathematical statements are preserved. Verification rebuilds the
vendored modules and replays them along with the OneWay modules.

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
namespace OneWay.Counting
theorem growth (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : (n:ℝ)*x ≤ 1/2) :
    (1+x)^n ≤ 2 := by
  have aux (m : ℕ) : (1+x)^m * (1 - (m:ℝ)*x) ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)).trans ih
      nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (sq_nonneg x)]
  have := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - (n:ℝ)*x by linarith)
    (show 0 ≤ (1+x)^n by positivity)
  linarith [aux n]


end OneWay.Counting
section
/- SumOfSquares.Finset -/
 

namespace Finset

@[to_additive sum_add_sum_eq_two_nsmul_sum_add_sum
   ]
theorem prod_mul_prod_eq_sq_mul_prod {ι M : Type*} [DecidableEq ι] [CommMonoid M] (w : ι → M)
    (S T : Finset ι) :
    (∏ i ∈ S, w i) * ∏ i ∈ T, w i = (∏ i ∈ S ∩ T, w i) ^ 2 * ∏ i ∈ symmDiff S T, w i := by
  have hU : S ∪ T = symmDiff S T ∪ S ∩ T := (symmDiff_sup_inf S T).symm
  rw [← prod_union_inter, hU,
    prod_union (show Disjoint (symmDiff S T) (S ∩ T) from disjoint_symmDiff_inf S T), sq]
  ac_rfl

theorem two_mul_lagrange {R ι : Type*} [CommRing R] (s : Finset ι) (u v : ι → R) :
    2 * ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 := by
  have e : ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2 + ∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * v i ^ 2 -
        2 * ∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have h1 : ∑ i ∈ s, ∑ j ∈ s, u i ^ 2 * v j ^ 2 = (∑ i ∈ s, u i ^ 2) * ∑ j ∈ s, v j ^ 2 :=
    (sum_mul_sum _ _ _ _).symm
  have h2 : ∑ i ∈ s, ∑ j ∈ s, u j ^ 2 * v i ^ 2 = (∑ i ∈ s, u i ^ 2) * ∑ j ∈ s, v j ^ 2 := by
    rw [sum_comm]
    exact (sum_mul_sum _ _ _ _).symm
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (u i * v i) * (u j * v j) = (∑ i ∈ s, u i * v i) ^ 2 := by
    rw [sq, sum_mul_sum]
  rw [e, h1, h2, h3]
  ring

theorem two_mul_chebyshev {R ι : Type*} [CommRing R] (s : Finset ι) (w a b : ι → R) :
    2 * ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * (a i * b i) -
        (∑ i ∈ s, w i * a i) * ∑ i ∈ s, w i * b i) =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((a i - a j) * (b i - b j)) := by
  have e : ∀ i j, w i * w j * ((a i - a j) * (b i - b j)) =
      w j * (w i * (a i * b i)) + w i * (w j * (a j * b j)) -
        w i * a i * (w j * b j) - w i * b i * (w j * a j) := fun i j ↦ by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

section Singleton

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}

theorem symmDiff_singleton_of_mem (h : i ∈ S) : symmDiff S {i} = S.erase i := by
  rw [symmDiff_of_ge (singleton_subset_iff.2 h), sdiff_singleton_eq_erase]

theorem symmDiff_singleton_of_notMem (h : i ∉ S) : symmDiff S {i} = insert i S := by
  rw [(disjoint_singleton_right.2 h).symmDiff_eq_sup, sup_eq_union, union_singleton]

end Singleton

@[to_additive sum_powersetCard_one
   ]
theorem prod_powersetCard_one {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : Finset ι → M) :
    ∏ t ∈ s.powersetCard 1, f t = ∏ i ∈ s, f {i} := by
  rw [powersetCard_one, prod_map]
  rfl

theorem sum_powersetCard_succ_sum {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (s : Finset ι)
    (m : ℕ) (F : Finset ι → ι → M) :
    ∑ S ∈ s.powersetCard (m + 1), ∑ i ∈ S, F S i =
      ∑ T ∈ s.powersetCard m, ∑ i ∈ s \ T, F (insert i T) i := by
  rw [sum_comm' (t' := s) (s' := fun i ↦ (s.powersetCard (m + 1)).filter (i ∈ ·)) ?_,
    sum_comm' (t' := s) (s' := fun i ↦ (s.powersetCard m).filter (i ∉ ·)) ?_]
  · refine sum_congr rfl fun i hi ↦ ?_
    symm
    refine sum_nbij' (insert i) (fun S ↦ S.erase i) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powersetCard] at hT ⊢
      exact ⟨⟨insert_subset hi hT.1.1, by rw [card_insert_of_notMem hT.2, hT.1.2]⟩,
        mem_insert_self _ _⟩
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      exact ⟨⟨(erase_subset _ _).trans hS.1.1, by rw [card_erase_of_mem hS.2, hS.1.2]; rfl⟩,
        notMem_erase _ _⟩
    · intro T hT
      exact erase_insert (mem_filter.1 hT).2
    · intro S hS
      exact insert_erase (mem_filter.1 hS).2
    · intro T _
      rfl
  · intro T i
    simp only [mem_filter, mem_powersetCard, mem_sdiff]
    grind
  · intro S i
    simp only [mem_filter, mem_powersetCard]
    grind

theorem sum_sum_filter_mem {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (I : Finset ι)
    (L : Finset (Finset ι)) (g : Finset ι → M) :
    ∑ i ∈ I, ∑ S ∈ L with i ∈ S, g S = ∑ S ∈ L, #(I ∩ S) • g S := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, sum_const]

theorem card_filter_card_le {ι : Type*} [Fintype ι] (d : ℕ) :
    #{S : Finset ι | #S ≤ d} = ∑ k ∈ range (d + 1), (Fintype.card ι).choose k := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (d + 1))
    fun S hS ↦ mem_range.2 (Nat.lt_succ_iff.2 (mem_filter.1 hS).2)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← card_univ, ← card_powersetCard, powersetCard_eq_filter, powerset_univ, filter_filter]
  congr 1
  exact filter_congr fun S _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Nat.lt_succ_iff.1 (mem_range.1 hk), h⟩⟩

theorem prod_ite_ite {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    {I S : Finset ι} (hS : S ⊆ Iᶜ) (x y w : ι → M) :
    ∏ j, (if j ∈ I then x j else if j ∈ S then y j else w j) =
      (∏ j ∈ I, x j) * ((∏ j ∈ S, y j) * ∏ j ∈ Iᶜ \ S, w j) := by
  rw [prod_ite, prod_ite]
  congr 2
  · ext j
    simp
  · congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hj ↦ mem_compl.1 (hS hj)
  · congr 1
    ext j
    simp

theorem sum_powerset_sdiff {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (S : Finset ι)
    (g : Finset ι → Finset ι → M) :
    ∑ T ∈ S.powerset, g T (S \ T) = ∑ T ∈ S.powerset, g (S \ T) T := by
  refine sum_nbij' (S \ ·) (S \ ·) (fun T _ ↦ mem_powerset.2 sdiff_subset)
    (fun T _ ↦ mem_powerset.2 sdiff_subset)
    (fun T hT ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT))
    (fun T hT ↦ Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT)) fun T hT ↦ ?_
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hT)]

theorem sum_powerset_powerset_reindex {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] (G : Finset ι → Finset ι → Finset ι → M) :
    ∑ I : Finset ι, ∑ S ∈ Iᶜ.powerset, ∑ T ∈ S.powerset, G (I ∪ T) T (S \ T) =
      ∑ W : Finset ι, ∑ T ∈ W.powerset, ∑ T' ∈ Wᶜ.powerset, G W T T' := by
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨⟨x.1.1 ∪ x.2, x.2⟩, x.1.2 \ x.2⟩)
    (fun y ↦ ⟨⟨y.1.1 \ y.1.2, y.1.2 ∪ y.2⟩, y.1.2⟩) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨⟨I, S⟩, T⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h ⊢
    refine ⟨subset_union_right, fun j hj ↦ ?_⟩
    rw [mem_sdiff] at hj
    simp only [mem_compl, mem_union, not_or]
    exact ⟨mem_compl.1 (h.1 hj.1), hj.2⟩
  · rintro ⟨⟨W, T⟩, T'⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h ⊢
    refine ⟨fun j hj ↦ ?_, subset_union_left⟩
    simp only [mem_compl, mem_sdiff, not_and, not_not]
    rcases mem_union.1 hj with hj | hj
    · exact fun _ ↦ hj
    · exact fun hW ↦ absurd hW (mem_compl.1 (h.2 hj))
  · rintro ⟨⟨I, S⟩, T⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h
    have hIT : Disjoint I T := disjoint_left.2 fun j hI hT ↦ mem_compl.1 (h.1 (h.2 hT)) hI
    simp only [union_sdiff_cancel_right hIT, union_sdiff_of_subset h.2]
  · rintro ⟨⟨W, T⟩, T'⟩ h
    simp only [mem_sigma, mem_univ, mem_powerset, true_and] at h
    have hTT : Disjoint T T' := disjoint_left.2 fun j hT hT' ↦ mem_compl.1 (h.2 hT') (h.1 hT)
    simp only [sdiff_union_of_subset h.1, union_sdiff_cancel_left hTT]

theorem pow_mul_pow_sub_pow_eq_sum {R : Type*} [CommRing R] (P : ℕ → R) (r l m : ℕ) :
    P (r + l + m) ^ l * P r ^ m - P (r + l) ^ (l + m) =
      ∑ a ∈ range l, ∑ b ∈ range m,
        (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
          (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b) * P (r + l + m) ^ (l - 1 - a) *
            P (r + l) ^ a) := by
  
  have inner : ∀ a, ∑ b ∈ range m,
      (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
        (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b)) =
      P (r + a) ^ m * P (r + l + m) - P (r + a + 1) ^ m * P (r + l) := fun a ↦ by
    have h := sum_range_sub (fun b ↦ P (r + a) ^ b * P (r + a + 1) ^ (m - b) * P (r + l + b)) m
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, add_zero, one_mul] at h
    rw [← h]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [mem_range] at hb
    rw [show m - b = m - 1 - b + 1 by omega, show m - (b + 1) = m - 1 - b by omega,
      show r + l + (b + 1) = r + l + b + 1 by ring]
    ring
  
  have h := sum_range_sub' (fun a ↦ P (r + a) ^ m * P (r + l + m) ^ (l - a) * P (r + l) ^ a) l
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, add_zero] at h
  rw [show P (r + l + m) ^ l * P r ^ m - P (r + l) ^ (l + m) =
    P r ^ m * P (r + l + m) ^ l - P (r + l) ^ m * P (r + l) ^ l by ring, ← h]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mem_range] at ha
  have e : ∑ b ∈ range m, (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
      (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b) * P (r + l + m) ^ (l - 1 - a) *
        P (r + l) ^ a) =
      (∑ b ∈ range m, (P (r + a) * P (r + l + b + 1) - P (r + a + 1) * P (r + l + b)) *
        (P (r + a) ^ b * P (r + a + 1) ^ (m - 1 - b))) *
        (P (r + l + m) ^ (l - 1 - a) * P (r + l) ^ a) := by
    rw [sum_mul]
    exact sum_congr rfl fun b _ ↦ by ring
  rw [e, inner, show l - a = l - 1 - a + 1 by omega, show l - (a + 1) = l - 1 - a by omega,
    show r + (a + 1) = r + a + 1 by ring]
  ring

theorem sum_range_sum_range_two_mul {R : Type*} [CommRing R] (l m : ℕ) :
    ∑ a ∈ range l, ∑ b ∈ range m, 2 * ((l : R) + b - a) = l * m * (l + m) := by
  have h₁ : ∀ n : ℕ, ∑ b ∈ range n, (b : R) * 2 = n * (n - 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  have h₂ : ∀ a : ℕ, ∑ b ∈ range m, 2 * ((l : R) + b - a) =
      (2 * m * l + m * (m - 1)) - m * (a * 2) := fun a ↦ by
    simp only [show ∀ b : ℕ, 2 * ((l : R) + b - a) = 2 * (l - a) + b * 2 from fun b ↦ by ring,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul, h₁]
    ring
  simp only [h₂, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, h₁]
  ring

end Finset

namespace Fintype

open Finset

theorem prod_add_smul {ι K R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K]
    [CommSemiring R] [Algebra K R] (c : K) (x y : ι → R) :
    ∏ j, (x j + c • y j) = ∑ J : Finset ι, c ^ #J • ∏ j, if j ∈ J then y j else x j := by
  rw [Finset.prod_congr rfl fun j _ ↦ add_comm (x j) (c • y j), Fintype.prod_add]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← prod_mul_prod_compl J fun j ↦ if j ∈ J then y j else x j,
    Finset.prod_congr rfl fun j hj ↦ if_pos hj,
    Finset.prod_congr rfl fun j hj ↦ if_neg (mem_compl.1 hj)]
  simp only [Algebra.smul_def, prod_mul_distrib, prod_const, map_pow]
  ring

end Fintype

end
section
/- SumOfSquares.SumsOfSquares -/


theorem IsSumSq.exists_list {R : Type*} [AddMonoid R] [Mul R] {h : R} (hh : IsSumSq h) :
    ∃ L : List R, h = (L.map fun q ↦ q * q).sum := by
  induction hh with
  | zero => exact ⟨[], by simp⟩
  | sq_add a _ ih =>
    obtain ⟨L, rfl⟩ := ih
    exact ⟨a :: L, by simp⟩

theorem IsSumSq.list_sum_mul_self {R : Type*} [AddMonoid R] [Mul R] (L : List R) :
    IsSumSq (L.map fun q ↦ q * q).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simpa using IsSumSq.sq_add a ih

theorem IsSumSq.sq {R : Type*} [CommSemiring R] (x : R) : IsSumSq (x ^ 2) :=
  (IsSquare.sq x).isSumSq

theorem IsSumSq.ofNat {R : Type*} [NonAssocSemiring R] (n : ℕ) [n.AtLeastTwo] :
    IsSumSq (ofNat(n) : R) :=
  Nat.cast_ofNat (R := R) (n := n) ▸ IsSumSq.natCast n

theorem IsSumSq.pow {R : Type*} [CommSemiring R] {x : R} (hx : IsSumSq x) (n : ℕ) :
    IsSumSq (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsSumSq.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem IsSumSq.map {R S F : Type*} [Mul R] [AddZeroClass R] [Mul S] [AddZeroClass S]
    [FunLike F R S] [MulHomClass F R S] [AddMonoidHomClass F R S] {s : R} (hs : IsSumSq s)
    (f : F) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add _ ih

theorem IsSumSq.smul {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {c : R} {s : A}
    (hc : IsSumSq c) (hs : IsSumSq s) : IsSumSq (c • s) := by
  rw [Algebra.smul_def]
  exact (hc.map (algebraMap R A)).mul hs

theorem IsFormallyReal.eq_zero_of_list_sum_mul_self_eq_zero {R : Type*} [Ring R]
    [IsFormallyReal R] {L : List R} (h : (L.map fun a ↦ a * a).sum = 0) : ∀ a ∈ L, a = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hL := IsSumSq.list_sum_mul_self L
    have hb := eq_zero_of_add_right (IsSumSq.mul_self b) hL h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact IsReduced.eq_zero a ⟨2, by rwa [sq]⟩
    · exact ih (eq_zero_of_add_left (IsSumSq.mul_self b) hL h) a ha

end
section
/- SumOfSquares.MvPolynomial -/
 

namespace Finsupp

variable {σ : Type*}

private theorem exists_fin_option_of_degree_le {d : ℕ} {m : σ →₀ ℕ} (hm : m.degree ≤ d) :
    ∃ c : Fin d → Option σ, (∑ j, (c j).elim 0 fun i ↦ Finsupp.single i 1) = m := by
  classical
  induction d generalizing m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact ((Finsupp.degree_eq_zero_iff m).1 (Nat.le_zero.1 hm)).symm
  | succ d ih =>
    by_cases h0 : m = 0
    · exact ⟨fun _ ↦ none, by simp [h0]⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h0
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
    have hdeg : (m - Finsupp.single i 1).degree ≤ d := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨c, hc⟩ := ih hdeg
    refine ⟨Fin.cons (Option.some i) c, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Option.elim_some, hc]
    rw [add_comm, hsplit]

theorem card_le_of_degree_le [Fintype σ] (s : Finset (σ →₀ ℕ)) {d : ℕ}
    (h : ∀ m ∈ s, m.degree ≤ d) : s.card ≤ (Fintype.card σ + 1) ^ d := by
  classical
  let F : (Fin d → Option σ) → (σ →₀ ℕ) :=
    fun c ↦ ∑ j, (c j).elim 0 fun i ↦ Finsupp.single i 1
  calc s.card ≤ (Finset.univ.image F).card := by
        refine Finset.card_le_card fun m hm ↦ ?_
        obtain ⟨c, hc⟩ := exists_fin_option_of_degree_le (h m hm)
        exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (Fintype.card σ + 1) ^ d := by
        simp [Finset.card_univ, Fintype.card_option]

theorem exists_add_eq_of_degree_le_add {m n : ℕ} {β : σ →₀ ℕ} (hβ : β.degree ≤ m + n) :
    ∃ γ δ : σ →₀ ℕ, γ + δ = β ∧ γ.degree ≤ m ∧ δ.degree ≤ n := by
  classical
  induction m generalizing β with
  | zero => exact ⟨0, β, zero_add β, by simp, by omega⟩
  | succ m ih =>
    by_cases h0 : β = 0
    · exact ⟨0, 0, by simp [h0], by simp, by simp⟩
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 h0
    have hle : Finsupp.single i 1 ≤ β :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    have hsplit : β - Finsupp.single i 1 + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
    have hdeg := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at hdeg
    obtain ⟨γ, δ, hγδ, hγ, hδ⟩ := ih (β := β - Finsupp.single i 1) (by omega)
    refine ⟨γ + Finsupp.single i 1, δ, ?_, ?_, hδ⟩
    · rw [add_right_comm, hγδ, hsplit]
    · rw [map_add, Finsupp.degree_single]
      omega

theorem sum_single_one_apply [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ j ∈ S, single j 1 : σ →₀ ℕ) i = if i ∈ S then 1 else 0 := by
  simp only [Finset.sum_apply', single_apply, Finset.sum_ite_eq']

theorem support_sum_single_one (S : Finset σ) : (∑ j ∈ S, single j 1 : σ →₀ ℕ).support = S := by
  classical
  ext j
  simp [mem_support_iff, sum_single_one_apply]

theorem sum_single_one_injective :
    Function.Injective fun S : Finset σ ↦ (∑ j ∈ S, single j 1 : σ →₀ ℕ) := fun S T h ↦ by
  simpa only [support_sum_single_one] using congrArg support h

theorem degree_sum_single_one (S : Finset σ) :
    (∑ j ∈ S, single j 1 : σ →₀ ℕ).degree = S.card := by
  simp [map_sum, degree_single]

theorem card_support_le_degree (m : σ →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.2 (mem_support_iff.1 hi)

end Finsupp

namespace MvPolynomial

variable {σ : Type*}

theorem totalDegree_list_sum_le {R : Type*} [CommSemiring R] {l : List (MvPolynomial σ R)} {k : ℕ}
    (h : ∀ p ∈ l, p.totalDegree ≤ k) : l.sum.totalDegree ≤ k := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (h p List.mem_cons_self)
      (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

theorem totalDegree_aeval_le {τ R : Type*} [CommSemiring R] (φ : σ → MvPolynomial τ R) {e : ℕ}
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (p : MvPolynomial σ R) :
    (aeval φ p).totalDegree ≤ p.totalDegree * e := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hm' : (m.sum fun _ e ↦ e) ≤ p.totalDegree := le_totalDegree hm
  calc ∑ j ∈ m.support, (φ j ^ m j).totalDegree ≤ ∑ j ∈ m.support, m j * e :=
        Finset.sum_le_sum fun j _ ↦ (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hφ j))
    _ = (m.sum fun _ e ↦ e) * e := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * e := Nat.mul_le_mul_right _ hm'

theorem totalDegree_rename_of_injective {τ R : Type*} [CommSemiring R] {e : σ → τ}
    (he : Function.Injective e) (p : MvPolynomial σ R) :
    (rename e p).totalDegree = p.totalDegree := by
  rw [← weightedTotalDegree_one, ← weightedTotalDegree_one,
    weightedTotalDegree_rename_of_injective he]
  rfl

theorem eq_sum_C_coeff_mul_map_monomial {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {F : MvPolynomial σ A} {S : Finset (σ →₀ ℕ)} (hS : F.support ⊆ S) :
    F = ∑ β : S, C (F.coeff β) * (monomial (β : σ →₀ ℕ) (1 : R)).map (algebraMap R A) := by
  rw [Finset.sum_coe_sort S fun β ↦ C (F.coeff β) * (monomial β (1 : R)).map (algebraMap R A)]
  conv_lhs => rw [F.as_sum, Finset.sum_subset hS fun β _ hβ ↦ by
    rw [notMem_support_iff.1 hβ, monomial_zero]]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_monomial, map_one, C_mul_monomial, mul_one]

theorem totalDegree_monomial_one {R : Type*} [CommSemiring R] [Nontrivial R] (s : σ →₀ ℕ) :
    (monomial s (1 : R)).totalDegree = s.degree := by
  rw [totalDegree_monomial _ one_ne_zero]
  rfl

section Bounds

variable {R : Type*} [CommSemiring R] {p q : MvPolynomial σ R} {m n : ℕ}

theorem totalDegree_add_le_of_le (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ max m n :=
  (totalDegree_add _ _).trans (max_le_max hp hq)

theorem totalDegree_mul_le_of_le (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) :
    (p * q).totalDegree ≤ m + n :=
  (totalDegree_mul _ _).trans (add_le_add hp hq)

theorem totalDegree_pow_le_of_le (n : ℕ) (hp : p.totalDegree ≤ m) :
    (p ^ n).totalDegree ≤ n * m :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left n hp)

theorem totalDegree_C_mul_le (a : R) (p : MvPolynomial σ R) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  rw [C_mul']
  exact totalDegree_smul_le a p

theorem totalDegree_prod_le_of_le {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R} {d : ℕ}
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∏ i ∈ s, f i).totalDegree ≤ s.card * d :=
  (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (smul_eq_mul _ _))

theorem prod_X_eq_monomial {ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, X (v i) : MvPolynomial σ R) = monomial (∑ i ∈ s, Finsupp.single (v i) 1) 1 :=
  (monomial_sum_one _ _).symm

theorem totalDegree_prod_X [Nontrivial R] {ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, X (v i) : MvPolynomial σ R).totalDegree = s.card := by
  rw [prod_X_eq_monomial, totalDegree_monomial_one, map_sum]
  simp [Finsupp.degree_single]

theorem totalDegree_prod_X_le {ι : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, X (v i) : MvPolynomial σ R).totalDegree ≤ s.card :=
  (totalDegree_prod_le_of_le s fun _ _ ↦ (totalDegree_monomial_le _ _).trans_eq
    (Finsupp.sum_single_index rfl)).trans_eq (mul_one _)

theorem isHomogeneous_sum_X_sq [Fintype σ] : (∑ i, X i ^ 2 : MvPolynomial σ R).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i 2

theorem totalDegree_sum_X_sq_le [Fintype σ] :
    (∑ i, X i ^ 2 : MvPolynomial σ R).totalDegree ≤ 2 :=
  isHomogeneous_sum_X_sq.totalDegree_le

theorem totalDegree_sum_C_mul_monomial_le {S : Finset (σ →₀ ℕ)} {t : ℕ}
    (hS : ∀ β ∈ S, β.degree ≤ t) (c : S → R) :
    (∑ β : S, C (c β) * monomial (β : σ →₀ ℕ) (1 : R)).totalDegree ≤ t :=
  totalDegree_finsetSum_le fun β _ ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_monomial_le _ _).trans (hS β β.2))

theorem sum_const_C_mul {α : Type*} (A : Finset α) (c : R) (p : MvPolynomial σ R) :
    ∑ _a ∈ A, C c * p = C (A.card * c) * p := by
  rw [Finset.sum_const, nsmul_eq_mul, map_mul, map_natCast, mul_assoc]

theorem totalDegree_esymm_le [Fintype σ] (n : ℕ) : (esymm σ R n).totalDegree ≤ n := by
  rw [esymm]
  exact totalDegree_finsetSum_le fun S hS ↦
    (totalDegree_prod_X_le S id).trans (Finset.mem_powersetCard.1 hS).2.le

theorem sum_C_mul_prod_X_eq_sum_monomial (L : Finset (Finset σ)) (f : Finset σ → R) :
    ∑ S ∈ L, C (f S) * ∏ i ∈ S, X i = ∑ S ∈ L, monomial (∑ j ∈ S, Finsupp.single j 1) (f S) :=
  Finset.sum_congr rfl fun S _ ↦ by rw [prod_X_eq_monomial S fun i ↦ i, C_mul_monomial, mul_one]

theorem le_one_of_mem_support_sum_C_mul_prod_X (L : Finset (Finset σ)) (f : Finset σ → R)
    {β : σ →₀ ℕ} (hβ : β ∈ (∑ S ∈ L, C (f S) * ∏ i ∈ S, X i).support) (i : σ) : β i ≤ 1 := by
  classical
  rw [sum_C_mul_prod_X_eq_sum_monomial] at hβ
  obtain ⟨S, -, hβS⟩ := Finset.mem_biUnion.1 (support_sum hβ)
  rw [Finset.mem_singleton.1 (support_monomial_subset hβS), Finsupp.sum_single_one_apply]
  split_ifs <;> simp

theorem eval_prod_X_indicator [DecidableEq σ] (T U : Finset σ) :
    eval (fun i ↦ if i ∈ T then (1 : R) else 0) (∏ i ∈ U, X i) = if U ⊆ T then 1 else 0 := by
  rw [map_prod]
  simp only [eval_X]
  rw [Finset.prod_boole]
  rfl

theorem totalDegree_sum_C_mul_prod_X_le {L : Finset (Finset σ)} {d : ℕ}
    (hL : ∀ S ∈ L, S.card ≤ d) (f : Finset σ → R) :
    (∑ S ∈ L, C (f S) * ∏ i ∈ S, X i).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun S hS ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_prod_X_le S fun i ↦ i).trans (hL S hS))

end Bounds

section DegreeOf

variable {R : Type*} [CommSemiring R]

theorem degreeOf_eq_zero_iff {i : σ} {p : MvPolynomial σ R} :
    degreeOf i p = 0 ↔ ∀ m ∈ p.support, m i = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]
  simp only [Nat.le_zero]

theorem degreeOf_pow_mul_pow_le {A B : MvPolynomial σ R} {i : σ} {a b : ℕ}
    (hA : degreeOf i A ≤ a) (hB : degreeOf i B ≤ b) (j k : ℕ) :
    degreeOf i (B ^ j * A ^ k) ≤ j * b + k * a :=
  (degreeOf_mul_le _ _ _).trans (add_le_add
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hB))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ hA)))

theorem degreeOf_aeval_le {τ A : Type*} [CommSemiring A] [Algebra R A]
    {ψ : τ → MvPolynomial σ A} {i : σ} (hψ : ∀ k, degreeOf i (ψ k) ≤ 1) (q : MvPolynomial τ R) :
    degreeOf i (aeval ψ q) ≤ q.totalDegree := by
  conv_lhs => rw [q.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le _ _ _).trans ((Finset.sum_le_sum fun k _ ↦ (degreeOf_pow_le _ _ _).trans
    (Nat.mul_le_mul_left _ (hψ k))).trans ?_)
  simp only [mul_one]
  exact le_totalDegree hd

end DegreeOf

theorem totalDegree_det_le_of_le {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n (MvPolynomial σ R)) {d : ℕ}
    (h : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hp := totalDegree_prod_le_of_le Finset.univ fun i (_ : i ∈ Finset.univ) ↦ h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rwa [hσ, Units.neg_smul, one_smul, totalDegree_neg]

theorem totalDegree_sub_le_of_le {R : Type*} [CommRing R] {p q : MvPolynomial σ R} {m n : ℕ}
    (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ n) : (p - q).totalDegree ≤ max m n :=
  (totalDegree_sub _ _).trans (max_le_max hp hq)

theorem totalDegree_sum_X_sq_sub_one_le [Fintype σ] {R : Type*} [CommRing R] :
    (∑ i, X i ^ 2 - 1 : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_sub_le_of_le totalDegree_sum_X_sq_le totalDegree_one.le).trans (by simp)

theorem totalDegree_sum_X_sq_sub_one [Fintype σ] [Nonempty σ] {R : Type*} [CommRing R]
    [Nontrivial R] : (∑ i, X i ^ 2 - 1 : MvPolynomial σ R).totalDegree = 2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  refine totalDegree_sum_X_sq_sub_one_le.antisymm ?_
  have hmem : Finsupp.single i₀ 2 ∈ (∑ i, X i ^ 2 - 1 : MvPolynomial σ R).support := by
    simp [X_pow_eq_monomial, coeff_sum, coeff_monomial, coeff_one, Finsupp.single_left_inj,
      (Finsupp.single_ne_zero.2 two_ne_zero).symm]
  simpa using le_totalDegree hmem

theorem card_support_le [Fintype σ] {R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    p.support.card ≤ (Fintype.card σ + 1) ^ p.totalDegree :=
  Finsupp.card_le_of_degree_le _ fun _ hm ↦ le_totalDegree hm

theorem sum_homogeneousComponent_of_totalDegree_le {R : Type*} [CommSemiring R]
    {q : MvPolynomial σ R} {D : ℕ} (hq : q.totalDegree ≤ D) :
    ∑ i ∈ Finset.range (D + 1), homogeneousComponent i q = q := by
  conv_rhs => rw [← sum_homogeneousComponent q]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i hi hi'
    simp only [Finset.mem_range, not_lt] at hi hi'
    exact homogeneousComponent_eq_zero _ _ (by omega)

theorem homogeneousComponent_mul_self {R : Type*} [CommSemiring R] {q : MvPolynomial σ R}
    {D : ℕ} (hq : q.totalDegree ≤ D) :
    homogeneousComponent (2 * D) (q * q) =
      homogeneousComponent D q * homogeneousComponent D q := by
  have hcomp : ∀ i j, homogeneousComponent (2 * D)
      (homogeneousComponent i q * homogeneousComponent j q) =
        if 2 * D = i + j then homogeneousComponent i q * homogeneousComponent j q else 0 :=
    fun i j ↦ homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous i q).mul (homogeneousComponent_isHomogeneous j q)))
  conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hq, Finset.sum_mul_sum, map_sum]
  rw [Finset.sum_eq_single D]
  · rw [map_sum, Finset.sum_eq_single D]
    · rw [hcomp, if_pos (two_mul D)]
    · intro j hj hjD
      rw [hcomp, if_neg]
      simp only [Finset.mem_range] at hj
      omega
    · simp
  · intro i hi hiD
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hcomp, if_neg]
    simp only [Finset.mem_range] at hi hj
    omega
  · simp

theorem homogeneousComponent_totalDegree_ne_zero {R : Type*} [CommSemiring R]
    {q : MvPolynomial σ R} (hq : q ≠ 0) : homogeneousComponent q.totalDegree q ≠ 0 := by
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup q.support (support_nonempty.2 hq)
    fun s ↦ s.sum fun _ e ↦ e
  intro h0
  have hdeg' : d.degree = q.totalDegree := by
    rw [totalDegree, hdeg]
    rfl
  have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff d) h0
  simp only [coeff_homogeneousComponent, hdeg', ite_true] at hcoeff
  exact mem_support_iff.1 hd (by simpa using hcoeff)

instance {R : Type*} [CommRing R] [IsDomain R] [Infinite R] [IsFormallyReal R] :
    IsFormallyReal (MvPolynomial σ R) :=
  IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs h ↦ by
    refine MvPolynomial.funext fun x ↦ ?_
    have h' : eval x a * eval x a + eval x s = 0 := by simpa using congrArg (eval x) h
    rw [map_zero]
    exact mul_self_eq_zero.1 (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
      (hs.map (eval x)) h')

theorem IsHomogeneous.eval_smul {R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) (t : R) (x : σ → R) : eval (t • x) p = t ^ d * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hα]
  ring

section PDeriv

variable {R : Type*} [CommSemiring R]

theorem pderiv_prod {ι : Type*} [DecidableEq ι] {i : σ} {s : Finset ι}
    {f : ι → MvPolynomial σ R} :
    pderiv i (∏ j ∈ s, f j) = ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * pderiv i (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    · exact mul_comm _ _
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert fun h ↦ ha (Finset.mem_of_mem_erase h), mul_assoc]

theorem pderiv_prod_X [DecidableEq σ] (i : σ) (s : Finset σ) :
    pderiv i (∏ j ∈ s, X j : MvPolynomial σ R) = if i ∈ s then ∏ j ∈ s.erase i, X j else 0 := by
  rw [pderiv_prod]
  simp only [pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq' s i fun j ↦ ∏ k ∈ s.erase j, (X k : MvPolynomial σ R)

theorem pderiv_rename_of_notMem_range {τ : Type*} {f : σ → τ} {i : τ} (hi : i ∉ Set.range f)
    (p : MvPolynomial σ R) : pderiv i (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h => simp [Derivation.leibniz, h, pderiv_X_of_ne fun h' ↦ hi ⟨j, h'⟩]

theorem totalDegree_pderiv_add_one_le {i : σ} {p : MvPolynomial σ R} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨β, hβ, heq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h)
    fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e
  have hc : (β + Finsupp.single i 1) ∈ p.support := by
    rw [mem_support_iff] at hβ ⊢
    rw [coeff_pderiv] at hβ
    exact left_ne_zero_of_mul hβ
  have := le_totalDegree hc
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl, Finsupp.sum_single_index rfl] at this
  rw [totalDegree, heq]
  exact this

theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv i p = 0
  · simp [h]
  · exact (Nat.le_succ _).trans (totalDegree_pderiv_add_one_le h)

theorem totalDegree_iterate_pderiv_le (i : σ) (p : MvPolynomial σ R) (r : ℕ) :
    ((pderiv i)^[r] p).totalDegree ≤ p.totalDegree - r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : pderiv i ((pderiv i)^[r] p) = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · have := totalDegree_pderiv_add_one_le h
      omega

theorem totalDegree_pderiv_le_sub_one {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (i : σ) : (pderiv i p).totalDegree ≤ d - 1 := by
  by_cases h : pderiv i p = 0
  · simp [h]
  · have := totalDegree_pderiv_add_one_le h
    omega

end PDeriv

section Split

variable {R : Type*} [CommRing R] {p : MvPolynomial σ R} {e : σ}

private theorem coeff_pderiv_of_le_one (hp : ∀ m ∈ p.support, m e ≤ 1) (γ : σ →₀ ℕ) :
    (pderiv e p).coeff γ = if γ e = 0 then p.coeff (γ + Finsupp.single e 1) else 0 := by
  rw [coeff_pderiv]
  split_ifs with h
  · rw [h, Nat.cast_zero, zero_add, mul_one]
  · rw [notMem_support_iff.1 fun hm ↦ h ?_, zero_mul]
    have := hp _ hm
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega

private theorem coeff_sub_X_mul_pderiv (hp : ∀ m ∈ p.support, m e ≤ 1) (γ : σ →₀ ℕ) :
    (p - X e * pderiv e p).coeff γ = if γ e = 0 then p.coeff γ else 0 := by
  classical
  rw [coeff_sub, coeff_X_mul']
  by_cases h : γ e = 0
  · rw [if_neg (by simpa using h), if_pos h, sub_zero]
  rw [if_pos (Finsupp.mem_support_iff.2 h), if_neg h, coeff_pderiv_of_le_one hp]
  have hle : Finsupp.single e 1 ≤ γ := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)
  by_cases h1 : γ e = 1
  · rw [if_pos (by simp [h1]), tsub_add_cancel_of_le hle, sub_self]
  · rw [if_neg (by simp; omega), notMem_support_iff.1 fun hm ↦ h1 ?_, sub_zero]
    have := hp γ hm
    omega

theorem mem_support_sub_X_mul_pderiv (hp : ∀ m ∈ p.support, m e ≤ 1) {γ : σ →₀ ℕ}
    (hγ : γ ∈ (p - X e * pderiv e p).support) : γ e = 0 ∧ γ ∈ p.support := by
  rw [mem_support_iff, coeff_sub_X_mul_pderiv hp] at hγ
  split_ifs at hγ with h
  · exact ⟨h, mem_support_iff.2 hγ⟩
  · exact absurd rfl hγ

theorem mem_support_pderiv (hp : ∀ m ∈ p.support, m e ≤ 1) {γ : σ →₀ ℕ}
    (hγ : γ ∈ (pderiv e p).support) : γ e = 0 ∧ γ + Finsupp.single e 1 ∈ p.support := by
  rw [mem_support_iff, coeff_pderiv_of_le_one hp] at hγ
  split_ifs at hγ with h
  · exact ⟨h, mem_support_iff.2 hγ⟩
  · exact absurd rfl hγ

theorem exists_eq_add_X_mul (hp : ∀ m ∈ p.support, m e ≤ 1) :
    ∃ a b : MvPolynomial σ R, p = a + X e * b ∧ (∀ m ∈ a.support, m e = 0 ∧ m ∈ p.support) ∧
      ∀ m ∈ b.support, m e = 0 ∧ m + Finsupp.single e 1 ∈ p.support :=
  ⟨_, _, (sub_add_cancel _ _).symm, fun _ ↦ mem_support_sub_X_mul_pderiv hp,
    fun _ ↦ mem_support_pderiv hp⟩

theorem le_one_of_mem_support_sub_X_mul_pderiv (hp : ∀ m ∈ p.support, ∀ i, m i ≤ 1) (e : σ) :
    ∀ γ ∈ (p - X e * pderiv e p).support, ∀ i, γ i ≤ 1 := fun _ hγ ↦
  hp _ (mem_support_sub_X_mul_pderiv (fun m hm ↦ hp m hm e) hγ).2

theorem le_one_of_mem_support_pderiv (hp : ∀ m ∈ p.support, ∀ i, m i ≤ 1) (e : σ) :
    ∀ γ ∈ (pderiv e p).support, ∀ i, γ i ≤ 1 := fun _ hγ i ↦
  (le_self_add.trans_eq (Finsupp.add_apply _ _ i).symm).trans
    (hp _ (mem_support_pderiv (fun m hm ↦ hp m hm e) hγ).2 i)

theorem totalDegree_sub_X_mul_pderiv_le (hp : ∀ m ∈ p.support, m e ≤ 1) :
    (p - X e * pderiv e p).totalDegree ≤ p.totalDegree :=
  totalDegree_le_of_support_subset fun _ hγ ↦ (mem_support_sub_X_mul_pderiv hp hγ).2

end Split

section Coeff

variable {ι R : Type*} [CommSemiring R]

theorem totalDegree_coeff_mul_le {F G : MvPolynomial ι (MvPolynomial σ R)} {a b : ℕ}
    (hF : ∀ β, (F.coeff β).totalDegree ≤ a) (hG : ∀ β, (G.coeff β).totalDegree ≤ b)
    (β : ι →₀ ℕ) : ((F * G).coeff β).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun x _ ↦ totalDegree_mul_le_of_le (hF _) (hG _)

theorem totalDegree_coeff_pow_le {F : MvPolynomial ι (MvPolynomial σ R)} {a : ℕ}
    (hF : ∀ β, (F.coeff β).totalDegree ≤ a) (m : ℕ) (β : ι →₀ ℕ) :
    ((F ^ m).coeff β).totalDegree ≤ m * a := by
  classical
  induction m generalizing β with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, add_mul, one_mul]
    exact totalDegree_coeff_mul_le ih hF β

theorem totalDegree_coeff_pderiv_le {F : MvPolynomial ι (MvPolynomial σ R)} {a : ℕ}
    (hF : ∀ β, (F.coeff β).totalDegree ≤ a) (i : ι) (β : ι →₀ ℕ) :
    ((pderiv i F).coeff β).totalDegree ≤ a := by
  rw [coeff_pderiv, ← Nat.cast_succ, ← map_natCast (C : R →+* MvPolynomial σ R)]
  exact (totalDegree_mul_le_of_le (hF _) (totalDegree_C _).le).trans_eq (add_zero a)

theorem totalDegree_coeff_prod_le {κ : Type*} (t : Finset κ)
    {F : κ → MvPolynomial ι (MvPolynomial σ R)} {a : κ → ℕ}
    (hF : ∀ k ∈ t, ∀ β, ((F k).coeff β).totalDegree ≤ a k) (β : ι →₀ ℕ) :
    ((∏ k ∈ t, F k).coeff β).totalDegree ≤ ∑ k ∈ t, a k := by
  classical
  induction t using Finset.induction_on generalizing β with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact totalDegree_coeff_mul_le (hF k (Finset.mem_insert_self k t))
      (ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)) β

end Coeff

section CoeffNonneg

variable {τ R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  {p q : MvPolynomial σ R}

theorem coeff_sum_nonneg {α : Type*} (s : Finset α) {f : α → MvPolynomial σ R}
    (h : ∀ a ∈ s, ∀ m, 0 ≤ (f a).coeff m) (m : σ →₀ ℕ) : 0 ≤ (∑ a ∈ s, f a).coeff m := by
  rw [coeff_sum]
  exact Finset.sum_nonneg fun a ha ↦ h a ha m

theorem coeff_mul_nonneg (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) (m : σ →₀ ℕ) :
    0 ≤ (p * q).coeff m := by
  classical
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

theorem coeff_prod_nonneg {α : Type*} (s : Finset α) {f : α → MvPolynomial σ R}
    (h : ∀ a ∈ s, ∀ m, 0 ≤ (f a).coeff m) (m : σ →₀ ℕ) : 0 ≤ (∏ a ∈ s, f a).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    exacts [zero_le_one, le_rfl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_nonneg (h a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)) m

theorem coeff_pow_nonneg (hp : ∀ m, 0 ≤ p.coeff m) (n : ℕ) (m : σ →₀ ℕ) :
    0 ≤ (p ^ n).coeff m := by
  simpa using coeff_prod_nonneg (Finset.range n) (fun _ _ ↦ hp) m

theorem coeff_X_nonneg (i : σ) (m : σ →₀ ℕ) : 0 ≤ (X i : MvPolynomial σ R).coeff m := by
  classical
  rw [coeff_X]
  split_ifs
  exacts [zero_le_one, le_rfl]

theorem coeff_C_mul_nonneg {a : R} (ha : 0 ≤ a) (hp : ∀ m, 0 ≤ p.coeff m) (m : σ →₀ ℕ) :
    0 ≤ (C a * p).coeff m := by
  rw [coeff_C_mul]
  exact mul_nonneg ha (hp m)

theorem coeff_rename_nonneg (f : σ → τ) (hp : ∀ m, 0 ≤ p.coeff m) (m : τ →₀ ℕ) :
    0 ≤ (rename f p).coeff m := by
  classical
  rw [p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [hp d, le_rfl]

end CoeffNonneg

section Unique

open Polynomial

variable {R σ : Type*} [CommSemiring R] [Unique σ]

theorem natDegree_uniqueAlgEquiv_le (p : MvPolynomial σ R) :
    (uniqueAlgEquiv R σ p).natDegree ≤ p.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_
  rw [coeff_uniqueAlgEquiv]
  refine coeff_eq_zero_of_totalDegree_lt ?_
  rcases eq_or_ne n 0 with rfl | h
  · omega
  · rwa [Finsupp.support_single _ h, Finset.sum_singleton, Finsupp.single_eq_same]

theorem totalDegree_uniqueAlgEquiv_symm_le (p : R[X]) :
    ((uniqueAlgEquiv R σ).symm p).totalDegree ≤ p.natDegree := by
  refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_uniqueAlgEquiv_symm] at hd
  rw [Finsupp.unique_single d]
  simpa using le_natDegree_of_ne_zero hd

theorem eval_const_uniqueAlgEquiv (p : MvPolynomial σ R) (t : R) :
    (uniqueAlgEquiv R σ p).eval t = MvPolynomial.eval (fun _ ↦ t) p :=
  eval₂_const_uniqueAlgEquiv

end Unique

end MvPolynomial

end
section
/- SumOfSquares.Norms -/
 

namespace SoS

open MvPolynomial

variable {σ : Type*}

noncomputable def coeffNorm (p : MvPolynomial σ ℝ) : ℝ :=
  Real.sqrt (∑ m ∈ p.support, p.coeff m ^ 2)

noncomputable def coeffNorm1 (p : MvPolynomial σ ℝ) : ℝ :=
  ∑ m ∈ p.support, |p.coeff m|

theorem coeffNorm_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ coeffNorm p :=
  Real.sqrt_nonneg _

theorem coeffNorm1_nonneg (p : MvPolynomial σ ℝ) : 0 ≤ coeffNorm1 p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem coeffNorm_zero : coeffNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffNorm]

@[simp] theorem coeffNorm1_zero : coeffNorm1 (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffNorm1]

theorem coeffNorm_eq_of_support_subset {p : MvPolynomial σ ℝ} {U : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ U) : coeffNorm p = Real.sqrt (∑ m ∈ U, p.coeff m ^ 2) := by
  unfold coeffNorm
  congr 1
  refine Finset.sum_subset h fun m _ hm ↦ ?_
  rw [notMem_support_iff.1 hm]
  ring

theorem coeffNorm1_eq_of_support_subset {p : MvPolynomial σ ℝ} {U : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ U) : coeffNorm1 p = ∑ m ∈ U, |p.coeff m| := by
  unfold coeffNorm1
  refine Finset.sum_subset h fun m _ hm ↦ ?_
  rw [notMem_support_iff.1 hm, abs_zero]

theorem coeffNorm_add_le (p q : MvPolynomial σ ℝ) :
    coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  classical
  set U := p.support ∪ q.support
  rw [coeffNorm_eq_of_support_subset (support_add.trans le_rfl : (p + q).support ⊆ U),
    coeffNorm_eq_of_support_subset (Finset.subset_union_left : p.support ⊆ U),
    coeffNorm_eq_of_support_subset (Finset.subset_union_right : q.support ⊆ U)]
  set a := ∑ m ∈ U, p.coeff m ^ 2
  set b := ∑ m ∈ U, q.coeff m ^ 2
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  
  have hcs : ∑ m ∈ U, p.coeff m * q.coeff m ≤ Real.sqrt a * Real.sqrt b := by
    rw [← Real.sqrt_mul ha]
    calc ∑ m ∈ U, p.coeff m * q.coeff m ≤ |∑ m ∈ U, p.coeff m * q.coeff m| := le_abs_self _
      _ = Real.sqrt ((∑ m ∈ U, p.coeff m * q.coeff m) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hsum : ∑ m ∈ U, (p + q).coeff m ^ 2 =
      a + 2 * ∑ m ∈ U, p.coeff m * q.coeff m + b := by
    simp only [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_add]
    ring
  rw [hsum]
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have h0 : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc Real.sqrt (a + 2 * ∑ m ∈ U, p.coeff m * q.coeff m + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq h0

theorem coeffNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffNorm_add_le _ _).trans (add_le_add_right ih _)

@[simp] theorem coeffNorm_smul (c : ℝ) (p : MvPolynomial σ ℝ) :
    coeffNorm (c • p) = |c| * coeffNorm p := by
  rw [coeffNorm_eq_of_support_subset (support_smul : (c • p).support ⊆ p.support), coeffNorm]
  simp only [coeff_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp] theorem coeffNorm_monomial_mul (α : σ →₀ ℕ) (p : MvPolynomial σ ℝ) :
    coeffNorm (monomial α 1 * p) = coeffNorm p := by
  classical
  have hsupp : (monomial α (1 : ℝ) * p).support ⊆ p.support.image (α + ·) := by
    intro m hm
    have := support_mul (monomial α (1 : ℝ)) p hm
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_add] at this
    obtain ⟨x, hx, y, hy, rfl⟩ := this
    rw [Finset.mem_singleton.1 hx]
    exact Finset.mem_image_of_mem _ hy
  rw [coeffNorm_eq_of_support_subset hsupp, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
  simp [coeffNorm, coeff_monomial_mul]

@[simp] theorem coeffNorm_monomial (s : σ →₀ ℕ) (a : ℝ) : coeffNorm (monomial s a) = |a| := by
  classical
  rw [coeffNorm_eq_of_support_subset (support_monomial_subset : (monomial s a).support ⊆ {s})]
  simp [Real.sqrt_sq_eq_abs]

@[simp] theorem coeffNorm_C (a : ℝ) : coeffNorm (C a : MvPolynomial σ ℝ) = |a| := by
  rw [C_apply, coeffNorm_monomial]

@[simp] theorem coeffNorm_one : coeffNorm (1 : MvPolynomial σ ℝ) = 1 := by
  simpa using coeffNorm_C (σ := σ) 1

@[simp] theorem coeffNorm_X (i : σ) : coeffNorm (X i : MvPolynomial σ ℝ) = 1 := by
  rw [X, coeffNorm_monomial, abs_one]

@[simp] theorem coeffNorm_neg (p : MvPolynomial σ ℝ) : coeffNorm (-p) = coeffNorm p := by
  simpa using coeffNorm_smul (-1) p

theorem coeffNorm_mul_le_coeffNorm_mul_coeffNorm1 (h m : MvPolynomial σ ℝ) :
    coeffNorm (h * m) ≤ coeffNorm h * coeffNorm1 m := by
  classical
  have hm : h * m = ∑ α ∈ m.support, m.coeff α • (monomial α 1 * h) := by
    conv_lhs => rw [m.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one, mul_comm]
  rw [hm, coeffNorm1, Finset.mul_sum]
  refine (coeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [coeffNorm_smul, coeffNorm_monomial_mul, mul_comm]

theorem coeffNorm1_add_le (p q : MvPolynomial σ ℝ) :
    coeffNorm1 (p + q) ≤ coeffNorm1 p + coeffNorm1 q := by
  classical
  set U := p.support ∪ q.support
  rw [coeffNorm1_eq_of_support_subset (support_add.trans le_rfl : (p + q).support ⊆ U),
    coeffNorm1_eq_of_support_subset (Finset.subset_union_left : p.support ⊆ U),
    coeffNorm1_eq_of_support_subset (Finset.subset_union_right : q.support ⊆ U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [MvPolynomial.coeff_add]
  exact abs_add_le _ _

theorem coeffNorm1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffNorm1_add_le _ _).trans (add_le_add_right ih _)

@[simp] theorem coeffNorm1_smul (c : ℝ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (c • p) = |c| * coeffNorm1 p := by
  rw [coeffNorm1_eq_of_support_subset (support_smul : (c • p).support ⊆ p.support), coeffNorm1,
    Finset.mul_sum]
  simp [abs_mul]

@[simp] theorem coeffNorm1_monomial_mul (α : σ →₀ ℕ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (monomial α 1 * p) = coeffNorm1 p := by
  classical
  have hsupp : (monomial α (1 : ℝ) * p).support ⊆ p.support.image (α + ·) := by
    intro m hm
    have := support_mul (monomial α (1 : ℝ)) p hm
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_add] at this
    obtain ⟨x, hx, y, hy, rfl⟩ := this
    rw [Finset.mem_singleton.1 hx]
    exact Finset.mem_image_of_mem _ hy
  rw [coeffNorm1_eq_of_support_subset hsupp,
    Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
  simp [coeffNorm1, coeff_monomial_mul]

theorem coeffNorm1_mul_le (g h : MvPolynomial σ ℝ) :
    coeffNorm1 (g * h) ≤ coeffNorm1 g * coeffNorm1 h := by
  classical
  have hg : g * h = ∑ α ∈ g.support, g.coeff α • (monomial α 1 * h) := by
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
  rw [hg]
  conv_rhs => rw [coeffNorm1, Finset.sum_mul]
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [coeffNorm1_smul, coeffNorm1_monomial_mul]

theorem coeffNorm1_sq_le_card_support_mul_coeffNorm_sq (g : MvPolynomial σ ℝ) :
    coeffNorm1 g ^ 2 ≤ g.support.card * coeffNorm g ^ 2 := by
  rw [coeffNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), coeffNorm1]
  have := sq_sum_le_card_mul_sum_sq (s := g.support) (f := fun m ↦ |g.coeff m|)
  simpa [sq_abs] using this

theorem abs_coeff_le_coeffNorm1 (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    |p.coeff m| ≤ coeffNorm1 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m ↦ |p.coeff m|) (fun _ _ ↦ abs_nonneg _) hm
  · rw [notMem_support_iff.1 hm, abs_zero]
    exact coeffNorm1_nonneg p

theorem sum_abs_coeff_le_coeffNorm1 (p : MvPolynomial σ ℝ) (T : Finset (σ →₀ ℕ)) :
    ∑ m ∈ T, |p.coeff m| ≤ coeffNorm1 p := by
  classical
  rw [coeffNorm1_eq_of_support_subset
    (Finset.subset_union_right : p.support ⊆ T ∪ p.support)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ abs_nonneg _

@[simp] theorem coeffNorm1_monomial (s : σ →₀ ℕ) (a : ℝ) : coeffNorm1 (monomial s a) = |a| := by
  classical
  rw [coeffNorm1_eq_of_support_subset (support_monomial_subset : (monomial s a).support ⊆ {s})]
  simp

@[simp] theorem coeffNorm1_C (a : ℝ) : coeffNorm1 (C a : MvPolynomial σ ℝ) = |a| :=
  coeffNorm1_monomial 0 a

@[simp] theorem coeffNorm1_one : coeffNorm1 (1 : MvPolynomial σ ℝ) = 1 := by
  simpa using coeffNorm1_C (σ := σ) 1

@[simp] theorem coeffNorm1_X (i : σ) : coeffNorm1 (X i : MvPolynomial σ ℝ) = 1 := by
  rw [X, coeffNorm1_monomial, abs_one]

@[simp] theorem coeffNorm1_X_pow (i : σ) (n : ℕ) :
    coeffNorm1 (X i ^ n : MvPolynomial σ ℝ) = 1 := by
  rw [X_pow_eq_monomial, coeffNorm1_monomial, abs_one]

@[simp] theorem coeffNorm1_X_mul (i : σ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (X i * p) = coeffNorm1 p :=
  coeffNorm1_monomial_mul _ p

@[simp] theorem coeffNorm1_neg (p : MvPolynomial σ ℝ) : coeffNorm1 (-p) = coeffNorm1 p := by
  simpa using coeffNorm1_smul (-1) p

theorem coeffNorm1_sub_le (p q : MvPolynomial σ ℝ) :
    coeffNorm1 (p - q) ≤ coeffNorm1 p + coeffNorm1 q := by
  simpa [sub_eq_add_neg, coeffNorm1_neg] using coeffNorm1_add_le p (-q)

@[simp] theorem coeffNorm1_C_mul (a : ℝ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (C a * p) = |a| * coeffNorm1 p := by
  rw [← smul_eq_C_mul, coeffNorm1_smul]

theorem coeffNorm1_pow_le (p : MvPolynomial σ ℝ) (n : ℕ) :
    coeffNorm1 (p ^ n) ≤ coeffNorm1 p ^ n := by
  induction n with
  | zero => simp [coeffNorm1_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffNorm1_nonneg _))

theorem coeffNorm1_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (coeffNorm1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (coeffNorm1_nonneg _))

theorem coeffNorm_le_coeffNorm1 (p : MvPolynomial σ ℝ) : coeffNorm p ≤ coeffNorm1 p := by
  rw [coeffNorm, coeffNorm1]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc ∑ m ∈ p.support, p.coeff m ^ 2 = ∑ m ∈ p.support, |p.coeff m| ^ 2 := by
        simp only [sq_abs]
    _ ≤ (∑ m ∈ p.support, |p.coeff m|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

theorem coeffNorm1_pow_le_of_le {p : MvPolynomial σ ℝ} {c : ℝ} (h : coeffNorm1 p ≤ c) (j : ℕ) :
    coeffNorm1 (p ^ j) ≤ c ^ j :=
  (coeffNorm1_pow_le p j).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) h j)

theorem coeffNorm1_add_le_of_le {p q : MvPolynomial σ ℝ} {a b : ℝ} (hp : coeffNorm1 p ≤ a)
    (hq : coeffNorm1 q ≤ b) : coeffNorm1 (p + q) ≤ a + b :=
  (coeffNorm1_add_le _ _).trans (add_le_add hp hq)

theorem coeffNorm1_sub_le_of_le {p q : MvPolynomial σ ℝ} {a b : ℝ} (hp : coeffNorm1 p ≤ a)
    (hq : coeffNorm1 q ≤ b) : coeffNorm1 (p - q) ≤ a + b :=
  (coeffNorm1_sub_le _ _).trans (add_le_add hp hq)

theorem coeffNorm1_mul_le_of_le {p q : MvPolynomial σ ℝ} {a b : ℝ} (hp : coeffNorm1 p ≤ a)
    (hq : coeffNorm1 q ≤ b) : coeffNorm1 (p * q) ≤ a * b :=
  (coeffNorm1_mul_le _ _).trans
    (mul_le_mul hp hq (coeffNorm1_nonneg _) ((coeffNorm1_nonneg _).trans hp))

theorem coeffNorm1_prod_X {ι : Type*} (s : Finset ι) (Q : ι → σ) :
    coeffNorm1 (∏ j ∈ s, X (Q j) : MvPolynomial σ ℝ) = 1 := by
  rw [prod_X_eq_monomial, coeffNorm1_monomial, abs_one]

theorem coeffNorm1_sum_X_sq [Fintype σ] :
    coeffNorm1 (∑ i, X i ^ 2 : MvPolynomial σ ℝ) = Fintype.card σ := by
  classical
  have hinj : Set.InjOn (fun i : σ ↦ Finsupp.single i 2) (Finset.univ : Finset σ) :=
    fun i _ j _ h ↦ (Finsupp.single_left_inj two_ne_zero).1 h
  rw [coeffNorm1_eq_of_support_subset (U := Finset.univ.image fun i ↦ Finsupp.single i 2),
    Finset.sum_image hinj]
  · simp [coeff_sum, coeff_X_pow, Finsupp.single_left_inj two_ne_zero]
  · intro m hm
    have h := support_sum hm
    simp only [Finset.mem_biUnion, support_X_pow, Finset.mem_singleton] at h
    obtain ⟨i, -, rfl⟩ := h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem coeffNorm1_sum_le_card_mul {ι : Type*} (T : Finset ι) (f : ι → MvPolynomial σ ℝ) {b : ℝ}
    (hf : ∀ j ∈ T, coeffNorm1 (f j) ≤ b) : coeffNorm1 (∑ j ∈ T, f j) ≤ T.card * b := by
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ j ∈ T, coeffNorm1 (f j) ≤ ∑ _j ∈ T, b := Finset.sum_le_sum hf
    _ = T.card * b := by rw [Finset.sum_const, nsmul_eq_mul]

theorem coeffNorm1_det_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℝ)) {c : ℝ} (h : ∀ i j, coeffNorm1 (M i j) ≤ c) :
    coeffNorm1 M.det ≤ (Fintype.card n).factorial * c ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine (coeffNorm1_sum_le_card_mul _ _ fun σ _ ↦ ?_).trans_eq
    (by rw [Finset.card_univ, Fintype.card_perm])
  have hp : coeffNorm1 (∏ i, M (σ i) i) ≤ c ^ Fintype.card n :=
    ((coeffNorm1_prod_le _ _).trans (Finset.prod_le_prod (fun i _ ↦ coeffNorm1_nonneg _)
      fun i _ ↦ h _ _)).trans_eq (by rw [Finset.prod_const, Finset.card_univ])
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rwa [hσ, one_smul]
  · rwa [hσ, Units.neg_smul, one_smul, coeffNorm1_neg]

theorem coeffNorm1_one_sub_X_le (i : σ) : coeffNorm1 (1 - X i : MvPolynomial σ ℝ) ≤ 2 :=
  (coeffNorm1_sub_le _ _).trans (by rw [coeffNorm1_one, coeffNorm1_X]; norm_num)

theorem coeffNorm1_list_sum_le (l : List (MvPolynomial σ ℝ)) :
    coeffNorm1 l.sum ≤ (l.map coeffNorm1).sum := by
  induction l with
  | nil => simp [coeffNorm1]
  | cons p l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (coeffNorm1_add_le _ _).trans (add_le_add le_rfl ih)

theorem abs_coeff_le_coeffNorm (p : MvPolynomial σ ℝ) (s : σ →₀ ℕ) :
    |p.coeff s| ≤ coeffNorm p := by
  classical
  by_cases hs : s ∈ p.support
  · rw [coeffNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun m => p.coeff m ^ 2)
      (fun _ _ => sq_nonneg _) hs)
  · rw [notMem_support_iff.1 hs, abs_zero]
    exact coeffNorm_nonneg p

theorem coeffNorm1_aeval_le {τ : Type*} (φ : σ → MvPolynomial τ ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hφ : ∀ i, coeffNorm1 (φ i) ≤ β) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (aeval φ p) ≤ coeffNorm1 p * β ^ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeffNorm1_sum_le _ _).trans ?_
  rw [coeffNorm1, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have h1 : coeffNorm1 (m.prod fun i k ↦ φ i ^ k) ≤ β ^ p.totalDegree := by
    rw [Finsupp.prod]
    refine (coeffNorm1_prod_le _ _).trans ?_
    calc ∏ i ∈ m.support, coeffNorm1 (φ i ^ m i) ≤ ∏ i ∈ m.support, β ^ m i :=
          Finset.prod_le_prod (fun i _ ↦ coeffNorm1_nonneg _) fun i _ ↦
            (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hφ i) _)
      _ = β ^ (m.sum fun _ e ↦ e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ β ^ p.totalDegree := pow_le_pow_right₀ hβ (le_totalDegree hm)
  rw [aeval_monomial, algebraMap_eq, coeffNorm1_C_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem coeffNorm1_rename_le {τ : Type*} (e : σ → τ) (p : MvPolynomial σ ℝ) :
    coeffNorm1 (rename e p) ≤ coeffNorm1 p := by
  rw [rename_eq_aeval]
  refine (coeffNorm1_aeval_le _ le_rfl (fun _ ↦ (coeffNorm1_X _).le) p).trans_eq ?_
  rw [one_pow, mul_one]

theorem coeffNorm1_rename_of_injective {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (p : MvPolynomial σ ℝ) : coeffNorm1 (rename e p) = coeffNorm1 p := by
  classical
  rw [coeffNorm1, coeffNorm1, support_rename_of_injective he,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective he h]
  simp only [coeff_rename_mapDomain e he]

theorem abs_prod_pow_le {b : σ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M) (m : σ →₀ ℕ) :
    |∏ i ∈ m.support, b i ^ m i| ≤ M ^ m.degree := by
  rw [Finset.abs_prod, show m.degree = ∑ i ∈ m.support, m i from rfl,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ ↦ abs_nonneg _) fun i _ ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb i) _

theorem abs_eval_le_of_isHomogeneous {p : MvPolynomial σ ℝ} {r : ℕ} (hp : p.IsHomogeneous r)
    {b : σ → ℝ} {M : ℝ} (hb : ∀ i, |b i| ≤ M) : |eval b p| ≤ coeffNorm1 p * M ^ r := by
  rw [eval_eq, coeffNorm1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hdeg : m.degree = r := not_not.1 fun h ↦ mem_support_iff.1 hm (hp.coeff_eq_zero h)
  rw [abs_mul, ← hdeg]
  exact mul_le_mul_of_nonneg_left (abs_prod_pow_le hb m) (abs_nonneg _)

theorem abs_eval_le {p : MvPolynomial σ ℝ} {b : σ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ i, |b i| ≤ M) : |eval b p| ≤ coeffNorm1 p * M ^ p.totalDegree := by
  rw [eval_eq, coeffNorm1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_prod_pow_le hb m).trans
    (pow_le_pow_right₀ hM (le_totalDegree hm))) (abs_nonneg _)

section Iter

variable {ι : Type*}

noncomputable def iterCoeffNorm1 (F : MvPolynomial ι (MvPolynomial σ ℝ)) : ℝ :=
  ∑ β ∈ F.support, coeffNorm1 (F.coeff β)

theorem iterCoeffNorm1_nonneg (F : MvPolynomial ι (MvPolynomial σ ℝ)) : 0 ≤ iterCoeffNorm1 F :=
  Finset.sum_nonneg fun _ _ ↦ coeffNorm1_nonneg _

theorem iterCoeffNorm1_eq_of_support_subset {F : MvPolynomial ι (MvPolynomial σ ℝ)}
    {U : Finset (ι →₀ ℕ)} (h : F.support ⊆ U) :
    iterCoeffNorm1 F = ∑ β ∈ U, coeffNorm1 (F.coeff β) := by
  unfold iterCoeffNorm1
  refine Finset.sum_subset h fun β _ hβ ↦ ?_
  rw [notMem_support_iff.1 hβ, coeffNorm1_zero]

@[simp] theorem iterCoeffNorm1_monomial (β : ι →₀ ℕ) (r : MvPolynomial σ ℝ) :
    iterCoeffNorm1 (monomial β r) = coeffNorm1 r := by
  classical
  rw [iterCoeffNorm1_eq_of_support_subset
    (support_monomial_subset : (monomial β r).support ⊆ {β})]
  simp

@[simp] theorem iterCoeffNorm1_C (r : MvPolynomial σ ℝ) :
    iterCoeffNorm1 (C r : MvPolynomial ι (MvPolynomial σ ℝ)) = coeffNorm1 r :=
  iterCoeffNorm1_monomial 0 r

@[simp] theorem iterCoeffNorm1_one :
    iterCoeffNorm1 (1 : MvPolynomial ι (MvPolynomial σ ℝ)) = 1 := by
  rw [← C_1, iterCoeffNorm1_C, coeffNorm1_one]

@[simp] theorem iterCoeffNorm1_neg (F : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (-F) = iterCoeffNorm1 F := by
  simp [iterCoeffNorm1, support_neg]

theorem iterCoeffNorm1_add_le (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (F + G) ≤ iterCoeffNorm1 F + iterCoeffNorm1 G := by
  classical
  set U := F.support ∪ G.support
  rw [iterCoeffNorm1_eq_of_support_subset (support_add.trans le_rfl : (F + G).support ⊆ U),
    iterCoeffNorm1_eq_of_support_subset (Finset.subset_union_left : F.support ⊆ U),
    iterCoeffNorm1_eq_of_support_subset (Finset.subset_union_right : G.support ⊆ U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [MvPolynomial.coeff_add]
  exact coeffNorm1_add_le _ _

theorem iterCoeffNorm1_sub_le (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (F - G) ≤ iterCoeffNorm1 F + iterCoeffNorm1 G := by
  simpa [sub_eq_add_neg] using iterCoeffNorm1_add_le F (-G)

theorem iterCoeffNorm1_sum_le {κ : Type*} (s : Finset κ)
    (F : κ → MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (∑ k ∈ s, F k) ≤ ∑ k ∈ s, iterCoeffNorm1 (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterCoeffNorm1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (iterCoeffNorm1_add_le _ _).trans (add_le_add_right ih _)

theorem iterCoeffNorm1_mul_le (F G : MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (F * G) ≤ iterCoeffNorm1 F * iterCoeffNorm1 G := by
  have e : F * G = ∑ β ∈ F.support, ∑ γ ∈ G.support,
      monomial (β + γ) (F.coeff β * G.coeff γ) := by
    conv_lhs => rw [F.as_sum, G.as_sum, Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  conv_rhs => rw [iterCoeffNorm1, iterCoeffNorm1, Finset.sum_mul_sum]
  refine (iterCoeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦
    (iterCoeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_))
  rw [iterCoeffNorm1_monomial]
  exact coeffNorm1_mul_le _ _

theorem iterCoeffNorm1_pow_le (F : MvPolynomial ι (MvPolynomial σ ℝ)) (n : ℕ) :
    iterCoeffNorm1 (F ^ n) ≤ iterCoeffNorm1 F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (iterCoeffNorm1_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (iterCoeffNorm1_nonneg _))

theorem iterCoeffNorm1_prod_le {κ : Type*} (t : Finset κ)
    (F : κ → MvPolynomial ι (MvPolynomial σ ℝ)) :
    iterCoeffNorm1 (∏ k ∈ t, F k) ≤ ∏ k ∈ t, iterCoeffNorm1 (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    exact (iterCoeffNorm1_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (iterCoeffNorm1_nonneg _))

theorem iterCoeffNorm1_sub_le_of_le {F G : MvPolynomial ι (MvPolynomial σ ℝ)} {a b : ℝ}
    (hF : iterCoeffNorm1 F ≤ a) (hG : iterCoeffNorm1 G ≤ b) : iterCoeffNorm1 (F - G) ≤ a + b :=
  (iterCoeffNorm1_sub_le _ _).trans (add_le_add hF hG)

theorem iterCoeffNorm1_pow_le_of_le {F : MvPolynomial ι (MvPolynomial σ ℝ)} {a : ℝ}
    (hF : iterCoeffNorm1 F ≤ a) (n : ℕ) : iterCoeffNorm1 (F ^ n) ≤ a ^ n :=
  (iterCoeffNorm1_pow_le F n).trans (pow_le_pow_left₀ (iterCoeffNorm1_nonneg _) hF n)

theorem iterCoeffNorm1_sum_le_card_mul {κ : Type*} (s : Finset κ)
    (F : κ → MvPolynomial ι (MvPolynomial σ ℝ)) {b : ℝ}
    (hF : ∀ k ∈ s, iterCoeffNorm1 (F k) ≤ b) : iterCoeffNorm1 (∑ k ∈ s, F k) ≤ s.card * b :=
  (iterCoeffNorm1_sum_le _ _).trans ((Finset.sum_le_sum hF).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul]))

theorem iterCoeffNorm1_pderiv_le {F : MvPolynomial ι (MvPolynomial σ ℝ)} {d : ℕ}
    (hF : F.totalDegree ≤ d) (i : ι) : iterCoeffNorm1 (pderiv i F) ≤ d * iterCoeffNorm1 F := by
  conv_lhs => rw [F.as_sum, map_sum]
  conv_rhs => rw [iterCoeffNorm1, Finset.mul_sum]
  refine (iterCoeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun β hβ ↦ ?_)
  rw [pderiv_monomial, iterCoeffNorm1_monomial, ← map_natCast (C : ℝ →+* MvPolynomial σ ℝ), mul_comm, coeffNorm1_C_mul,
    Nat.abs_cast]
  have h : (β i : ℝ) ≤ d := by
    exact_mod_cast (Finsupp.le_degree i β).trans ((le_totalDegree hβ).trans hF)
  exact mul_le_mul_of_nonneg_right h (coeffNorm1_nonneg _)

end Iter

end SoS

namespace Mathlib.Meta.Positivity

open Lean Meta Qq

@[positivity SoS.coeffNorm _]
meta def evalCoeffNorm : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(SoS.coeffNorm $p) =>
    assertInstancesCommute
    return .nonnegative q(SoS.coeffNorm_nonneg $p)
  | _, _, _ => throwError "not coeffNorm"

@[positivity SoS.coeffNorm1 _]
meta def evalCoeffNorm1 : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(SoS.coeffNorm1 $p) =>
    assertInstancesCommute
    return .nonnegative q(SoS.coeffNorm1_nonneg $p)
  | _, _, _ => throwError "not coeffNorm1"

end Mathlib.Meta.Positivity

end
section
/- SumOfSquares.SumSq -/


namespace SoS

open MvPolynomial

variable {σ : Type*}

theorem two_mul_totalDegree_le {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [IsFormallyReal R] {L : List (MvPolynomial σ R)} :
    ∀ q ∈ L, 2 * q.totalDegree ≤ ((L.map fun q ↦ q * q).sum).totalDegree := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨q₁, hq₁, hlt⟩ := hcon
  obtain ⟨q₀, hq₀, hmax⟩ := L.toFinset.exists_max_image totalDegree ⟨q₁, List.mem_toFinset.2 hq₁⟩
  rw [List.mem_toFinset] at hq₀
  set D := q₀.totalDegree with hD
  have hle : ∀ q ∈ L, q.totalDegree ≤ D := fun q hq ↦ hmax q (List.mem_toFinset.2 hq)
  have hlt' : ((L.map fun q ↦ q * q).sum).totalDegree < 2 * D :=
    lt_of_lt_of_le hlt (Nat.mul_le_mul_left 2 (hle q₁ hq₁))

  have hzero := homogeneousComponent_eq_zero (2 * D) _ hlt'
  rw [map_list_sum, List.map_map] at hzero
  have hsq : ((L.map fun q ↦ q * q).map (homogeneousComponent (2 * D))) =
      ((L.map (homogeneousComponent D)).map fun p ↦ p * p) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun q hq ↦ homogeneousComponent_mul_self (hle q hq)
  rw [← List.map_map, hsq] at hzero
  have h₀ := IsFormallyReal.eq_zero_of_list_sum_mul_self_eq_zero hzero _
    (List.mem_map.2 ⟨q₀, hq₀, rfl⟩)
  have hq₀ne : q₀ ≠ 0 := by
    rintro rfl
    simp [hD] at hlt'
  exact homogeneousComponent_totalDegree_ne_zero hq₀ne h₀

theorem IsSumSq.exists_list_of_totalDegree_le {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [IsFormallyReal R] {h : MvPolynomial σ R} (hh : IsSumSq h) {ℓ : ℕ}
    (hdeg : h.totalDegree ≤ ℓ) :
    ∃ L : List (MvPolynomial σ R), h = (L.map fun q ↦ q * q).sum ∧
      ∀ q ∈ L, 2 * q.totalDegree ≤ ℓ := by
  obtain ⟨L, rfl⟩ := IsSumSq.exists_list hh
  exact ⟨L, rfl, fun q hq ↦ (two_mul_totalDegree_le q hq).trans hdeg⟩

theorem isSumSq_prod_sub_prod {R ι : Type*} [CommRing R] (s : Finset ι) {y z : ι → R}
    (hz : ∀ i ∈ s, IsSumSq (z i)) (hyz : ∀ i ∈ s, IsSumSq (y i - z i)) :
    IsSumSq (∏ i ∈ s, y i - ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hy : IsSumSq (∏ i ∈ s, y i) := IsSumSq.prod fun i hi ↦ by
      have := (hz i (Finset.mem_insert_of_mem hi)).add (hyz i (Finset.mem_insert_of_mem hi))
      rwa [add_sub_cancel] at this
    have e : y a * ∏ i ∈ s, y i - z a * ∏ i ∈ s, z i =
        (y a - z a) * ∏ i ∈ s, y i + z a * (∏ i ∈ s, y i - ∏ i ∈ s, z i) := by ring
    rw [e]
    exact ((hyz a (Finset.mem_insert_self a s)).mul hy).add
      ((hz a (Finset.mem_insert_self a s)).mul (ih (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi))
        fun i hi ↦ hyz i (Finset.mem_insert_of_mem hi)))

theorem isSumSq_pow_sub_pow {R : Type*} [CommRing R] {x y : R} (hx : IsSumSq x)
    (hxy : IsSumSq (y - x)) (m : ℕ) : IsSumSq (y ^ m - x ^ m) := by
  have h := isSumSq_prod_sub_prod (Finset.range m) (y := fun _ ↦ y) (z := fun _ ↦ x)
    (fun _ _ ↦ hx) fun _ _ ↦ hxy
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at h

theorem isSumSq_C {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c : MvPolynomial σ ℝ) := by
  have : (C c : MvPolynomial σ ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← C_mul, Real.mul_self_sqrt hc]
  rw [this]
  exact IsSumSq.mul_self _

theorem isSumSq_C_mul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} (hp : IsSumSq p) :
    IsSumSq (C c * p) :=
  (isSumSq_C hc).mul hp

theorem C_half_mul_two : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
  rw [← map_ofNat (C : ℝ →+* MvPolynomial σ ℝ) 2, ← C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    C_1]

theorem isSumSq_sub_mul_pow_sub_pow (x y : MvPolynomial σ ℝ) (k : ℕ) :
    IsSumSq ((x - y) * (x ^ (2 * k + 1) - y ^ (2 * k + 1))) := by
  set G := ∑ j ∈ Finset.range k, (x ^ j * y ^ (k - 1 - j)) ^ 2 with hG
  have hgeom : G * (x ^ 2 - y ^ 2) = (x ^ 2) ^ k - (y ^ 2) ^ k := by
    rw [hG, ← geom_sum₂_mul (x ^ 2) (y ^ 2) k]
    exact congrArg (· * _) (Finset.sum_congr rfl fun j _ ↦ by ring)
  have e : (x - y) * (x ^ (2 * k + 1) - y ^ (2 * k + 1)) =
      C (1 / 2) * ((x - y) ^ 2 * ((x ^ k) ^ 2 + (y ^ k) ^ 2) + ((x - y) * (x + y)) ^ 2 * G) := by
    linear_combination (-(C (1 / 2) * (x ^ 2 - y ^ 2))) * hgeom +
      (-((x - y) * (x ^ (2 * k + 1) - y ^ (2 * k + 1)))) * C_half_mul_two (σ := σ)
  rw [e]
  exact (isSumSq_C (by norm_num)).mul (((IsSumSq.sq _).mul ((IsSumSq.sq _).add (IsSumSq.sq _))).add
    ((IsSumSq.sq _).mul (IsSumSq.sum_sq _ _)))

open Finset in
 
theorem isSumSq_lagrange {ι : Type*} (s : Finset ι) (u v : ι → MvPolynomial σ ℝ) :
    IsSumSq ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2) := by
  have e : (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2 =
      C (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 := by
    rw [← two_mul_lagrange, ← mul_assoc, C_half_mul_two, one_mul]
  rw [e]
  exact isSumSq_C_mul (by norm_num) (IsSumSq.sum fun i _ ↦ IsSumSq.sum_sq _ _)

open Finset in
 
theorem isSumSq_card_mul_sum_sq_sub {ι : Type*} (s : Finset ι) (a : ι → MvPolynomial σ ℝ) :
    IsSumSq (C (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 - (∑ i ∈ s, a i) ^ 2) := by
  have h := isSumSq_lagrange s (fun _ ↦ 1) a
  simp only [one_pow, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rwa [map_natCast]

theorem isSumSq_pow_tangent (x c : MvPolynomial σ ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsSumSq (x ^ (2 * n) - C (2 * n : ℝ) * c ^ (2 * n - 1) * x +
      C (2 * n - 1 : ℝ) * c ^ (2 * n)) := by
  have hcast : ∀ m : ℕ, IsSumSq (m : MvPolynomial σ ℝ) := fun m ↦ by
    rw [← map_natCast C m]
    exact isSumSq_C (Nat.cast_nonneg m)
  
  have key : ∀ m : ℕ, ∃ Q : MvPolynomial σ ℝ, IsSumSq Q ∧
      Q + ((m + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ m) ^ 2 * (x - c) ^ 2 =
        x ^ (2 * m + 2) - ((2 * m + 2 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * m + 1) * x +
          ((2 * m + 1 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * m + 2) := by
    intro m
    induction m with
    | zero => exact ⟨0, IsSumSq.zero, by push_cast; ring⟩
    | succ m ih =>
      obtain ⟨Q, hQ, he⟩ := ih
      refine ⟨x ^ 2 * Q + ((m + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ m) ^ 2 * (x ^ 2 - c ^ 2) ^ 2,
        ((IsSumSq.sq x).mul hQ).add (((hcast _).mul (IsSumSq.sq _)).mul (IsSumSq.sq _)), ?_⟩
      push_cast at he ⊢
      linear_combination x ^ 2 * he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Q, hQ, he⟩ := key m
  have hS : IsSumSq (Q + ((m + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ m) ^ 2 * (x - c) ^ 2) :=
    hQ.add (((hcast _).mul (IsSumSq.sq _)).mul (IsSumSq.sq _))
  convert hS using 1
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
  push_cast at he ⊢
  linear_combination (-1 : MvPolynomial σ ℝ) * he

section Absorption

variable {R : Type*} [CommRing R] {u h : R}

theorem isSumSq_absorb_one (hu : IsSumSq u) (hh : IsSumSq h) (n : ℕ) :
    IsSumSq ((u + h) ^ n * h - u ^ n * h) := by
  rw [← sub_mul]
  exact (isSumSq_pow_sub_pow hu (by rwa [add_sub_cancel_left]) n).mul hh

theorem isSumSq_absorb (hu : IsSumSq u) (hh : IsSumSq h) {k t : ℕ} (hk : 2 ≤ k) (hkt : k ≤ t) :
    IsSumSq ((u + h) ^ (t - 2) * h ^ 2 - u ^ (t - k) * h ^ k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkt
  have e : (u + h) ^ (2 + r + s - 2) * h ^ 2 - u ^ (2 + r + s - (2 + r)) * h ^ (2 + r) =
      h ^ 2 * (((u + h) ^ s - u ^ s) * (u + h) ^ r + u ^ s * ((u + h) ^ r - h ^ r)) := by
    rw [show 2 + r + s - 2 = s + r by omega, show 2 + r + s - (2 + r) = s by omega]
    ring
  rw [e]
  exact (IsSumSq.sq h).mul ((((isSumSq_pow_sub_pow hu (by rwa [add_sub_cancel_left]) s).mul
    ((hu.add hh).pow r)).add ((hu.pow s).mul
      (isSumSq_pow_sub_pow hh (by rwa [add_sub_cancel_right]) r))))

end Absorption

theorem isSumSq_smul_sq_add_smul_sq_add_smul_mul {R : Type*} [CommRing R] [Algebra ℝ R]
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : γ ^ 2 ≤ 4 * α * β) (x y : R) :
    IsSumSq (α • x ^ 2 + β • y ^ 2 + γ • (x * y)) := by
  have hsq : ∀ {c : ℝ}, 0 ≤ c → ∀ u : R, IsSumSq (c • u ^ 2) := fun hc u ↦
    (Real.isSquare_iff.2 hc).isSumSq.smul (IsSumSq.sq u)
  rcases hα.eq_or_lt with rfl | hα'
  · have hγ : γ = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (le_antisymm (by simpa using h) (sq_nonneg γ))
    subst hγ
    simpa using hsq hβ y
  · set d := β - γ ^ 2 / (4 * α)
    have hd : 0 ≤ d := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have h1 : 2 * α * (γ / (2 * α)) = γ := by field_simp
    have h2 : α * (γ / (2 * α)) ^ 2 + d = β := by
      simp only [d]
      field_simp
      ring
    have e : α • x ^ 2 + β • y ^ 2 + γ • (x * y) =
        α • (x + (γ / (2 * α)) • y) ^ 2 + d • y ^ 2 := by
      have h1' := congrArg (algebraMap ℝ R) h1
      have h2' := congrArg (algebraMap ℝ R) h2
      simp only [map_mul, map_add, map_pow, map_ofNat] at h1' h2'
      simp only [Algebra.smul_def]
      linear_combination (-(x * y)) * h1' + (-y ^ 2) * h2'
    rw [e]
    exact (hsq hα'.le _).add (hsq hd y)

end SoS

end
section
/- SumOfSquares.System -/


namespace SoS

open MvPolynomial

@[ext, use_set_notation_for_order] structure System (σ : Type*) where
   
  ineq : Set (MvPolynomial σ ℝ)
   
  eq : Set (MvPolynomial σ ℝ)

namespace System

variable {σ τ : Type*}

instance : EmptyCollection (System σ) := ⟨⟨∅, ∅⟩⟩

instance : Union (System σ) := ⟨fun A B ↦ ⟨A.ineq ∪ B.ineq, A.eq ∪ B.eq⟩⟩

instance : PartialOrder (System σ) where
  le A B := A.ineq ⊆ B.ineq ∧ A.eq ⊆ B.eq
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := System.ext (h₁.1.antisymm h₂.1) (h₁.2.antisymm h₂.2)

def ineqs (s : Set (MvPolynomial σ ℝ)) : System σ := ⟨s, ∅⟩

def eqs (s : Set (MvPolynomial σ ℝ)) : System σ := ⟨∅, s⟩

noncomputable def map (φ : σ → MvPolynomial τ ℝ) (A : System σ) : System τ :=
  ⟨aeval φ '' A.ineq, aeval φ '' A.eq⟩

variable {A B C : System σ} {s : Set (MvPolynomial σ ℝ)}

@[simp] theorem ineq_empty : (∅ : System σ).ineq = ∅ := rfl

@[simp] theorem eq_empty : (∅ : System σ).eq = ∅ := rfl

@[simp] theorem ineq_union : (A ∪ B).ineq = A.ineq ∪ B.ineq := rfl

@[simp] theorem eq_union : (A ∪ B).eq = A.eq ∪ B.eq := rfl

@[simp] theorem ineq_ineqs : (ineqs s).ineq = s := rfl

@[simp] theorem eq_ineqs : (ineqs s).eq = ∅ := rfl

@[simp] theorem ineq_eqs : (eqs s).ineq = ∅ := rfl

@[simp] theorem eq_eqs : (eqs s).eq = s := rfl

@[simp] theorem ineq_map (φ : σ → MvPolynomial τ ℝ) : (A.map φ).ineq = aeval φ '' A.ineq := rfl

@[simp] theorem eq_map (φ : σ → MvPolynomial τ ℝ) : (A.map φ).eq = aeval φ '' A.eq := rfl

@[simp] theorem map_empty (φ : σ → MvPolynomial τ ℝ) : (∅ : System σ).map φ = ∅ := by
  ext <;> simp [map]

@[simp] theorem map_ineqs (φ : σ → MvPolynomial τ ℝ) :
    (ineqs s).map φ = ineqs (aeval φ '' s) := by
  ext <;> simp [map, ineqs]

@[simp] theorem map_eqs (φ : σ → MvPolynomial τ ℝ) : (eqs s).map φ = eqs (aeval φ '' s) := by
  ext <;> simp [map, eqs]

@[simp] theorem map_union (φ : σ → MvPolynomial τ ℝ) : (A ∪ B).map φ = A.map φ ∪ B.map φ := by
  ext <;> simp [map, Set.image_union]

theorem subset_def : A ⊆ B ↔ A.ineq ⊆ B.ineq ∧ A.eq ⊆ B.eq := Iff.rfl

@[simp] theorem subset_union_left : A ⊆ A ∪ B := ⟨Set.subset_union_left, Set.subset_union_left⟩

@[simp] theorem subset_union_right : B ⊆ A ∪ B := ⟨Set.subset_union_right, Set.subset_union_right⟩

theorem union_subset (h₁ : A ⊆ C) (h₂ : B ⊆ C) : A ∪ B ⊆ C :=
  ⟨Set.union_subset h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩

@[simp] theorem union_subset_iff : A ∪ B ⊆ C ↔ A ⊆ C ∧ B ⊆ C :=
  ⟨fun h ↦ ⟨subset_union_left.trans h, subset_union_right.trans h⟩, fun h ↦ union_subset h.1 h.2⟩

@[simp] theorem empty_subset : (∅ : System σ) ⊆ A := ⟨Set.empty_subset _, Set.empty_subset _⟩

@[simp] theorem ineqs_subset_iff : ineqs s ⊆ A ↔ s ⊆ A.ineq := by
  simp [subset_def, ineqs]

@[simp] theorem eqs_subset_iff : eqs s ⊆ A ↔ s ⊆ A.eq := by
  simp [subset_def, eqs]

end System

noncomputable def sphereSystem (ι : Type*) [Fintype ι] : System ι :=
  System.eqs {∑ i, X i ^ 2 - 1}

noncomputable def cubeSystem (ι : Type*) : System ι :=
  System.eqs (Set.range fun i ↦ X i ^ 2 - 1)

theorem X_sq_sub_one_mem_cubeSystem {ι : Type*} (i : ι) :
    (X i ^ 2 - 1 : MvPolynomial ι ℝ) ∈ (cubeSystem ι).eq :=
  ⟨i, rfl⟩

end SoS

end
section
/- SumOfSquares.Proof -/


namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

structure IdealCertificate (A : System σ) where
   
  terms : List (MvPolynomial σ ℝ × MvPolynomial σ ℝ)
   
  mem_eq : ∀ t ∈ terms, t.1 ∈ A.eq

namespace IdealCertificate

variable {A B : System σ} (c c' : IdealCertificate A)

noncomputable def value : MvPolynomial σ ℝ := (c.terms.map fun t ↦ t.2 * t.1).sum

def DegreeLE (k : ℕ) : Prop := ∀ t ∈ c.terms, t.2.totalDegree + t.1.totalDegree ≤ k

noncomputable def size : ℝ := (c.terms.map fun t ↦ coeffNorm1 t.2 * coeffNorm1 t.1).sum

theorem size_nonneg : 0 ≤ c.size :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    positivity

theorem coeffNorm1_value_le : coeffNorm1 c.value ≤ c.size := by
  refine (coeffNorm1_list_sum_le _).trans (le_of_eq_of_le (by rw [List.map_map]) ?_)
  exact List.sum_le_sum fun t _ ↦ coeffNorm1_mul_le _ _

variable {c c'}

theorem totalDegree_value_le {k : ℕ} (h : c.DegreeLE k) : c.value.totalDegree ≤ k := by
  refine totalDegree_list_sum_le fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact (totalDegree_mul _ _).trans (h t ht)

theorem DegreeLE.mono {k k' : ℕ} (h : c.DegreeLE k) (hk : k ≤ k') : c.DegreeLE k' :=
  fun t ht ↦ (h t ht).trans hk

def zero (A : System σ) : IdealCertificate A := ⟨[], by simp⟩

def ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) : IdealCertificate A :=
  ⟨[(h, r)], by simpa using hh⟩

def add (c c' : IdealCertificate A) : IdealCertificate A :=
  ⟨c.terms ++ c'.terms, fun t ht ↦ (List.mem_append.1 ht).elim (c.mem_eq t) (c'.mem_eq t)⟩

noncomputable def mulLeft (s : MvPolynomial σ ℝ) (c : IdealCertificate A) : IdealCertificate A :=
  ⟨c.terms.map fun t ↦ (t.1, s * t.2), fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact c.mem_eq u hu⟩

def ofSubset (hAB : A ⊆ B) (c : IdealCertificate A) : IdealCertificate B :=
  ⟨c.terms, fun t ht ↦ hAB.2 (c.mem_eq t ht)⟩

@[simp] theorem value_zero : (zero A).value = 0 := by simp [zero, value]

@[simp] theorem value_ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) :
    (ofEq hh r).value = r * h := by
  simp [ofEq, value]

@[simp] theorem value_add (c c' : IdealCertificate A) : (c.add c').value = c.value + c'.value := by
  simp [add, value]

@[simp] theorem value_mulLeft (s : MvPolynomial σ ℝ) (c : IdealCertificate A) :
    (c.mulLeft s).value = s * c.value := by
  simp only [mulLeft, value, List.map_map]
  rw [← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ by simp [mul_assoc])

theorem size_zero : (zero A).size = 0 := by simp [zero, size]

theorem size_ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) :
    (ofEq hh r).size = coeffNorm1 r * coeffNorm1 h := by
  simp [ofEq, size]

theorem size_add (c c' : IdealCertificate A) : (c.add c').size = c.size + c'.size := by
  simp [add, size]

theorem size_mulLeft_le (s : MvPolynomial σ ℝ) (c : IdealCertificate A) :
    (c.mulLeft s).size ≤ coeffNorm1 s * c.size := by
  simp only [mulLeft, size, List.map_map]
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun t _ ↦ ?_
  simp only [Function.comp, ← mul_assoc]
  gcongr
  exact coeffNorm1_mul_le _ _

theorem degreeLE_zero (k : ℕ) : (zero A).DegreeLE k := by simp [zero, DegreeLE]

theorem degreeLE_ofEq {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ) {k : ℕ}
    (hk : r.totalDegree + h.totalDegree ≤ k) : (ofEq hh r).DegreeLE k := by
  simpa [ofEq, DegreeLE] using hk

theorem DegreeLE.add {k : ℕ} (h : c.DegreeLE k) (h' : c'.DegreeLE k) : (c.add c').DegreeLE k :=
  fun t ht ↦ (List.mem_append.1 ht).elim (h t) (h' t)

theorem DegreeLE.mulLeft (s : MvPolynomial σ ℝ) {k : ℕ} (h : c.DegreeLE k) :
    (c.mulLeft s).DegreeLE (s.totalDegree + k) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have := h u hu
  have := totalDegree_mul s u.2
  dsimp only
  omega

end IdealCertificate

structure Certificate (A : System σ) where
   
  pos : List (Finset (MvPolynomial σ ℝ) × MvPolynomial σ ℝ)
   
  ideal : IdealCertificate A
   
  subset_ineq : ∀ t ∈ pos, (t.1 : Set (MvPolynomial σ ℝ)) ⊆ A.ineq
   
  isSumSq_pos : ∀ t ∈ pos, IsSumSq t.2

namespace Certificate

variable {A B : System σ} (c c' : Certificate A)

noncomputable def posValue : MvPolynomial σ ℝ := (c.pos.map fun t ↦ t.2 * ∏ p ∈ t.1, p).sum

noncomputable def value : MvPolynomial σ ℝ := c.posValue + c.ideal.value

def DegreeLE (k : ℕ) : Prop :=
  (∀ t ∈ c.pos, t.2.totalDegree + ∑ p ∈ t.1, p.totalDegree ≤ k) ∧ c.ideal.DegreeLE k

def WidthLE (q : ℕ) : Prop := ∀ t ∈ c.pos, t.1.card ≤ q

noncomputable def posSize : ℝ := (c.pos.map fun t ↦ coeffNorm1 t.2 * ∏ p ∈ t.1, coeffNorm1 p).sum

noncomputable def size : ℝ := c.posSize + c.ideal.size

theorem posSize_nonneg : 0 ≤ c.posSize :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (coeffNorm1_nonneg _) (prod_nonneg fun _ _ ↦ coeffNorm1_nonneg _)

theorem size_nonneg : 0 ≤ c.size := add_nonneg c.posSize_nonneg c.ideal.size_nonneg

theorem coeffNorm1_posValue_le : coeffNorm1 c.posValue ≤ c.posSize := by
  refine (coeffNorm1_list_sum_le _).trans (le_of_eq_of_le (by rw [List.map_map]) ?_)
  refine List.sum_le_sum fun t _ ↦ ?_
  exact (coeffNorm1_mul_le _ _).trans (by gcongr; exact coeffNorm1_prod_le _ _)

theorem coeffNorm1_value_le : coeffNorm1 c.value ≤ c.size :=
  (coeffNorm1_add_le _ _).trans (add_le_add c.coeffNorm1_posValue_le c.ideal.coeffNorm1_value_le)

variable {c c'}

theorem totalDegree_posValue_le {k : ℕ} (h : c.DegreeLE k) : c.posValue.totalDegree ≤ k := by
  refine totalDegree_list_sum_le fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact (totalDegree_mul _ _).trans ((add_le_add le_rfl (totalDegree_finsetProd _ _)).trans
    (h.1 t ht))

theorem totalDegree_value_le {k : ℕ} (h : c.DegreeLE k) : c.value.totalDegree ≤ k :=
  (totalDegree_add _ _).trans
    (max_le (totalDegree_posValue_le h) (IdealCertificate.totalDegree_value_le h.2))

theorem DegreeLE.mono {k k' : ℕ} (h : c.DegreeLE k) (hk : k ≤ k') : c.DegreeLE k' :=
  ⟨fun t ht ↦ (h.1 t ht).trans hk, h.2.mono hk⟩

theorem WidthLE.mono {q q' : ℕ} (h : c.WidthLE q) (hq : q ≤ q') : c.WidthLE q' :=
  fun t ht ↦ (h t ht).trans hq

def zero (A : System σ) : Certificate A :=
  ⟨[], .zero A, by simp, by simp⟩

def ofIsSumSq (A : System σ) {s : MvPolynomial σ ℝ} (hs : IsSumSq s) : Certificate A :=
  ⟨[(∅, s)], .zero A, by simp, by simpa using hs⟩

noncomputable def ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) : Certificate A :=
  ⟨[({p}, 1)], .zero A, by simpa using hp, by simp⟩

def ofIdeal (c : IdealCertificate A) : Certificate A :=
  ⟨[], c, by simp, by simp⟩

def add (c c' : Certificate A) : Certificate A where
  pos := c.pos ++ c'.pos
  ideal := c.ideal.add c'.ideal
  subset_ineq t ht := (List.mem_append.1 ht).elim (c.subset_ineq t) (c'.subset_ineq t)
  isSumSq_pos t ht := (List.mem_append.1 ht).elim (c.isSumSq_pos t) (c'.isSumSq_pos t)

noncomputable def mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (c : Certificate A) :
    Certificate A where
  pos := c.pos.map fun t ↦ (t.1, s * t.2)
  ideal := c.ideal.mulLeft s
  subset_ineq t ht := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact c.subset_ineq u hu
  isSumSq_pos t ht := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hs.mul (c.isSumSq_pos u hu)

def ofSubset (hAB : A ⊆ B) (c : Certificate A) : Certificate B :=
  ⟨c.pos, c.ideal.ofSubset hAB, fun t ht ↦ (c.subset_ineq t ht).trans hAB.1, c.isSumSq_pos⟩

@[simp] theorem value_zero : (zero A).value = 0 := by simp [zero, value, posValue]

@[simp] theorem value_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) :
    (ofIsSumSq A hs).value = s := by
  simp [ofIsSumSq, value, posValue]

@[simp] theorem value_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) : (ofIneq hp).value = p := by
  simp [ofIneq, value, posValue]

@[simp] theorem value_ofIdeal (c : IdealCertificate A) : (ofIdeal c).value = c.value := by
  simp [ofIdeal, value, posValue]

@[simp] theorem value_add (c c' : Certificate A) : (c.add c').value = c.value + c'.value := by
  simp only [add, value, posValue, List.map_append, List.sum_append, IdealCertificate.value_add]
  ring

@[simp] theorem value_mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (c : Certificate A) :
    (c.mulSumSq hs).value = s * c.value := by
  simp only [mulSumSq, value, posValue, List.map_map, mul_add, IdealCertificate.value_mulLeft]
  rw [← List.sum_map_mul_left]
  congr 2
  exact List.map_congr_left fun t _ ↦ by simp [mul_assoc]

theorem size_zero : (zero A).size = 0 := by simp [zero, size, posSize, IdealCertificate.size_zero]

theorem size_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) :
    (ofIsSumSq A hs).size = coeffNorm1 s := by
  simp [ofIsSumSq, size, posSize, IdealCertificate.size_zero]

theorem size_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) :
    (ofIneq hp).size = coeffNorm1 p := by
  simp [ofIneq, size, posSize, IdealCertificate.size_zero, coeffNorm1_one]

theorem size_ofIdeal (c : IdealCertificate A) : (ofIdeal c).size = c.size := by
  simp [ofIdeal, size, posSize]

theorem size_add (c c' : Certificate A) : (c.add c').size = c.size + c'.size := by
  simp only [add, size, posSize, List.map_append, List.sum_append, IdealCertificate.size_add]
  ring

theorem size_mulSumSq_le {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (c : Certificate A) :
    (c.mulSumSq hs).size ≤ coeffNorm1 s * c.size := by
  rw [size, size, mul_add]
  refine add_le_add ?_ (c.ideal.size_mulLeft_le s)
  simp only [mulSumSq, posSize, List.map_map]
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun t _ ↦ ?_
  simp only [Function.comp, ← mul_assoc]
  gcongr
  exact coeffNorm1_mul_le _ _

theorem degreeLE_zero (k : ℕ) : (zero A).DegreeLE k :=
  ⟨by simp [zero], IdealCertificate.degreeLE_zero k⟩

theorem degreeLE_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) {k : ℕ}
    (hk : s.totalDegree ≤ k) : (ofIsSumSq A hs).DegreeLE k :=
  ⟨by simpa [ofIsSumSq] using hk, IdealCertificate.degreeLE_zero k⟩

theorem degreeLE_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) {k : ℕ}
    (hk : p.totalDegree ≤ k) : (ofIneq hp).DegreeLE k :=
  ⟨by simpa [ofIneq] using hk, IdealCertificate.degreeLE_zero k⟩

theorem degreeLE_ofIdeal {c : IdealCertificate A} {k : ℕ} (hk : c.DegreeLE k) :
    (ofIdeal c).DegreeLE k :=
  ⟨by simp [ofIdeal], hk⟩

theorem DegreeLE.add {k : ℕ} (h : c.DegreeLE k) (h' : c'.DegreeLE k) : (c.add c').DegreeLE k :=
  ⟨fun t ht ↦ (List.mem_append.1 ht).elim (h.1 t) (h'.1 t), h.2.add h'.2⟩

theorem DegreeLE.mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) {k : ℕ} (h : c.DegreeLE k) :
    (c.mulSumSq hs).DegreeLE (s.totalDegree + k) := by
  refine ⟨fun t ht ↦ ?_, h.2.mulLeft s⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  have := h.1 u hu
  have := totalDegree_mul s u.2
  dsimp only
  omega

theorem widthLE_zero (q : ℕ) : (zero A).WidthLE q := by simp [zero, WidthLE]

theorem widthLE_ofIsSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (q : ℕ) :
    (ofIsSumSq A hs).WidthLE q := by
  simp [ofIsSumSq, WidthLE]

theorem widthLE_ofIneq {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) {q : ℕ} (hq : 1 ≤ q) :
    (ofIneq hp).WidthLE q := by
  simpa [ofIneq, WidthLE] using hq

theorem widthLE_ofIdeal (c : IdealCertificate A) (q : ℕ) : (ofIdeal c).WidthLE q := by
  simp [ofIdeal, WidthLE]

theorem WidthLE.add {q : ℕ} (h : c.WidthLE q) (h' : c'.WidthLE q) : (c.add c').WidthLE q :=
  fun t ht ↦ (List.mem_append.1 ht).elim (h t) (h' t)

theorem WidthLE.mulSumSq {s : MvPolynomial σ ℝ} (hs : IsSumSq s) {q : ℕ} (h : c.WidthLE q) :
    (c.mulSumSq hs).WidthLE q := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact h u hu

end Certificate

def Derives (A : System σ) (k q : ℕ) (Z : ℝ) (g : MvPolynomial σ ℝ) : Prop :=
  ∃ c : Certificate A, c.value = g ∧ c.DegreeLE k ∧ c.WidthLE q ∧ c.size ≤ Z

def DerivesEq (A : System σ) (k : ℕ) (Z : ℝ) (b : MvPolynomial σ ℝ) : Prop :=
  ∃ c : IdealCertificate A, c.value = b ∧ c.DegreeLE k ∧ c.size ≤ Z

namespace Derives

variable {A B : System σ} {k k' q q' : ℕ} {Z Z' Z₁ Z₂ : ℝ} {g g' g₁ g₂ : MvPolynomial σ ℝ}

theorem size_nonneg (h : Derives A k q Z g) : 0 ≤ Z := by
  obtain ⟨c, -, -, -, hZ⟩ := h
  exact c.size_nonneg.trans hZ

theorem coeffNorm1_le (h : Derives A k q Z g) : coeffNorm1 g ≤ Z := by
  obtain ⟨c, rfl, -, -, hZ⟩ := h
  exact c.coeffNorm1_value_le.trans hZ

theorem totalDegree_le (h : Derives A k q Z g) : g.totalDegree ≤ k := by
  obtain ⟨c, rfl, hk, -, -⟩ := h
  exact Certificate.totalDegree_value_le hk

theorem isSumSq_of_empty (h : Derives (∅ : System σ) k q Z g) : IsSumSq g := by
  obtain ⟨c, rfl, -, -, -⟩ := h
  have hI : c.ideal.value = 0 := by
    have : c.ideal.terms = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ by
      simpa using c.ideal.mem_eq t ht
    simp [IdealCertificate.value, this]
  rw [Certificate.value, hI, add_zero, Certificate.posValue]
  have key : ∀ l : List (Finset (MvPolynomial σ ℝ) × MvPolynomial σ ℝ),
      (∀ t ∈ l, t.1 = ∅ ∧ IsSumSq t.2) → IsSumSq (l.map fun t ↦ t.2 * ∏ p ∈ t.1, p).sum := by
    intro l hl
    induction l with
    | nil => exact IsSumSq.zero
    | cons t l ih =>
      obtain ⟨h1, h2⟩ := hl t List.mem_cons_self
      rw [List.map_cons, List.sum_cons, h1, prod_empty, mul_one]
      exact h2.add (ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
  refine key _ fun t ht ↦ ⟨?_, c.isSumSq_pos t ht⟩
  have := c.subset_ineq t ht
  simpa [Set.subset_empty_iff] using this

private theorem exists_isSumSq_eq_add_mul_aux {b : MvPolynomial σ ℝ}
    (l : List (Finset (MvPolynomial σ ℝ) × MvPolynomial σ ℝ))
    (hl : ∀ t ∈ l, (t.1 = ∅ ∨ t.1 = {b}) ∧ IsSumSq t.2 ∧
      t.2.totalDegree + ∑ p ∈ t.1, p.totalDegree ≤ k) :
    ∃ σ₀ σ₁ : MvPolynomial σ ℝ, IsSumSq σ₀ ∧ IsSumSq σ₁ ∧
      (l.map fun t ↦ t.2 * ∏ p ∈ t.1, p).sum = σ₀ + σ₁ * b ∧ σ₀.totalDegree ≤ k ∧
      (σ₁ = 0 ∨ σ₁.totalDegree + b.totalDegree ≤ k) ∧
      coeffNorm1 σ₀ + coeffNorm1 σ₁ * coeffNorm1 b ≤
        (l.map fun t ↦ coeffNorm1 t.2 * ∏ p ∈ t.1, coeffNorm1 p).sum := by
  induction l with
  | nil => exact ⟨0, 0, IsSumSq.zero, IsSumSq.zero, by simp, by simp, Or.inl rfl, by simp⟩
  | cons t l ih =>
    obtain ⟨σ₀, σ₁, h₀, h₁, he, hd₀, hd₁, hZ⟩ := ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
    obtain ⟨ht | ht, hts, htd⟩ := hl t List.mem_cons_self
    · rw [ht, sum_empty, add_zero] at htd
      refine ⟨t.2 + σ₀, σ₁, hts.add h₀, h₁, ?_, (totalDegree_add _ _).trans (max_le htd hd₀), hd₁,
        ?_⟩
      · rw [List.map_cons, List.sum_cons, he, ht, prod_empty]
        ring
      · rw [List.map_cons, List.sum_cons, ht, prod_empty, mul_one]
        linarith [coeffNorm1_add_le t.2 σ₀]
    · rw [ht, sum_singleton] at htd
      refine ⟨σ₀, t.2 + σ₁, h₀, hts.add h₁, ?_, hd₀, Or.inr ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, he, ht, prod_singleton]
        ring
      · have h := totalDegree_add t.2 σ₁
        rcases hd₁ with rfl | hd₁
        · rwa [add_zero]
        · exact (Nat.add_le_add_right h _).trans (by omega)
      · rw [List.map_cons, List.sum_cons, ht, prod_singleton]
        nlinarith [coeffNorm1_add_le t.2 σ₁, coeffNorm1_nonneg b]

theorem exists_isSumSq_eq_add_mul {b : MvPolynomial σ ℝ}
    (h : Derives (System.ineqs {b}) k q Z g) :
    ∃ σ₀ σ₁ : MvPolynomial σ ℝ, IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ g = σ₀ + σ₁ * b ∧
      σ₀.totalDegree ≤ k ∧ (σ₁ = 0 ∨ σ₁.totalDegree + b.totalDegree ≤ k) ∧
      coeffNorm1 σ₀ + coeffNorm1 σ₁ * coeffNorm1 b ≤ Z := by
  classical
  obtain ⟨c, rfl, hd, -, hZ⟩ := h
  have hI : c.ideal.value = 0 := by
    have : c.ideal.terms = [] := List.eq_nil_iff_forall_not_mem.2 fun t ht ↦ by
      simpa using c.ideal.mem_eq t ht
    simp [IdealCertificate.value, this]
  obtain ⟨σ₀, σ₁, h₀, h₁, he, hd₀, hd₁, hZ'⟩ := exists_isSumSq_eq_add_mul_aux c.pos fun t ht ↦
    ⟨Finset.subset_singleton_iff.1 fun p hp ↦ by simpa using c.subset_ineq t ht hp,
      c.isSumSq_pos t ht, hd.1 t ht⟩
  refine ⟨σ₀, σ₁, h₀, h₁, ?_, hd₀, hd₁,
    hZ'.trans ((le_add_of_nonneg_right c.ideal.size_nonneg).trans hZ)⟩
  rw [Certificate.value, hI, add_zero, Certificate.posValue, he]

theorem mono (h : Derives A k q Z g) (hk : k ≤ k') (hZ : Z ≤ Z') : Derives A k' q Z' g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  exact ⟨c, hc, hd.mono hk, hw, hs.trans hZ⟩

theorem mono_degree (h : Derives A k q Z g) (hk : k ≤ k') : Derives A k' q Z g :=
  h.mono hk le_rfl

theorem mono_size (h : Derives A k q Z g) (hZ : Z ≤ Z') : Derives A k q Z' g :=
  h.mono le_rfl hZ

theorem mono_width (h : Derives A k q Z g) (hq : q ≤ q') : Derives A k q' Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  exact ⟨c, hc, hd, hw.mono hq, hs⟩

theorem congr (h : Derives A k q Z g) (e : g = g') : Derives A k q Z g' := e ▸ h

theorem of_subset (hAB : A ⊆ B) (h : Derives A k q Z g) : Derives B k q Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  exact ⟨c.ofSubset hAB, hc, hd, hw, hs⟩

theorem of_width_zero (h : Derives A k 0 Z g) (hAB : A.eq ⊆ B.eq) : Derives B k 0 Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  have hpos : ∀ t ∈ c.pos, t.1 = ∅ := fun t ht ↦ Finset.card_eq_zero.1 (Nat.le_zero.1 (hw t ht))
  exact ⟨⟨c.pos, ⟨c.ideal.terms, fun t ht ↦ hAB (c.ideal.mem_eq t ht)⟩,
    fun t ht ↦ by simp [hpos t ht], c.isSumSq_pos⟩, hc, hd, hw, hs⟩

theorem min_ncard (hA : A.ineq.Finite) (h : Derives A k q Z g) :
    Derives A k (min q A.ineq.ncard) Z g := by
  obtain ⟨c, hc, hd, hw, hs⟩ := h
  refine ⟨c, hc, hd, fun t ht ↦ le_min (hw t ht) ?_, hs⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (c.subset_ineq t ht) hA

theorem zero (A : System σ) (k q : ℕ) (hZ : 0 ≤ Z) : Derives A k q Z 0 :=
  ⟨Certificate.zero A, Certificate.value_zero, Certificate.degreeLE_zero k,
    Certificate.widthLE_zero q, by rw [Certificate.size_zero]; exact hZ⟩

theorem of_isSumSq (A : System σ) {p : MvPolynomial σ ℝ} (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ k) (hZ : coeffNorm1 p ≤ Z) : Derives A k q Z p :=
  ⟨Certificate.ofIsSumSq A hp, Certificate.value_ofIsSumSq hp,
    Certificate.degreeLE_ofIsSumSq hp hdeg, Certificate.widthLE_ofIsSumSq hp q,
    by rwa [Certificate.size_ofIsSumSq]⟩

theorem one (A : System σ) : Derives A 0 0 1 1 :=
  of_isSumSq A IsSumSq.one (by simp) (by simp [coeffNorm1_one])

theorem of_mem {p : MvPolynomial σ ℝ} (hp : p ∈ A.ineq) (hdeg : p.totalDegree ≤ k)
    (hq : 1 ≤ q := by omega) : Derives A k q (coeffNorm1 p) p :=
  ⟨Certificate.ofIneq hp, Certificate.value_ofIneq hp, Certificate.degreeLE_ofIneq hp hdeg,
    Certificate.widthLE_ofIneq hp hq, (Certificate.size_ofIneq hp).le⟩

theorem ideal {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ)
    (hd : r.totalDegree + h.totalDegree ≤ k) :
    Derives A k q (coeffNorm1 r * coeffNorm1 h) (r * h) := by
  refine ⟨.ofIdeal (.ofEq hh r), by simp, Certificate.degreeLE_ofIdeal
    (IdealCertificate.degreeLE_ofEq hh r hd), Certificate.widthLE_ofIdeal _ q, ?_⟩
  rw [Certificate.size_ofIdeal, IdealCertificate.size_ofEq]

theorem add (h₁ : Derives A k q Z₁ g₁) (h₂ : Derives A k q Z₂ g₂) :
    Derives A k q (Z₁ + Z₂) (g₁ + g₂) := by
  obtain ⟨c₁, rfl, hd₁, hw₁, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hd₂, hw₂, hs₂⟩ := h₂
  exact ⟨c₁.add c₂, Certificate.value_add c₁ c₂, hd₁.add hd₂, hw₁.add hw₂,
    by rw [Certificate.size_add]; exact add_le_add hs₁ hs₂⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → MvPolynomial σ ℝ} {Z : ι → ℝ}
    (h : ∀ i ∈ s, Derives A k q (Z i) (g i)) :
    Derives A k q (∑ i ∈ s, Z i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A k q le_rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem list_sum {α : Type*} (l : List α) {f : α → MvPolynomial σ ℝ} {Z : α → ℝ}
    (h : ∀ x ∈ l, Derives A k q (Z x) (f x)) :
    Derives A k q (l.map Z).sum (l.map f).sum := by
  induction l with
  | nil => simpa using zero A k q le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

theorem mul_left {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (h : Derives A k q Z g) :
    Derives A (s.totalDegree + k) q (coeffNorm1 s * Z) (s * g) := by
  obtain ⟨c, rfl, hd, hw, hZ⟩ := h
  exact ⟨c.mulSumSq hs, Certificate.value_mulSumSq hs c, hd.mulSumSq hs, hw.mulSumSq hs,
    (Certificate.size_mulSumSq_le hs c).trans (by gcongr)⟩

protected theorem C_mul {c : ℝ} (hc : 0 ≤ c) (h : Derives A k q Z g) :
    Derives A k q (c * Z) (C c * g) := by
  have := h.mul_left (isSumSq_C hc)
  rwa [totalDegree_C, zero_add, coeffNorm1_C, abs_of_nonneg hc] at this

end Derives

namespace DerivesEq

variable {A B : System σ} {k k' q : ℕ} {Z Z' Z₁ Z₂ : ℝ} {b b' b₁ b₂ : MvPolynomial σ ℝ}

theorem size_nonneg (h : DerivesEq A k Z b) : 0 ≤ Z := by
  obtain ⟨c, -, -, hZ⟩ := h
  exact c.size_nonneg.trans hZ

theorem coeffNorm1_le (h : DerivesEq A k Z b) : coeffNorm1 b ≤ Z := by
  obtain ⟨c, rfl, -, hZ⟩ := h
  exact c.coeffNorm1_value_le.trans hZ

theorem totalDegree_le (h : DerivesEq A k Z b) : b.totalDegree ≤ k := by
  obtain ⟨c, rfl, hk, -⟩ := h
  exact IdealCertificate.totalDegree_value_le hk

theorem mono (h : DerivesEq A k Z b) (hk : k ≤ k') (hZ : Z ≤ Z') : DerivesEq A k' Z' b := by
  obtain ⟨c, hc, hd, hs⟩ := h
  exact ⟨c, hc, hd.mono hk, hs.trans hZ⟩

theorem mono_degree (h : DerivesEq A k Z b) (hk : k ≤ k') : DerivesEq A k' Z b :=
  h.mono hk le_rfl

theorem mono_size (h : DerivesEq A k Z b) (hZ : Z ≤ Z') : DerivesEq A k Z' b :=
  h.mono le_rfl hZ

theorem congr (h : DerivesEq A k Z b) (e : b = b') : DerivesEq A k Z b' := e ▸ h

theorem of_subset (hAB : A ⊆ B) (h : DerivesEq A k Z b) : DerivesEq B k Z b := by
  obtain ⟨c, hc, hd, hs⟩ := h
  exact ⟨c.ofSubset hAB, hc, hd, hs⟩

theorem zero (A : System σ) (k : ℕ) (hZ : 0 ≤ Z) : DerivesEq A k Z 0 :=
  ⟨IdealCertificate.zero A, IdealCertificate.value_zero, IdealCertificate.degreeLE_zero k,
    by rw [IdealCertificate.size_zero]; exact hZ⟩

theorem ideal {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (r : MvPolynomial σ ℝ)
    (hd : r.totalDegree + h.totalDegree ≤ k) :
    DerivesEq A k (coeffNorm1 r * coeffNorm1 h) (r * h) :=
  ⟨.ofEq hh r, IdealCertificate.value_ofEq hh r, IdealCertificate.degreeLE_ofEq hh r hd,
    (IdealCertificate.size_ofEq hh r).le⟩

theorem of_mem {h : MvPolynomial σ ℝ} (hh : h ∈ A.eq) (hd : h.totalDegree ≤ k) :
    DerivesEq A k (coeffNorm1 h) h := by
  simpa [coeffNorm1_one] using ideal hh 1 (by simpa using hd)

theorem add (h₁ : DerivesEq A k Z₁ b₁) (h₂ : DerivesEq A k Z₂ b₂) :
    DerivesEq A k (Z₁ + Z₂) (b₁ + b₂) := by
  obtain ⟨c₁, rfl, hd₁, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hd₂, hs₂⟩ := h₂
  exact ⟨c₁.add c₂, IdealCertificate.value_add c₁ c₂, hd₁.add hd₂,
    by rw [IdealCertificate.size_add]; exact add_le_add hs₁ hs₂⟩

theorem mul_left (s : MvPolynomial σ ℝ) (h : DerivesEq A k Z b) :
    DerivesEq A (s.totalDegree + k) (coeffNorm1 s * Z) (s * b) := by
  obtain ⟨c, rfl, hd, hs⟩ := h
  exact ⟨c.mulLeft s, IdealCertificate.value_mulLeft s c, hd.mulLeft s,
    (c.size_mulLeft_le s).trans (by gcongr)⟩

protected theorem C_mul (c : ℝ) (h : DerivesEq A k Z b) : DerivesEq A k (|c| * Z) (C c * b) := by
  have := h.mul_left (C c)
  rwa [totalDegree_C, zero_add, coeffNorm1_C] at this

theorem neg (h : DerivesEq A k Z b) : DerivesEq A k Z (-b) := by
  have := h.C_mul (-1)
  rwa [abs_neg, abs_one, one_mul, C_neg, C_1, neg_one_mul] at this

theorem sub (h₁ : DerivesEq A k Z₁ b₁) (h₂ : DerivesEq A k Z₂ b₂) :
    DerivesEq A k (Z₁ + Z₂) (b₁ - b₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem sum {ι : Type*} (s : Finset ι) {b : ι → MvPolynomial σ ℝ} {Z : ι → ℝ}
    (h : ∀ i ∈ s, DerivesEq A k (Z i) (b i)) :
    DerivesEq A k (∑ i ∈ s, Z i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A k le_rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem list_sum {α : Type*} (l : List α) {f : α → MvPolynomial σ ℝ} {Z : α → ℝ}
    (h : ∀ x ∈ l, DerivesEq A k (Z x) (f x)) :
    DerivesEq A k (l.map Z).sum (l.map f).sum := by
  induction l with
  | nil => simpa using zero A k le_rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

theorem derives (h : DerivesEq A k Z b) : Derives A k q Z b := by
  obtain ⟨c, rfl, hd, hs⟩ := h
  exact ⟨.ofIdeal c, Certificate.value_ofIdeal c, Certificate.degreeLE_ofIdeal hd,
    Certificate.widthLE_ofIdeal c q, by rwa [Certificate.size_ofIdeal]⟩

end DerivesEq

end SoS

end
section
/- SumOfSquares.Calculus -/


namespace SoS

open MvPolynomial Finset

variable {σ τ : Type*}

private theorem list_sum_map_flatMap {α β γ M : Type*} [AddCommMonoid M] (l : List α) (l' : List β)
    (G : α → β → γ) (f : γ → M) :
    ((l.flatMap fun a ↦ l'.map (G a)).map f).sum =
      (l.map fun a ↦ (l'.map fun b ↦ f (G a b)).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih, Function.comp_def]

private theorem list_sum_mul_list_sum {α β R : Type*} [CommSemiring R] (l : List α) (l' : List β)
    (f : α → R) (g : β → R) :
    (l.map f).sum * (l'.map g).sum = (l.map fun a ↦ (l'.map fun b ↦ f a * g b).sum).sum := by
  rw [← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left fun a _ ↦ (List.sum_map_mul_left _ _ _).symm)

namespace Certificate

variable {A : System σ}

open Classical in

noncomputable def mul (c c' : Certificate A) : Certificate A where
  pos := c.pos.flatMap fun t ↦ c'.pos.map fun t' ↦
    (symmDiff t.1 t'.1, t.2 * t'.2 * (∏ p ∈ t.1 ∩ t'.1, p) ^ 2)
  ideal := (c.ideal.mulLeft c'.value).add (c'.ideal.mulLeft c.posValue)
  subset_ineq t ht := by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
    intro p hp
    rcases Finset.mem_union.1 (Finset.symmDiff_subset_union (Finset.mem_coe.1 hp)) with h | h
    · exact c.subset_ineq u hu h
    · exact c'.subset_ineq u' hu' h
  isSumSq_pos t ht := by
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
    exact ((c.isSumSq_pos u hu).mul (c'.isSumSq_pos u' hu')).mul (IsSumSq.sq _)

theorem value_mul (c c' : Certificate A) : (c.mul c').value = c.value * c'.value := by
  classical
  have hpos : (c.mul c').posValue = c.posValue * c'.posValue := by
    simp only [mul, posValue]
    rw [list_sum_map_flatMap, list_sum_mul_list_sum]
    refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun t' _ ↦ ?_)
    convert congrArg (t.2 * t'.2 * ·) (prod_mul_prod_eq_sq_mul_prod (fun p ↦ p) t.1 t'.1).symm
      using 1 <;> ring
  rw [value, hpos]
  simp only [mul, IdealCertificate.value_add, IdealCertificate.value_mulLeft, value]
  ring

theorem size_mul_le (c c' : Certificate A) : (c.mul c').size ≤ c.size * c'.size := by
  classical
  have hpos : (c.mul c').posSize ≤ c.posSize * c'.posSize := by
    simp only [mul, posSize]
    rw [list_sum_map_flatMap, list_sum_mul_list_sum]
    refine List.sum_le_sum fun t _ ↦ List.sum_le_sum fun t' _ ↦ ?_
    calc coeffNorm1 (t.2 * t'.2 * (∏ p ∈ t.1 ∩ t'.1, p) ^ 2) *
          ∏ p ∈ symmDiff t.1 t'.1, coeffNorm1 p
        ≤ coeffNorm1 t.2 * coeffNorm1 t'.2 * (∏ p ∈ t.1 ∩ t'.1, coeffNorm1 p) ^ 2 *
            ∏ p ∈ symmDiff t.1 t'.1, coeffNorm1 p := by
          gcongr
          refine (coeffNorm1_mul_le _ _).trans ?_
          gcongr
          · exact coeffNorm1_mul_le _ _
          · exact (coeffNorm1_pow_le _ 2).trans (by gcongr; exact coeffNorm1_prod_le _ _)
      _ = coeffNorm1 t.2 * (∏ p ∈ t.1, coeffNorm1 p) *
            (coeffNorm1 t'.2 * ∏ p ∈ t'.1, coeffNorm1 p) := by
          rw [mul_mul_mul_comm (coeffNorm1 t.2), prod_mul_prod_eq_sq_mul_prod]
          ring
  have hideal : (c.mul c').ideal.size ≤ c'.size * c.ideal.size + c.posSize * c'.ideal.size := by
    simp only [mul, IdealCertificate.size_add]
    refine add_le_add ((c.ideal.size_mulLeft_le _).trans ?_)
      ((c'.ideal.size_mulLeft_le _).trans ?_)
    · gcongr
      · exact c.ideal.size_nonneg
      · exact c'.coeffNorm1_value_le
    · gcongr
      · exact c'.ideal.size_nonneg
      · exact c.coeffNorm1_posValue_le
  calc (c.mul c').size ≤
      c.posSize * c'.posSize + (c'.size * c.ideal.size + c.posSize * c'.ideal.size) :=
        add_le_add hpos hideal
    _ = c.size * c'.size := by simp only [size]; ring

theorem DegreeLE.mul {c c' : Certificate A} {k k' : ℕ} (h : c.DegreeLE k) (h' : c'.DegreeLE k') :
    (c.mul c').DegreeLE (k + k') := by
  classical
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
    have h₁ := h.1 u hu
    have h₂ := h'.1 u' hu'
    have hs := sum_add_sum_eq_two_nsmul_sum_add_sum (fun p ↦ p.totalDegree) u.1 u'.1
    rw [smul_eq_mul] at hs
    have hd : ((∏ p ∈ u.1 ∩ u'.1, p) ^ 2).totalDegree ≤ 2 * ∑ p ∈ u.1 ∩ u'.1, p.totalDegree :=
      (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (totalDegree_finsetProd _ _))
    have hm := totalDegree_mul (u.2 * u'.2) ((∏ p ∈ u.1 ∩ u'.1, p) ^ 2)
    have hm' := totalDegree_mul u.2 u'.2
    dsimp only
    convert_to (u.2 * u'.2 * (∏ p ∈ u.1 ∩ u'.1, p) ^ 2).totalDegree +
      ∑ p ∈ symmDiff u.1 u'.1, p.totalDegree ≤ k + k'
    omega
  · refine IdealCertificate.DegreeLE.add ((h.2.mulLeft _).mono ?_) ((h'.2.mulLeft _).mono ?_)
    · have := totalDegree_value_le h'
      omega
    · have := totalDegree_posValue_le h
      omega

theorem WidthLE.mul {c c' : Certificate A} {q q' : ℕ} (h : c.WidthLE q) (h' : c'.WidthLE q') :
    (c.mul c').WidthLE (q + q') := by
  classical
  intro t ht
  rcases List.mem_flatMap.1 ht with ⟨u, hu, ht⟩
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ht
  exact (card_le_card Finset.symmDiff_subset_union).trans
    ((card_union_le _ _).trans (add_le_add (h u hu) (h' u' hu')))

end Certificate

namespace DerivesEq

variable {A : System σ} {k d e : ℕ} {Z L c : ℝ}

theorem apply {B : System τ} {b : MvPolynomial τ ℝ} (h : DerivesEq B k Z b)
    (φ : τ → MvPolynomial σ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L)
    (hc : 0 ≤ c)
    (hEq : ∀ b ∈ B.eq,
      DerivesEq A ((aeval φ b).totalDegree + d) (c * coeffNorm1 (aeval φ b)) (aeval φ b)) :
    DerivesEq A (k * e + d) (c * (L ^ k * Z)) (aeval φ b) := by
  obtain ⟨cert, rfl, hdeg, hsize⟩ := h
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  
  have hterm : ∀ t ∈ cert.terms, DerivesEq A (k * e + d)
      (c * L ^ k * (coeffNorm1 t.2 * coeffNorm1 t.1)) (aeval φ (t.2 * t.1)) := by
    intro t ht
    have hdt := hdeg t ht
    rw [map_mul]
    refine ((hEq t.1 (cert.mem_eq t ht)).mul_left (aeval φ t.2)).mono ?_ ?_
    · have h₁ := totalDegree_aeval_le φ hφ t.2
      have h₂ := totalDegree_aeval_le φ hφ t.1
      have h₃ : (t.2.totalDegree + t.1.totalDegree) * e ≤ k * e := Nat.mul_le_mul_right e hdt
      rw [add_mul] at h₃
      omega
    · calc coeffNorm1 (aeval φ t.2) * (c * coeffNorm1 (aeval φ t.1))
          ≤ (coeffNorm1 t.2 * L ^ t.2.totalDegree) *
              (c * (coeffNorm1 t.1 * L ^ t.1.totalDegree)) := by
            gcongr <;> exact coeffNorm1_aeval_le φ hL hφn _
        _ = c * L ^ (t.2.totalDegree + t.1.totalDegree) * (coeffNorm1 t.2 * coeffNorm1 t.1) := by
            ring
        _ ≤ c * L ^ k * (coeffNorm1 t.2 * coeffNorm1 t.1) := by gcongr
  
  have hsum := list_sum cert.terms hterm
  rw [List.sum_map_mul_left] at hsum
  refine (hsum.mono_size ?_).congr ?_
  · rw [mul_assoc]
    gcongr
    exact hsize
  · rw [IdealCertificate.value, map_list_sum, List.map_map]
    rfl

theorem subst {b : MvPolynomial σ ℝ} (h : DerivesEq A k Z b) (φ : σ → MvPolynomial τ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L) :
    DerivesEq (A.map φ) (k * e) (L ^ k * Z) (aeval φ b) := by
  have := h.apply φ hφ hL hφn (c := 1) (d := 0) zero_le_one fun b hb ↦ by
    simpa using of_mem (A := A.map φ) (k := (aeval φ b).totalDegree)
      (Set.mem_image_of_mem _ hb) le_rfl
  simpa using this

theorem trans {B : System σ} {b : MvPolynomial σ ℝ} (hc : 0 ≤ c)
    (hEq : ∀ h ∈ B.eq, DerivesEq A (h.totalDegree + d) (c * coeffNorm1 h) h)
    (h : DerivesEq B k Z b) : DerivesEq A (k + d) (c * Z) b := by
  have := h.apply (A := A) (d := d) X (e := 1) (L := 1) (fun j ↦ by simp) le_rfl
    (fun j ↦ by simp [coeffNorm1_X]) hc
    (fun b hb ↦ by simp only [aeval_X_left_apply]; exact hEq b hb)
  simpa [aeval_X_left_apply] using this

private theorem prod_X_sub_C_eval (p : σ → ℝ) (hp : ∀ i, |p i| ≤ 1) (s : Multiset σ) :
    DerivesEq (System.eqs (Set.range fun i ↦ X i - C (p i))) (Multiset.card s)
        (2 * Multiset.card s) ((s.map X).prod - C (eval p (s.map X).prod)) ∧
      ((s.map X).prod : MvPolynomial σ ℝ).totalDegree ≤ Multiset.card s ∧
      coeffNorm1 ((s.map X).prod : MvPolynomial σ ℝ) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simpa using DerivesEq.zero _ 0 le_rfl
  | cons i s ih =>
    obtain ⟨h, hd, hn⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hmem : X i - C (p i) ∈ (System.eqs (Set.range fun i ↦ X i - C (p i))).eq := ⟨i, rfl⟩
    have hXd : (X i - C (p i) : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_C (p i)).le).trans (by simp)
    have hXn : coeffNorm1 (X i - C (p i) : MvPolynomial σ ℝ) ≤ 2 :=
      (coeffNorm1_sub_le_of_le (coeffNorm1_X i).le (coeffNorm1_C (p i)).le).trans
        (by linarith [hp i])
    refine ⟨?_, (totalDegree_mul_le_of_le (totalDegree_X i).le hd).trans (by omega), ?_⟩
    · have h1 := DerivesEq.ideal hmem ((s.map X).prod) (k := Multiset.card s + 1) (by omega)
      have h2 := (h.C_mul (p i)).mono_degree (Nat.le_succ _)
      refine ((h1.add h2).mono_size ?_).congr ?_
      · have h3 := mul_le_mul hn hXn (coeffNorm1_nonneg _) zero_le_one
        have h4 := mul_le_mul_of_nonneg_right (hp i)
          (by positivity : (0 : ℝ) ≤ 2 * ↑(Multiset.card s))
        push_cast
        linarith
      · rw [map_mul, eval_X, C_mul]
        ring
    · rw [coeffNorm1_X_mul]
      exact hn

theorem sub_C_eval (p : σ → ℝ) (hp : ∀ i, |p i| ≤ 1) (T : MvPolynomial σ ℝ) :
    DerivesEq (System.eqs (Set.range fun i ↦ X i - C (p i))) T.totalDegree
      (2 * T.totalDegree * coeffNorm1 T) (T - C (eval p T)) := by
  classical
  have hmon : ∀ m : σ →₀ ℕ, (monomial m 1 : MvPolynomial σ ℝ) = (m.toMultiset.map X).prod := by
    intro m
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index
      (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), monomial_eq, C_1, one_mul]
  have hterm : ∀ m ∈ T.support, DerivesEq (System.eqs (Set.range fun i ↦ X i - C (p i)))
      T.totalDegree (|T.coeff m| * (2 * T.totalDegree))
      (C (T.coeff m) * (monomial m 1 - C (eval p (monomial m 1)))) := by
    intro m hm
    have hdeg : Multiset.card m.toMultiset ≤ T.totalDegree := by
      rw [Finsupp.card_toMultiset]
      exact le_totalDegree hm
    rw [hmon]
    exact ((prod_X_sub_C_eval p hp _).1.mono hdeg (by gcongr)).C_mul _
  refine ((DerivesEq.sum T.support hterm).mono_size ?_).congr ?_
  · rw [← sum_mul, coeffNorm1]
    exact (mul_comm _ _).le
  · have hT : eval p T = ∑ m ∈ T.support, T.coeff m * eval p (monomial m 1) := by
      conv_lhs => rw [T.as_sum, map_sum]
      simp only [eval_monomial, one_mul]
    simp_rw [mul_sub, sum_sub_distrib, C_mul_monomial, mul_one, ← C_mul, ← map_sum, ← hT]
    rw [← T.as_sum]

end DerivesEq

namespace Derives

variable {A B : System σ} {k k₁ k₂ q q₁ q₂ q' d e : ℕ} {Z Z₁ Z₂ L c : ℝ}
  {g g₁ g₂ : MvPolynomial σ ℝ}

theorem mul (h₁ : Derives A k₁ q₁ Z₁ g₁) (h₂ : Derives A k₂ q₂ Z₂ g₂) :
    Derives A (k₁ + k₂) (q₁ + q₂) (Z₁ * Z₂) (g₁ * g₂) := by
  obtain ⟨c₁, rfl, hd₁, hw₁, hs₁⟩ := h₁
  obtain ⟨c₂, rfl, hd₂, hw₂, hs₂⟩ := h₂
  exact ⟨c₁.mul c₂, Certificate.value_mul c₁ c₂, hd₁.mul hd₂, hw₁.mul hw₂,
    (Certificate.size_mul_le c₁ c₂).trans (mul_le_mul hs₁ hs₂ c₂.size_nonneg
      (c₁.size_nonneg.trans hs₁))⟩

theorem prod {ι : Type*} (T : Finset ι) {b : ι → MvPolynomial σ ℝ} {k : ι → ℕ} {Z : ι → ℝ}
    (h : ∀ j ∈ T, Derives A (k j) q (Z j) (b j)) :
    Derives A (∑ j ∈ T, k j) (T.card * q) (∏ j ∈ T, Z j) (∏ j ∈ T, b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using one A
  | insert a T ha ih =>
    rw [sum_insert ha, prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.succ_mul,
      add_comm (T.card * q)]
    exact (h a (mem_insert_self a T)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem mul_prod {S : Finset (MvPolynomial σ ℝ)} (hS : (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq)
    {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (hk : s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ k)
    (hq : S.card ≤ q) :
    Derives A k q (coeffNorm1 s * ∏ p ∈ S, coeffNorm1 p) (s * ∏ p ∈ S, p) := by
  have h := (prod S (q := 1) (b := fun p ↦ p) (k := fun p ↦ p.totalDegree)
    (Z := coeffNorm1) fun p hp ↦ of_mem (hS hp) le_rfl le_rfl).mul_left hs
  exact (h.mono_degree hk).mono_width (by simpa using hq)

theorem pow (h : Derives A k q Z g) (n : ℕ) :
    Derives A (n * k) (n % 2 * q) (Z ^ n) (g ^ n) := by
  have h₁ := (prod (range (n % 2)) (b := fun _ ↦ g) (k := fun _ ↦ k) (Z := fun _ ↦ Z)
    fun _ _ ↦ h).mul_left (IsSumSq.sq (g ^ (n / 2)))
  simp only [sum_const, card_range, smul_eq_mul, prod_const] at h₁
  have e : g ^ n = (g ^ (n / 2)) ^ 2 * g ^ (n % 2) := by
    rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
  refine (h₁.mono ?_ ?_).congr e.symm
  · have := totalDegree_pow_le_of_le 2 (totalDegree_pow_le_of_le (n / 2) h.totalDegree_le)
    have h2 : 2 * (n / 2 * k) + n % 2 * k = n * k := by
      rw [← mul_assoc, ← add_mul, Nat.div_add_mod]
    omega
  · have eZ : Z ^ n = (Z ^ (n / 2)) ^ 2 * Z ^ (n % 2) := by
      rw [← pow_mul, ← pow_add, mul_comm, Nat.div_add_mod]
    rw [eZ]
    exact mul_le_mul_of_nonneg_right
      (coeffNorm1_pow_le_of_le (coeffNorm1_pow_le_of_le h.coeffNorm1_le _) 2)
      (pow_nonneg h.size_nonneg _)

theorem apply {B : System τ} {g : MvPolynomial τ ℝ} (h : Derives B k q Z g)
    (φ : τ → MvPolynomial σ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L)
    (hc : 1 ≤ c)
    (hB : ∀ b ∈ B.ineq, Derives A ((aeval φ b).totalDegree + d) q' (c * coeffNorm1 (aeval φ b))
      (aeval φ b))
    (hEq : ∀ b ∈ B.eq,
      DerivesEq A ((aeval φ b).totalDegree + d) (c * coeffNorm1 (aeval φ b)) (aeval φ b)) :
    Derives A (k * e + max q 1 * d) (q * q') (c ^ max q 1 * (L ^ k * Z)) (aeval φ g) := by
  classical
  obtain ⟨cert, rfl, hdeg, hwid, hsize⟩ := h
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hq1 : q ≤ max q 1 := le_max_left q 1
  set K : ℝ := c ^ max q 1 * L ^ k with hK
  
  have hn : ∀ p : MvPolynomial τ ℝ, coeffNorm1 (aeval φ p) ≤ coeffNorm1 p * L ^ p.totalDegree :=
    fun p ↦ coeffNorm1_aeval_le φ hL hφn p
  have hdg : ∀ p : MvPolynomial τ ℝ, (aeval φ p).totalDegree ≤ p.totalDegree * e :=
    fun p ↦ totalDegree_aeval_le φ hφ p
  
  have hpos : ∀ t ∈ cert.pos, Derives A (k * e + max q 1 * d) (q * q')
      (K * (coeffNorm1 t.2 * ∏ b ∈ t.1, coeffNorm1 b)) (aeval φ (t.2 * ∏ b ∈ t.1, b)) := by
    intro t ht
    have hS := cert.subset_ineq t ht
    have hcard : t.1.card ≤ q := hwid t ht
    have hdt := hdeg.1 t ht
    have hP := prod t.1 (b := fun b ↦ aeval φ b) (k := fun b ↦ (aeval φ b).totalDegree + d)
      (Z := fun b ↦ c * coeffNorm1 (aeval φ b)) fun b hb ↦ hB b (hS hb)
    have hM := hP.mul_left ((cert.isSumSq_pos t ht).map (aeval φ))
    rw [map_mul, map_prod]
    refine (hM.mono ?_ ?_).mono_width (Nat.mul_le_mul_right q' hcard)
    · 
      have h₁ : ∑ b ∈ t.1, ((aeval φ b).totalDegree + d) ≤ (∑ b ∈ t.1, b.totalDegree) * e +
          t.1.card * d := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_mul]
        exact Nat.add_le_add (sum_le_sum fun b _ ↦ hdg b) le_rfl
      have h₂ := hdg t.2
      have h₃ : (t.2.totalDegree + ∑ b ∈ t.1, b.totalDegree) * e ≤ k * e :=
        Nat.mul_le_mul_right e hdt
      have h₄ : t.1.card * d ≤ max q 1 * d := Nat.mul_le_mul_right d (hcard.trans hq1)
      rw [add_mul] at h₃
      omega
    · 
      have h₁ : ∏ b ∈ t.1, (c * coeffNorm1 (aeval φ b)) ≤
          c ^ t.1.card * ((∏ b ∈ t.1, coeffNorm1 b) * L ^ (∑ b ∈ t.1, b.totalDegree)) := by
        rw [prod_mul_distrib, prod_const, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        gcongr with b
        exact hn b
      calc coeffNorm1 (aeval φ t.2) * ∏ b ∈ t.1, (c * coeffNorm1 (aeval φ b))
          ≤ (coeffNorm1 t.2 * L ^ t.2.totalDegree) *
              (c ^ t.1.card * ((∏ b ∈ t.1, coeffNorm1 b) * L ^ (∑ b ∈ t.1, b.totalDegree))) := by
            gcongr
            exact hn t.2
        _ = c ^ t.1.card * L ^ (t.2.totalDegree + ∑ b ∈ t.1, b.totalDegree) *
              (coeffNorm1 t.2 * ∏ b ∈ t.1, coeffNorm1 b) := by ring
        _ ≤ c ^ max q 1 * L ^ k * (coeffNorm1 t.2 * ∏ b ∈ t.1, coeffNorm1 b) := by
            gcongr
            exact hcard.trans hq1
  
  have hideal : Derives A (k * e + max q 1 * d) (q * q') (K * cert.ideal.size)
      (aeval φ cert.ideal.value) := by
    refine (DerivesEq.apply ⟨cert.ideal, rfl, hdeg.2, le_rfl⟩ φ hφ hL hφn hc0 hEq).derives.mono
      ?_ ?_
    · have : d ≤ max q 1 * d := Nat.le_mul_of_pos_left d (lt_max_of_lt_right Nat.one_pos)
      omega
    · rw [hK, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc (lt_max_of_lt_right Nat.one_pos).ne')
        (mul_nonneg (pow_nonneg hL0 _) cert.ideal.size_nonneg)
  
  have hsum := (list_sum cert.pos hpos).add hideal
  rw [List.sum_map_mul_left, ← mul_add] at hsum
  refine (hsum.mono_size ?_).congr ?_
  · rw [hK, mul_assoc]
    gcongr
    exact hsize
  · rw [Certificate.value, Certificate.posValue, map_add, map_list_sum, List.map_map]
    rfl

theorem subst (h : Derives A k q Z g) (φ : σ → MvPolynomial τ ℝ)
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hL : 1 ≤ L) (hφn : ∀ j, coeffNorm1 (φ j) ≤ L) :
    Derives (A.map φ) (k * e) q (L ^ k * Z) (aeval φ g) := by
  have := h.apply φ hφ hL hφn (c := 1) (d := 0) (q' := 1) le_rfl
    (fun b hb ↦ by
      simpa using of_mem (A := A.map φ) (k := (aeval φ b).totalDegree) (q := 1)
        (Set.mem_image_of_mem _ hb) le_rfl)
    (fun b hb ↦ by
      simpa using DerivesEq.of_mem (A := A.map φ) (k := (aeval φ b).totalDegree)
        (Set.mem_image_of_mem _ hb) le_rfl)
  simpa using this

theorem trans (hc : 1 ≤ c)
    (hB : ∀ b ∈ B.ineq, Derives A (b.totalDegree + d) q' (c * coeffNorm1 b) b)
    (hEq : ∀ b ∈ B.eq, DerivesEq A (b.totalDegree + d) (c * coeffNorm1 b) b)
    (h : Derives B k q Z g) : Derives A (k + max q 1 * d) (q * q') (c ^ max q 1 * Z) g := by
  have := h.apply (A := A) (d := d) (q' := q') X (e := 1) (L := 1) (fun j ↦ by simp) le_rfl
    (fun j ↦ by simp [coeffNorm1_X]) hc
    (fun b hb ↦ by simp only [aeval_X_left_apply]; exact hB b hb)
    (fun b hb ↦ by simp only [aeval_X_left_apply]; exact hEq b hb)
  simpa [aeval_X_left_apply] using this

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Basic -/



end
section
/- OneWay.FourierParams -/


namespace OneWay.FourierParams

theorem bounds (s : ℕ) (hs : 2 ≤ s) :
    let t : ℝ := 1/(4*s)
    0 < t ∧ (1/2:ℝ)^2*(1+t)^(2*s-2) ≤ 1 ∧
      (2*(s:ℝ)-1)*t^2 ≤ 1 ∧ (1/2:ℝ)*(1+t⁻¹)*t ≤ 1 := by
  have h : 2 ≤ (s:ℝ) := by exact_mod_cast hs
  let t : ℝ := 1/(4*s)
  have ht : 0 < t := by unfold t; positivity
  have he : (s:ℝ)*t = 1/4 := by unfold t; field_simp
  have small : t ≤ 1 := by nlinarith
  have hN : (↑(2*s-2):ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast Nat.sub_le (2*s) 2
  have hg := Counting.growth t ht.le (2*s-2) (by nlinarith)
  refine ⟨ht,?_,?_,?_⟩
  · change (1/2:ℝ)^2*(1+t)^(2*s-2) ≤ 1
    linarith
  · change (2*(s:ℝ)-1)*t^2 ≤ 1
    nlinarith [congrArg (fun a : ℝ => a*t) he]
  · change (1/2:ℝ)*(1+t⁻¹)*t ≤ 1
    nlinarith [inv_mul_cancel₀ ht.ne']

end OneWay.FourierParams

end
section
/- SumOfSquares.Toolkit.Hypercube.Cube -/


namespace SoS

namespace Cube

open Finset MvPolynomial

variable {ι : Type*}

def sgn (b : Bool) : ℝ := if b then -1 else 1

def chi (S : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ S, sgn (x i)

noncomputable def fourierCoeff [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (S : Finset ι) :
    ℝ :=
  (∑ x, g x * chi S x) / 2 ^ Fintype.card ι

noncomputable def coeff [Fintype ι] [DecidableEq ι] (S : Finset ι) : MvPolynomial (ι → Bool) ℝ :=
  C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, C (chi S x) * X x

theorem totalDegree_X_sq_sub_one_le (x : ι → Bool) :
    (X x ^ 2 - 1 : MvPolynomial (ι → Bool) ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X_pow _ _).le (by simp))

theorem coeffNorm1_X_sq_sub_one_le (x : ι → Bool) :
    coeffNorm1 (X x ^ 2 - 1 : MvPolynomial (ι → Bool) ℝ) ≤ 2 :=
  (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow x 2).le coeffNorm1_one.le).trans_eq one_add_one_eq_two

noncomputable def ternarySystem : System (ι → Bool) :=
  System.eqs (Set.range fun x ↦ X x ^ 3 - X x)

@[simp] theorem ineq_ternarySystem : (ternarySystem : System (ι → Bool)).ineq = ∅ := rfl

@[simp] theorem mem_ternarySystem {f : MvPolynomial (ι → Bool) ℝ} :
    f ∈ (ternarySystem : System (ι → Bool)).eq ↔ ∃ x, X x ^ 3 - X x = f := Iff.rfl

theorem X_pow_three_sub_X_mem_ternarySystem (x : ι → Bool) :
    (X x ^ 3 - X x) ∈ (ternarySystem : System (ι → Bool)).eq :=
  ⟨x, rfl⟩

def equivFinset [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun x := univ.filter fun i ↦ x i = true
  invFun U i := decide (i ∈ U)
  left_inv x := by
    funext i
    simp
  right_inv U := by
    ext i
    simp

theorem sum_powerset_univ [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (F : Finset ι → M) :
    ∑ U ∈ (univ : Finset ι).powerset, F U = ∑ x : ι → Bool, F (equivFinset x) := by
  rw [powerset_univ]
  exact (Equiv.sum_comp equivFinset F).symm

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

theorem chi_empty (x : ι → Bool) : chi ∅ x = 1 := by
  simp [chi]

theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

theorem chi_eq_prod_univ [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ j, if j ∈ S then sgn (x j) else 1 := by
  simp [chi]

theorem chi_sq (S : Finset ι) (x : ι → Bool) : chi S x ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  simp [sgn_sq]

theorem abs_chi (S : Finset ι) (x : ι → Bool) : |chi S x| = 1 := by
  rw [chi, abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ by cases x i <;> simp [sgn]

theorem chi_eq_neg_one_pow (S : Finset ι) (x : ι → Bool) :
    chi S x = (-1) ^ (S.filter fun i ↦ x i = true).card := by
  rw [chi, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [sgn]

theorem neg_one_pow_card_inter_equivFinset [Fintype ι] [DecidableEq ι] {σ : Type*}
    (S : Finset ι) (x : ι → Bool) :
    (-1 : MvPolynomial σ ℝ) ^ (S ∩ equivFinset x).card = C (chi S x) := by
  rw [chi_eq_neg_one_pow, map_pow, map_neg, map_one]
  congr 2
  ext i
  simp [equivFinset]

theorem chi_mul_chi [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have h : ∀ U ⊆ S ∪ T, chi U x = ∏ j ∈ S ∪ T, if j ∈ U then sgn (x j) else 1 := fun U hU ↦ by
    rw [chi, Finset.prod_ite_mem, Finset.inter_eq_right.2 hU]
  rw [h S Finset.subset_union_left, h T Finset.subset_union_right,
    h _ (symmDiff_le_sup (a := S) (b := T)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h2 : sgn (x j) * sgn (x j) = 1 := by rw [← sq]; exact sgn_sq _
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT, Finset.mem_symmDiff, h2]

theorem chi_compl [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    chi (univ \ S) x = chi univ x * chi S x := by
  rw [chi_mul_chi]
  congr 1
  ext i
  simp [Finset.mem_symmDiff]

theorem chi_not (S : Finset ι) (x : ι → Bool) :
    chi S (fun i ↦ !x i) = (-1) ^ S.card * chi S x := by
  simp only [chi, sgn_not, Finset.prod_neg]

theorem sum_chi [Fintype ι] [DecidableEq ι] (U : Finset ι) :
    ∑ x : ι → Bool, chi U x = if U = ∅ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_eq_prod_univ]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ if j ∈ U then sgn b else 1)]
  have h : ∀ j, ∑ b : Bool, (if j ∈ U then sgn b else 1) = if j ∈ U then (0 : ℝ) else 2 := by
    intro j
    split_ifs <;> simp [sgn]
  simp_rw [h]
  split_ifs with hU
  · subst hU
    simp
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hU
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem sum_chi_mul_chi [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    ∑ x, chi S x * chi T x = if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_mul_chi]
  rw [sum_chi]
  have h : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  simp only [h]

theorem sum_chi_mul_chi_pts [Fintype ι] (x y : ι → Bool) :
    ∑ S, chi S x * chi S y = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ S : Finset ι, chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    intro S
    simp [chi, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [show (∑ S : Finset ι, ∏ i ∈ S, (sgn (x i) * sgn (y i))) =
      ∏ i, (1 + sgn (x i) * sgn (y i)) by rw [Finset.prod_one_add, Finset.powerset_univ]]
  have h2 : ∀ i, 1 + sgn (x i) * sgn (y i) = if x i = y i then 2 else 0 := by
    intro i
    cases x i <;> cases y i <;> simp [sgn] <;> norm_num
  simp_rw [h2]
  split_ifs with hxy
  · subst hxy
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem sum_mul_chi [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (S : Finset ι) :
    ∑ x, g x * chi S x = 2 ^ Fintype.card ι * fourierCoeff g S := by
  unfold fourierCoeff
  field_simp

theorem sum_fourierCoeff_mul_chi [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : ∑ S, fourierCoeff g S * chi S x = g x := by
  have h2m : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  apply mul_left_cancel₀ h2m
  calc 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S * chi S x =
        ∑ S, (∑ y, g y * chi S y) * chi S x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [sum_mul_chi]
        ring
    _ = ∑ y, g y * ∑ S, chi S y * chi S x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
        ring
    _ = 2 ^ Fintype.card ι * g x := by
        simp_rw [sum_chi_mul_chi_pts]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

theorem sum_mul_eq_sum_fourierCoeff [Fintype ι] [DecidableEq ι] (g h : (ι → Bool) → ℝ) :
    ∑ x, g x * h x = 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S * fourierCoeff h S := by
  calc ∑ x, g x * h x = ∑ x, g x * ∑ S, fourierCoeff h S * chi S x := by
        simp_rw [sum_fourierCoeff_mul_chi]
    _ = ∑ S, fourierCoeff h S * ∑ x, g x * chi S x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        ring
    _ = 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S * fourierCoeff h S := by
        simp_rw [sum_mul_chi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        ring

theorem sum_sq_eq_sum_fourierCoeff [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) :
    ∑ x, g x ^ 2 = 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S ^ 2 := by
  simp_rw [sq]
  exact sum_mul_eq_sum_fourierCoeff g g

section TruthTables

variable [Fintype ι] [DecidableEq ι]

theorem eval_coeff (g : (ι → Bool) → ℝ) (S : Finset ι) : eval g (coeff S) = fourierCoeff g S := by
  simp only [coeff, fourierCoeff, map_mul, map_sum, eval_C, eval_X]
  rw [div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

theorem totalDegree_coeff_le (S : Finset ι) : (coeff S).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X x).le)

theorem coeffNorm1_coeff_le (S : Finset ι) : coeffNorm1 (coeff S) ≤ 1 := by
  rw [coeff, coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun x _ ↦ ?_)
    (by positivity)).trans_eq ?_
  · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_chi]
  · simp

theorem sum_C_chi_mul_X (S : Finset ι) :
    (∑ x : ι → Bool, C (chi S x) * X x : MvPolynomial (ι → Bool) ℝ) =
      C (2 ^ Fintype.card ι) * coeff S := by
  rw [coeff, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (by positivity), C_1, one_mul]

theorem sum_X_eq_coeff_empty :
    (∑ x : ι → Bool, X x : MvPolynomial (ι → Bool) ℝ) = C (2 ^ Fintype.card ι) * coeff ∅ := by
  rw [← sum_C_chi_mul_X]
  simp [chi_empty]

theorem sum_X_sq_eq :
    (∑ x : ι → Bool, X x ^ 2 : MvPolynomial (ι → Bool) ℝ) =
      C (2 ^ Fintype.card ι) * ∑ S, coeff S ^ 2 := by
  apply MvPolynomial.funext
  intro g
  simp only [map_sum, map_pow, eval_X, map_mul, eval_C, eval_coeff]
  exact sum_sq_eq_sum_fourierCoeff g

theorem sum_coeff_sq :
    (∑ S : Finset ι, coeff S ^ 2 : MvPolynomial (ι → Bool) ℝ) =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, X x ^ 2 := by
  rw [sum_X_sq_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]

theorem X_eq_sum_coeff (x : ι → Bool) :
    (X x : MvPolynomial (ι → Bool) ℝ) = ∑ S, coeff S * C (chi S x) := by
  apply MvPolynomial.funext
  intro g
  simp only [map_sum, map_mul, eval_X, eval_C, eval_coeff]
  exact (sum_fourierCoeff_mul_chi g x).symm

variable {σ : Type*} (e : (ι → Bool) → σ)

theorem totalDegree_rename_coeff_le (S : Finset ι) : (rename e (coeff S)).totalDegree ≤ 1 :=
  (totalDegree_rename_le _ _).trans (totalDegree_coeff_le S)

theorem coeffNorm1_rename_coeff_le (S : Finset ι) : coeffNorm1 (rename e (coeff S)) ≤ 1 :=
  (coeffNorm1_rename_le _ _).trans (coeffNorm1_coeff_le S)

theorem rename_coeff_empty :
    rename e (coeff (∅ : Finset ι)) = C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X (e x) := by
  simp [coeff, chi_empty, map_sum, map_mul, rename_X]

theorem X_eq_sum_rename_coeff (x : ι → Bool) :
    (X (e x) : MvPolynomial σ ℝ) = ∑ S, C (chi S x) * rename e (coeff S) := by
  have h := congrArg (rename e) (X_eq_sum_coeff (ι := ι) x)
  simp only [rename_X, map_sum, map_mul, rename_C] at h
  rw [h]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

end TruthTables

end Cube

end SoS

end
section
/- SumOfSquares.Toolkit.Inequalities.Newton -/


namespace SoS

open MvPolynomial Finset

namespace Newton

private theorem sum_choose_div_choose {r m : ℕ} (h : r ≤ m) :
    ∑ j ∈ range (r + 1), (r.choose j : ℝ) / m.choose j = (m + 1) / (m + 1 - r) := by
  induction r generalizing m with
  | zero =>
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp [this]
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hterm : ∀ j ∈ range (r + 1), ((r + 1).choose (j + 1) : ℝ) / (m + 1).choose (j + 1) =
        (r + 1) / (m + 1) * ((r.choose j : ℝ) / m.choose j) := fun j hj ↦ by
      have hj : j ≤ m := by rw [mem_range] at hj; omega
      have hm : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
      have h₁ : ((r + 1).choose (j + 1) : ℝ) = (r + 1) * r.choose j / (j + 1) := by
        rw [eq_div_iff (by positivity)]
        exact_mod_cast (Nat.add_one_mul_choose_eq r j).symm
      have h₂ : ((m + 1).choose (j + 1) : ℝ) = (m + 1) * m.choose j / (j + 1) := by
        rw [eq_div_iff (by positivity)]
        exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
      rw [h₁, h₂]
      field_simp
    rw [sum_range_succ', sum_congr rfl hterm, ← mul_sum, ih (by omega)]
    have hr : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
    have h₁ : (m : ℝ) + 1 - r ≠ 0 := by linarith
    have h₂ : (m : ℝ) + 1 + 1 - (r + 1) ≠ 0 := by linarith
    push_cast
    simp only [Nat.choose_zero_right, Nat.cast_one, div_one]
    field_simp
    ring

private theorem sum_range_choose_div_choose {r m N : ℕ} (h : r ≤ m) (hN : r < N) :
    ∑ j ∈ range N, (r.choose j : ℝ) / m.choose j = (m + 1) / (m + 1 - r) := by
  rw [← sum_choose_div_choose h]
  refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj ↦ ?_).symm
  rw [mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]

variable {ι : Type*} [Fintype ι]

private noncomputable def gram (k : ℕ) (K : Finset ι → Finset ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ S ∈ powersetCard k univ, ∑ T ∈ powersetCard k univ,
    C (K S T) * ((∏ i ∈ S, X i) * ∏ i ∈ T, X i)

private theorem gram_congr {k : ℕ} {K K' : Finset ι → Finset ι → ℝ}
    (h : ∀ S ∈ powersetCard k univ, ∀ T ∈ powersetCard k univ, K S T = K' S T) :
    gram k K = gram k K' :=
  sum_congr rfl fun S hS ↦ sum_congr rfl fun T hT ↦ by rw [h S hS T hT]

private theorem sum_gram {α : Type*} (s : Finset α) (k : ℕ) (K : α → Finset ι → Finset ι → ℝ) :
    ∑ a ∈ s, gram k (K a) = gram k fun S T ↦ ∑ a ∈ s, K a S T := by
  unfold gram
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [map_sum, sum_mul]

private theorem C_mul_gram (c : ℝ) (k : ℕ) (K : Finset ι → Finset ι → ℝ) :
    C c * gram k K = gram k fun S T ↦ c * K S T := by
  simp only [gram, mul_sum, map_mul, mul_assoc]

private theorem gram_sub (k : ℕ) (K K' : Finset ι → Finset ι → ℝ) :
    gram k K - gram k K' = gram k fun S T ↦ K S T - K' S T := by
  simp only [gram, ← sum_sub_distrib, map_sub, sub_mul]

private theorem sq_sum_C_mul (k : ℕ) (w : Finset ι → ℝ) :
    (∑ S ∈ powersetCard k univ, C (w S) * ∏ i ∈ S, X i) ^ 2 = gram k fun S T ↦ w S * w T := by
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  rw [map_mul]
  ring

private theorem sq_C_mul_esymm (a : ℝ) (k : ℕ) :
    (C a * esymm ι ℝ k) ^ 2 = gram k fun _ _ ↦ a * a := by
  rw [esymm, mul_sum]
  exact sq_sum_C_mul k fun _ ↦ a

private theorem sum_move [DecidableEq ι] {M : Type*} [AddCommMonoid M] (m l : ℕ)
    (Φ : Finset ι → Finset ι → M) :
    ∑ U ∈ powersetCard m univ, ∑ V ∈ powersetCard (l + 1) univ, ∑ _v ∈ V \ U, Φ U V =
      ∑ S ∈ powersetCard (m + 1) univ, ∑ T ∈ powersetCard l univ, ∑ v ∈ S \ T,
        Φ (S.erase v) (insert v T) := by
  rw [← sum_product', ← sum_product', sum_sigma', sum_sigma']
  refine sum_nbij' (fun y ↦ ⟨(insert y.2 y.1.1, y.1.2.erase y.2), y.2⟩)
    (fun y ↦ ⟨(y.1.1.erase y.2, insert y.2 y.1.2), y.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨U, V⟩, v⟩ h
    simp only [mem_sigma, mem_product, mem_powersetCard, subset_univ, true_and, mem_sdiff] at h ⊢
    obtain ⟨⟨hU, hV⟩, hvV, hvU⟩ := h
  · rw [card_insert_of_notMem hvU, card_erase_of_mem hvV, hU, hV]
    exact ⟨⟨rfl, rfl⟩, mem_insert_self v U, notMem_erase v V⟩
  · rw [card_insert_of_notMem hvU, card_erase_of_mem hvV, hU, hV]
    exact ⟨⟨rfl, rfl⟩, mem_insert_self v V, notMem_erase v U⟩
  · rw [erase_insert hvU, insert_erase hvV]
  · rw [erase_insert hvU, insert_erase hvV]
  · rw [erase_insert hvU, insert_erase hvV]

theorem esymm_mul_esymm [DecidableEq ι] {m l : ℕ} (hml : m ≤ l) :
    esymm ι ℝ m * esymm ι ℝ (l + 1) =
      ∑ S ∈ powersetCard (m + 1) univ, ∑ T ∈ powersetCard l univ,
        C (((m : ℝ) + 1 - #(S ∩ T)) / (l + 1 - #(S ∩ T))) * ((∏ i ∈ S, X i) * ∏ i ∈ T, X i) := by
  let Φ : Finset ι → Finset ι → MvPolynomial ι ℝ := fun U V ↦
    C (1 / ((l : ℝ) + 1 - #(U ∩ V))) * ((∏ i ∈ U, X i) * ∏ i ∈ V, X i)
  have h₁ : esymm ι ℝ m * esymm ι ℝ (l + 1) = ∑ U ∈ powersetCard m univ,
      ∑ V ∈ powersetCard (l + 1) univ, ∑ _v ∈ V \ U, Φ U V := by
    rw [esymm, esymm, sum_mul_sum]
    refine sum_congr rfl fun U hU ↦ sum_congr rfl fun V hV ↦ ?_
    rw [mem_powersetCard] at hU hV
    have hle : #(U ∩ V) ≤ m := (card_le_card inter_subset_left).trans hU.2.le
    have hle' : (#(U ∩ V) : ℝ) ≤ m := by exact_mod_cast hle
    have hml' : (m : ℝ) ≤ l := by exact_mod_cast hml
    have hc : (#(V \ U) : ℝ) = l + 1 - #(U ∩ V) := by
      rw [card_sdiff, hV.2, Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only [Φ]
    rw [sum_const_C_mul, hc, mul_one_div_cancel (by linarith), map_one, one_mul]
  have h₂ : ∀ S ∈ powersetCard (m + 1) univ, ∀ T ∈ powersetCard l univ, ∀ v ∈ S \ T,
      Φ (S.erase v) (insert v T) = Φ S T := fun S _ T _ v hv ↦ by
    rw [mem_sdiff] at hv
    have hST : S.erase v ∩ insert v T = S ∩ T := by
      rw [inter_insert_of_notMem (notMem_erase v S), erase_inter,
        erase_eq_of_notMem fun h ↦ hv.2 (mem_inter.1 h).2]
    simp only [Φ]
    rw [hST, prod_insert hv.2, ← prod_erase_mul S _ hv.1]
    ring
  rw [h₁, sum_move]
  refine sum_congr rfl fun S hS ↦ sum_congr rfl fun T hT ↦ ?_
  rw [sum_congr rfl (h₂ S hS T hT)]
  rw [mem_powersetCard] at hS hT
  have hle : #(S ∩ T) ≤ m + 1 := (card_le_card inter_subset_left).trans hS.2.le
  have hc : (#(S \ T) : ℝ) = m + 1 - #(S ∩ T) := by
    rw [card_sdiff, hS.2, inter_comm, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [Φ]
  rw [sum_const_C_mul, hc, mul_one_div]

private theorem esymm_mul_esymm_add_two [DecidableEq ι] (m : ℕ) :
    esymm ι ℝ m * esymm ι ℝ (m + 2) =
      gram (m + 1) fun S T ↦ ((m : ℝ) + 1 - #(S ∩ T)) / (m + 2 - #(S ∩ T)) := by
  rw [esymm_mul_esymm (l := m + 1) (Nat.le_succ m), gram]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  push_cast
  ring_nf

private theorem filter_subset_powersetCard [DecidableEq ι] (j : ℕ) (A : Finset ι) :
    {I ∈ powersetCard j (univ : Finset ι) | I ⊆ A} = powersetCard j A := by
  ext I
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto

private theorem sum_ite_subset [DecidableEq ι] (j : ℕ) (A : Finset ι) :
    ∑ I ∈ powersetCard j univ, (if I ⊆ A then (1 : ℝ) else 0) = (#A).choose j := by
  rw [sum_boole, filter_subset_powersetCard, card_powersetCard]

private noncomputable def weight [DecidableEq ι] (k j : ℕ) (I S : Finset ι) : ℝ :=
  (if I ⊆ S then 1 else 0) - (k.choose j : ℝ) / (Fintype.card ι).choose j

private theorem sum_weight_mul_weight [DecidableEq ι] {k j : ℕ} {S T : Finset ι}
    (hS : #S = k) (hT : #T = k) (hj : j ≤ Fintype.card ι) :
    ∑ I ∈ powersetCard j univ, weight k j I S * weight k j I T =
      (#(S ∩ T)).choose j - (k.choose j : ℝ) ^ 2 / (Fintype.card ι).choose j := by
  have h : ∀ I : Finset ι, (if I ⊆ S then (1 : ℝ) else 0) * (if I ⊆ T then 1 else 0) =
      if I ⊆ S ∩ T then 1 else 0 := fun I ↦ by
    by_cases hIS : I ⊆ S <;> by_cases hIT : I ⊆ T <;> simp [hIS, hIT, subset_inter_iff]
  have hn : ((Fintype.card ι).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  simp only [weight, sub_mul, mul_sub, sum_sub_distrib, h, ← sum_mul, ← mul_sum, sum_ite_subset,
    sum_const, card_powersetCard, card_univ, hS, hT, nsmul_eq_mul]
  field_simp
  ring

private theorem sum_sq_layer [DecidableEq ι] (k j : ℕ) :
    ∑ I ∈ powersetCard j (univ : Finset ι),
        (∑ S ∈ powersetCard k univ, C (weight k j I S) * ∏ i ∈ S, X i) ^ 2 =
      gram k fun S T ↦ ∑ I ∈ powersetCard j univ, weight k j I S * weight k j I T := by
  simp only [sq_sum_C_mul]
  exact sum_gram _ _ _

private noncomputable def lam (n m : ℕ) : ℝ :=
  ((n : ℝ) - m) / ((m + 1) * (n - m - 1) * (n.choose (m + 1) : ℝ) ^ 2)

private theorem lam_nonneg {n m : ℕ} (hm : m + 2 ≤ n) : 0 ≤ lam n m := by
  have : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  exact div_nonneg (by linarith) (mul_nonneg (mul_nonneg (by positivity) (by linarith))
    (sq_nonneg _))

private theorem newton_kernel {n m : ℕ} {t : ℝ} (hm : m + 2 ≤ n) (ht : t ≤ m + 1) :
    (n.choose (m + 1) : ℝ)⁻¹ * (n.choose (m + 1) : ℝ)⁻¹ -
        (n.choose m : ℝ)⁻¹ * (n.choose (m + 2) : ℝ)⁻¹ * ((m + 1 - t) / (m + 2 - t)) =
      lam n m * ((m + 1 + 1) / (m + 1 + 1 - t) - (n + 1) / (n + 1 - (m + 1))) := by
  have hn : (m : ℝ) + 2 ≤ n := by exact_mod_cast hm
  have hv : (n.choose (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h₁ : (n.choose m : ℝ) = n.choose (m + 1) * (m + 1) / (n - m) := by
    rw [eq_div_iff (by linarith)]
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n m)
    push_cast [Nat.cast_sub (by omega : m ≤ n)] at this
    exact this.symm
  have h₂ : (n.choose (m + 2) : ℝ) = n.choose (m + 1) * (n - m - 1) / (m + 2) := by
    rw [eq_div_iff (by positivity)]
    have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (m + 1))
    push_cast [Nat.cast_sub (by omega : m + 1 ≤ n)] at this
    linear_combination this
  have d₁ : (n : ℝ) - m ≠ 0 := by linarith
  have d₂ : (n : ℝ) - m - 1 ≠ 0 := by linarith
  have d₃ : (m : ℝ) + 2 - t ≠ 0 := by linarith
  rw [h₁, h₂, lam, show (m : ℝ) + 1 + 1 = m + 2 by ring, show (n : ℝ) + 1 - (m + 1) = n - m by ring]
  field_simp
  ring

omit [Fintype ι] in
private theorem C_mul_mul_C_mul (b c : ℝ) (p q : MvPolynomial ι ℝ) :
    C b * p * (C c * q) = C (b * c) * (p * q) := by
  rw [map_mul]
  ring

private theorem newton_eq [DecidableEq ι] {m : ℕ} (hm : m + 2 ≤ Fintype.card ι) :
    (C ((Fintype.card ι).choose (m + 1) : ℝ)⁻¹ * esymm ι ℝ (m + 1)) ^ 2 -
        C ((Fintype.card ι).choose m : ℝ)⁻¹ * esymm ι ℝ m *
          (C ((Fintype.card ι).choose (m + 2) : ℝ)⁻¹ * esymm ι ℝ (m + 2)) =
      ∑ j ∈ range (m + 2), C (lam (Fintype.card ι) m / (m + 1).choose j) *
        ∑ I ∈ powersetCard j univ,
          (∑ S ∈ powersetCard (m + 1) univ, C (weight (m + 1) j I S) * ∏ i ∈ S, X i) ^ 2 := by
  rw [sq_C_mul_esymm, C_mul_mul_C_mul, esymm_mul_esymm_add_two, C_mul_gram, gram_sub]
  simp only [sum_sq_layer, C_mul_gram]
  rw [sum_gram]
  refine gram_congr fun S hS T hT ↦ ?_
  rw [mem_powersetCard] at hS hT
  have hle : #(S ∩ T) ≤ m + 1 := (card_le_card inter_subset_left).trans hS.2.le
  have hj : ∀ j ∈ range (m + 2), lam (Fintype.card ι) m / (m + 1).choose j *
      ∑ I ∈ powersetCard j univ, weight (m + 1) j I S * weight (m + 1) j I T =
      lam (Fintype.card ι) m * ((#(S ∩ T)).choose j / (m + 1).choose j -
        (m + 1).choose j / (Fintype.card ι).choose j) := fun j hj ↦ by
    rw [mem_range] at hj
    rw [sum_weight_mul_weight hS.2 hT.2 (by omega)]
    have h₁ : ((m + 1).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h₂ : ((Fintype.card ι).choose j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    field_simp
  rw [sum_congr rfl hj, ← mul_sum, sum_sub_distrib,
    sum_range_choose_div_choose (r := #(S ∩ T)) (m := m + 1) hle (by omega),
    sum_range_choose_div_choose (r := m + 1) (m := Fintype.card ι) (by omega) (by omega)]
  push_cast
  exact newton_kernel hm (by exact_mod_cast hle)

theorem coeffNorm1_C_inv_mul_esymm_le (j : ℕ) :
    coeffNorm1 (C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j) ≤ 1 := by
  have h : coeffNorm1 (esymm ι ℝ j) ≤ (Fintype.card ι).choose j := by
    have := coeffNorm1_sum_le_card_mul (powersetCard j (univ : Finset ι))
      (fun S ↦ ∏ i ∈ S, (X i : MvPolynomial ι ℝ)) (b := 1) fun S _ ↦ (coeffNorm1_prod_X S id).le
    rwa [card_powersetCard, card_univ, mul_one] at this
  rw [coeffNorm1_C_mul, abs_inv, Nat.abs_cast]
  rcases eq_or_ne ((Fintype.card ι).choose j : ℝ) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]
    exact zero_le_one
  · rwa [inv_mul_le_one₀ (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm)]

end Newton

namespace Derives

variable {ι : Type*} [Fintype ι]

theorem newton {k : ℕ} (hk : 1 ≤ k) :
    Derives (∅ : System ι) (2 * k) 0 2
      ((C ((Fintype.card ι).choose k : ℝ)⁻¹ * esymm ι ℝ k) ^ 2 -
        C ((Fintype.card ι).choose (k - 1) : ℝ)⁻¹ * esymm ι ℝ (k - 1) *
          (C ((Fintype.card ι).choose (k + 1) : ℝ)⁻¹ * esymm ι ℝ (k + 1))) := by
  classical
  refine of_isSumSq ∅ ?_ ?_ ?_
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, show m + 1 + 1 = m + 2 from rfl]
    rcases lt_or_ge (Fintype.card ι) (m + 2) with h | h
    · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, inv_zero, map_zero, zero_mul, mul_zero,
        sub_zero]
      exact IsSumSq.sq _
    · rw [Newton.newton_eq h]
      exact IsSumSq.sum fun j _ ↦ isSumSq_C_mul
        (div_nonneg (Newton.lam_nonneg h) (Nat.cast_nonneg _)) (IsSumSq.sum_sq _ _)
  · have h₁ : ∀ j, (C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j).totalDegree ≤ j :=
      fun j ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_esymm_le j)
    refine (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 (h₁ k))
      (totalDegree_mul_le_of_le (h₁ (k - 1)) (h₁ (k + 1)))).trans ?_
    omega
  · have h := coeffNorm1_sub_le_of_le
      (coeffNorm1_pow_le_of_le (Newton.coeffNorm1_C_inv_mul_esymm_le (ι := ι) k) 2)
      (coeffNorm1_mul_le_of_le (Newton.coeffNorm1_C_inv_mul_esymm_le (ι := ι) (k - 1))
        (Newton.coeffNorm1_C_inv_mul_esymm_le (ι := ι) (k + 1)))
    norm_num at h
    exact h

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Inequalities.PowerMean -/


namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

theorem isSumSq_sq_sub_mul_pow_sub {R : Type*} [CommRing R] (x y : R) (m : ℕ) :
    IsSumSq ((x ^ 2 - y ^ 2) * ((x ^ 2) ^ m - (y ^ 2) ^ m)) := by
  have key : ∀ i ∈ range m, ((x ^ 2 - y ^ 2) * x ^ i * y ^ (m - 1 - i)) ^ 2 =
      (x ^ 2) ^ i * (y ^ 2) ^ (m - 1 - i) * (x ^ 2 - y ^ 2) ^ 2 := fun i _ ↦ by ring
  rw [← geom_sum₂_mul (x ^ 2) (y ^ 2) m, show ∀ A B : R, B * (A * B) = A * B ^ 2 from
    fun A B ↦ by ring, sum_mul, ← sum_congr rfl key]
  exact IsSumSq.sum_sq _ _

theorem isSumSq_chebyshev {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (a b : ι → MvPolynomial σ ℝ) (hab : ∀ i ∈ s, ∀ j ∈ s, IsSumSq ((a i - a j) * (b i - b j))) :
    IsSumSq (C (∑ i ∈ s, w i) * ∑ i ∈ s, C (w i) * (a i * b i) -
      (∑ i ∈ s, C (w i) * a i) * ∑ i ∈ s, C (w i) * b i) := by
  have h : 2 * (C (∑ i ∈ s, w i) * ∑ i ∈ s, C (w i) * (a i * b i) -
      (∑ i ∈ s, C (w i) * a i) * ∑ i ∈ s, C (w i) * b i) =
      ∑ i ∈ s, ∑ j ∈ s, C (w i) * C (w j) * ((a i - a j) * (b i - b j)) := by
    rw [map_sum]
    exact two_mul_chebyshev s (fun i ↦ C (w i)) a b
  have e : C (∑ i ∈ s, w i) * ∑ i ∈ s, C (w i) * (a i * b i) -
      (∑ i ∈ s, C (w i) * a i) * ∑ i ∈ s, C (w i) * b i =
      C (1 / 2) * ∑ i ∈ s, ∑ j ∈ s, C (w i) * C (w j) * ((a i - a j) * (b i - b j)) := by
    rw [← h, ← mul_assoc, C_half_mul_two, one_mul]
  rw [e]
  exact (isSumSq_C (by norm_num)).mul (IsSumSq.sum fun i hi ↦ IsSumSq.sum fun j hj ↦
    ((isSumSq_C (hw i hi)).mul (isSumSq_C (hw j hj))).mul (hab i hi j hj))

private theorem isSumSq_pow_mean_of {V S : MvPolynomial σ ℝ} {P : ℕ → MvPolynomial σ ℝ}
    (hV : IsSumSq V) (hP : IsSumSq (P 2)) (hL : IsSumSq (V * P 2 - S ^ 2))
    (hC : ∀ n, IsSumSq (V * P (2 * n + 4) - P 2 * P (2 * n + 2))) (m : ℕ) :
    IsSumSq (V ^ (2 * m + 1) * P (2 * m + 2) - S ^ (2 * m + 2)) := by
  induction m with
  | zero => simpa using hL
  | succ n ih =>
    have e : V ^ (2 * (n + 1) + 1) * P (2 * (n + 1) + 2) - S ^ (2 * (n + 1) + 2) =
        V ^ (2 * n + 2) * (V * P (2 * n + 4) - P 2 * P (2 * n + 2)) +
        V * P 2 * (V ^ (2 * n + 1) * P (2 * n + 2) - S ^ (2 * n + 2)) +
        S ^ (2 * n + 2) * (V * P 2 - S ^ 2) := by
      rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
      ring
    have hsq : ∀ Y : MvPolynomial σ ℝ, IsSumSq (Y ^ (2 * n + 2)) := fun Y ↦ by
      rw [show 2 * n + 2 = (n + 1) * 2 by ring, pow_mul]
      exact IsSumSq.sq _
    rw [e]
    exact (((hsq V).mul (hC n)).add ((hV.mul hP).mul ih)).add ((hsq S).mul hL)

theorem isSumSq_pow_mean {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (f : ι → MvPolynomial σ ℝ) {t : ℕ} (ht : 1 ≤ t) :
    IsSumSq (C ((∑ i ∈ s, w i) ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * t) -
      (∑ i ∈ s, C (w i) * f i) ^ (2 * t)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by ring, map_pow]
  refine isSumSq_pow_mean_of (P := fun n ↦ ∑ i ∈ s, C (w i) * f i ^ n)
    (isSumSq_C (sum_nonneg hw))
    (IsSumSq.sum fun i hi ↦ (isSumSq_C (hw i hi)).mul (IsSumSq.sq _)) ?_ (fun n ↦ ?_) m
  · have := isSumSq_chebyshev s hw f f fun i _ j _ ↦ by rw [← sq]; exact IsSumSq.sq _
    simpa only [← sq] using this
  · have := isSumSq_chebyshev s hw (fun i ↦ f i ^ 2) (fun i ↦ f i ^ (2 * n + 2)) fun i _ j _ ↦ by
      have := isSumSq_sq_sub_mul_pow_sub (f i) (f j) (n + 1)
      rwa [← pow_mul, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by ring] at this
    have e : ∀ i, f i ^ 2 * f i ^ (2 * n + 2) = f i ^ (2 * n + 4) := fun i ↦ by ring
    simpa only [e] using this

private theorem isSumSq_pow_mean_sq_of {V : MvPolynomial σ ℝ} {P : ℕ → MvPolynomial σ ℝ}
    (hV : IsSumSq V) (hP : IsSumSq (P 1)) (hC : ∀ m, IsSumSq (V * P (m + 1) - P 1 * P m)) (m : ℕ) :
    IsSumSq (V ^ m * P (m + 1) - P 1 ^ (m + 1)) := by
  have hVm : ∀ m, IsSumSq (V ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => simpa [pow_succ] using ih.mul hV
  induction m with
  | zero => simp
  | succ m ih =>
    have e : V ^ (m + 1) * P (m + 1 + 1) - P 1 ^ (m + 1 + 1) =
        V ^ m * (V * P (m + 1 + 1) - P 1 * P (m + 1)) + P 1 * (V ^ m * P (m + 1) - P 1 ^ (m + 1)) :=
      by ring
    rw [e]
    exact ((hVm m).mul (hC (m + 1))).add (hP.mul ih)

theorem isSumSq_pow_mean_sq {ι : Type*} (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (f : ι → MvPolynomial σ ℝ) {p : ℕ} (hp : 1 ≤ p) :
    IsSumSq (C ((∑ i ∈ s, w i) ^ (p - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * p) -
      (∑ i ∈ s, C (w i) * f i ^ 2) ^ p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h := isSumSq_pow_mean_sq_of (P := fun n ↦ ∑ i ∈ s, C (w i) * f i ^ (2 * n))
    (isSumSq_C (sum_nonneg hw))
    (IsSumSq.sum fun i hi ↦ (isSumSq_C (hw i hi)).mul (by rw [mul_one]; exact IsSumSq.sq _))
    (fun n ↦ ?_) m
  · simpa only [Nat.add_sub_cancel, map_pow, mul_one] using h
  · have := isSumSq_chebyshev s hw (fun i ↦ f i ^ 2) (fun i ↦ f i ^ (2 * n)) fun i _ j _ ↦ by
      have := isSumSq_sq_sub_mul_pow_sub (f i) (f j) n
      rwa [← pow_mul, ← pow_mul] at this
    have e : ∀ i, f i ^ 2 * f i ^ (2 * n) = f i ^ (2 * (n + 1)) := fun i ↦ by ring
    simpa only [e, mul_one] using this

theorem isSumSq_almost_triangle_weighted {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1) (f : ι → MvPolynomial σ ℝ) {t : ℕ}
    (ht : 1 ≤ t) :
    IsSumSq (∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * f i ^ (2 * t) - (∑ i ∈ s, f i) ^ (2 * t)) := by
  have h := isSumSq_pow_mean s (fun i hi ↦ (hw i hi).le) (fun i ↦ C (w i)⁻¹ * f i) ht
  beta_reduce at h
  have hr : ∀ i ∈ s, w i * (w i)⁻¹ ^ (2 * t) = (w i)⁻¹ ^ (2 * t - 1) := fun i hi ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      pow_succ]
    linear_combination (w i)⁻¹ ^ (2 * m + 1) * mul_inv_cancel₀ (hw i hi).ne'
  have e₁ : ∑ i ∈ s, C (w i) * (C (w i)⁻¹ * f i) = ∑ i ∈ s, f i := sum_congr rfl fun i hi ↦ by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hw i hi).ne', C_1, one_mul]
  have e₂ : ∑ i ∈ s, C (w i) * (C (w i)⁻¹ * f i) ^ (2 * t) =
      ∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * f i ^ (2 * t) := sum_congr rfl fun i hi ↦ by
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, hr i hi]
  rwa [e₁, e₂, hw1, one_pow, C_1, one_mul] at h

private theorem totalDegree_pow_mean_aux {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ℝ)
    (f : ι → MvPolynomial σ ℝ) {e : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ e) (t : ℕ) :
    (C a * ∑ i ∈ s, C (w i) * f i ^ (2 * t) - (∑ i ∈ s, C (w i) * f i) ^ (2 * t)).totalDegree ≤
      2 * t * e := by
  have hterm : ∀ n, ∀ i ∈ s, (C (w i) * f i ^ n).totalDegree ≤ n * e := fun n i hi ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_pow_le_of_le n (hf i hi))
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le (hterm _))
  · exact totalDegree_pow_le_of_le _
      (totalDegree_finsetSum_le fun i hi ↦ by simpa using hterm 1 i hi)

private theorem coeffNorm1_pow_mean_aux {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → MvPolynomial σ ℝ) {L : ℝ} (hf : ∀ i ∈ s, coeffNorm1 (f i) ≤ L)
    {t : ℕ} (ht : 1 ≤ t) :
    coeffNorm1 (C ((∑ i ∈ s, w i) ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * t) -
      (∑ i ∈ s, C (w i) * f i) ^ (2 * t)) ≤ 2 * ((∑ i ∈ s, w i) * L) ^ (2 * t) := by
  set W := ∑ i ∈ s, w i
  have hW : 0 ≤ W := sum_nonneg hw
  have hP : coeffNorm1 (∑ i ∈ s, C (w i) * f i ^ (2 * t)) ≤ W * L ^ (2 * t) := by
    refine (coeffNorm1_sum_le _ _).trans ?_
    rw [show W * L ^ (2 * t) = ∑ i ∈ s, w i * L ^ (2 * t) from sum_mul _ _ _]
    refine sum_le_sum fun i hi ↦ ?_
    rw [coeffNorm1_C_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left ((coeffNorm1_pow_le _ _).trans
      (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hf i hi) _)) (hw i hi)
  have hS : coeffNorm1 (∑ i ∈ s, C (w i) * f i) ≤ W * L := by
    refine (coeffNorm1_sum_le _ _).trans ?_
    rw [show W * L = ∑ i ∈ s, w i * L from sum_mul _ _ _]
    refine sum_le_sum fun i hi ↦ ?_
    rw [coeffNorm1_C_mul, abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
  have h₁ : coeffNorm1 (C (W ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * f i ^ (2 * t)) ≤
      (W * L) ^ (2 * t) := by
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hW _)]
    calc W ^ (2 * t - 1) * coeffNorm1 (∑ i ∈ s, C (w i) * f i ^ (2 * t))
        ≤ W ^ (2 * t - 1) * (W * L ^ (2 * t)) :=
          mul_le_mul_of_nonneg_left hP (pow_nonneg hW _)
      _ = (W * L) ^ (2 * t) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ, show 2 * t - 1 + 1 = 2 * t by omega]
  have h₂ : coeffNorm1 ((∑ i ∈ s, C (w i) * f i) ^ (2 * t)) ≤ (W * L) ^ (2 * t) :=
    (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) hS _)
  exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (two_mul _).symm

namespace Derives

variable {ι : Type*}

theorem pow_mean (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {t : ℕ} (ht : 1 ≤ t) :
    Derives (∅ : System ι) (2 * t) 0 (2 * (∑ i ∈ s, w i) ^ (2 * t))
      (C ((∑ i ∈ s, w i) ^ (2 * t - 1)) * ∑ i ∈ s, C (w i) * X i ^ (2 * t) -
        (∑ i ∈ s, C (w i) * X i) ^ (2 * t)) := by
  refine of_isSumSq ∅ (isSumSq_pow_mean s hw X ht) ?_ ?_
  · exact (totalDegree_pow_mean_aux s w _ X (e := 1) (fun i _ ↦ (totalDegree_X i).le)
      t).trans (by rw [mul_one])
  · exact (coeffNorm1_pow_mean_aux s hw X (fun i _ ↦ (coeffNorm1_X i).le) ht).trans
      (by rw [mul_one])

theorem pow_mean_sq (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {p : ℕ} (hp : 1 ≤ p) :
    Derives (∅ : System ι) (2 * p) 0 (2 * (∑ i ∈ s, w i) ^ p)
      (C ((∑ i ∈ s, w i) ^ (p - 1)) * ∑ i ∈ s, C (w i) * X i ^ (2 * p) -
        (∑ i ∈ s, C (w i) * X i ^ 2) ^ p) := by
  set W := ∑ i ∈ s, w i
  have hW : 0 ≤ W := sum_nonneg hw
  refine of_isSumSq ∅ (isSumSq_pow_mean_sq s hw X hp) ?_ ?_
  · have hterm : ∀ n, ∀ i ∈ s, (C (w i) * X i ^ n : MvPolynomial ι ℝ).totalDegree ≤ n :=
      fun n i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow i n).le
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_finsetSum_le (hterm _))) ?_)
    exact (totalDegree_pow_le_of_le p (totalDegree_finsetSum_le (hterm 2))).trans_eq
      (mul_comm p 2)
  · have hsum : ∀ n, coeffNorm1 (∑ i ∈ s, C (w i) * X i ^ n : MvPolynomial ι ℝ) ≤ W := fun n ↦ by
      refine (coeffNorm1_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_))
      rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hw i hi)]
    have h₁ : coeffNorm1 (C (W ^ (p - 1)) * ∑ i ∈ s, C (w i) * X i ^ (2 * p) :
        MvPolynomial ι ℝ) ≤ W ^ p := by
      rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hW _)]
      calc W ^ (p - 1) * coeffNorm1 (∑ i ∈ s, C (w i) * X i ^ (2 * p) : MvPolynomial ι ℝ)
          ≤ W ^ (p - 1) * W := mul_le_mul_of_nonneg_left (hsum _) (pow_nonneg hW _)
        _ = W ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
    have h₂ : coeffNorm1 ((∑ i ∈ s, C (w i) * X i ^ 2 : MvPolynomial ι ℝ) ^ p) ≤ W ^ p :=
      (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hsum 2) _)
    exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (two_mul _).symm

theorem almost_triangle (s : Finset ι) {t : ℕ} (ht : 1 ≤ t) :
    Derives (∅ : System ι) (2 * t) 0 (2 * (s.card : ℝ) ^ (2 * t))
      (C ((s.card : ℝ) ^ (2 * t - 1)) * ∑ i ∈ s, X i ^ (2 * t) - (∑ i ∈ s, X i) ^ (2 * t)) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, C_1, one_mul] using
    pow_mean s (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) ht

theorem almost_triangle_weighted (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hw1 : ∑ i ∈ s, w i = 1) {t : ℕ} (ht : 1 ≤ t) :
    Derives (∅ : System ι) (2 * t) 0 (2 * ∑ i ∈ s, (w i)⁻¹ ^ (2 * t - 1))
      (∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * X i ^ (2 * t) - (∑ i ∈ s, X i) ^ (2 * t)) := by
  have hsos := isSumSq_almost_triangle_weighted s hw hw1 X ht
  refine of_isSumSq ∅ hsos ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow i _).le) ?_)
    exact (totalDegree_pow_le_of_le _ (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_X i).le)).trans_eq (mul_one _)
  · have hc : ∀ i ∈ s, 0 ≤ (w i)⁻¹ ^ (2 * t - 1) := fun i hi ↦
      pow_nonneg (inv_nonneg.2 (hw i hi).le) _
    
    have hev : (s.card : ℝ) ^ (2 * t) ≤ ∑ i ∈ s, (w i)⁻¹ ^ (2 * t - 1) := by
      have hs := hsos
      have := (hs.map (eval fun _ ↦ (1 : ℝ))).nonneg
      simp only [map_sub, map_sum, map_mul, map_pow, eval_C, eval_X, one_pow, mul_one,
        sum_const, nsmul_eq_mul] at this
      linarith
    have h₁ : coeffNorm1 (∑ i ∈ s, C ((w i)⁻¹ ^ (2 * t - 1)) * X i ^ (2 * t) :
        MvPolynomial ι ℝ) ≤ ∑ i ∈ s, (w i)⁻¹ ^ (2 * t - 1) := by
      refine (coeffNorm1_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_))
      rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hc i hi)]
    have h₂ : coeffNorm1 ((∑ i ∈ s, X i : MvPolynomial ι ℝ) ^ (2 * t)) ≤ (s.card : ℝ) ^ (2 * t) :=
      (coeffNorm1_pow_le _ _).trans (pow_le_pow_left₀ (coeffNorm1_nonneg _)
        ((coeffNorm1_sum_le _ _).trans (by simp [coeffNorm1_X])) _)
    linarith [coeffNorm1_sub_le_of_le h₁ h₂]

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Nonnegativity.NonnegativeCoefficients -/


namespace SoS

open MvPolynomial Finset

namespace CoeffNonneg

variable {ι : Type*} [Fintype ι]

private theorem prod_X_pow_eq (m : ι →₀ ℕ) :
    (∏ i, X i ^ m i : MvPolynomial ι ℝ) =
      (∏ i, X i ^ (m i / 2)) ^ 2 * ∏ i ∈ univ.filter (fun i ↦ m i % 2 = 1), X i := by
  rw [prod_filter, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← Nat.div_add_mod (m i) 2]
  rw [pow_add, pow_mul']
  rcases Nat.mod_two_eq_zero_or_one (m i) with h | h <;> simp [h]

private theorem two_mul_sum_div_two_add_card (m : ι →₀ ℕ) :
    2 * ∑ i, m i / 2 + #(univ.filter fun i ↦ m i % 2 = 1) = m.degree := by
  rw [card_filter, mul_sum, ← sum_add_distrib, Finsupp.degree_eq_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

private theorem derives_monomial (m : ι →₀ ℕ) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : m.degree ≤ k) :
    Derives (System.ineqs (Set.range X)) k (min (Fintype.card ι) k) c (monomial m c) := by
  set S := univ.filter fun i ↦ m i % 2 = 1
  set Q : MvPolynomial ι ℝ := ∏ i, X i ^ (m i / 2)
  have hP := Derives.prod S (A := System.ineqs (Set.range X)) (q := 1) (b := fun i ↦ X i)
    (k := fun _ ↦ 1) (Z := fun _ ↦ 1) fun i _ ↦ by
      simpa using Derives.of_mem (A := System.ineqs (Set.range X)) (p := X i) ⟨i, rfl⟩ (k := 1)
        (by simp)
  have hQ : Q.totalDegree ≤ ∑ i, m i / 2 :=
    (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ (totalDegree_X_pow i _).le)
  have hQ2 := totalDegree_pow Q 2
  have hQn : coeffNorm1 Q ≤ 1 :=
    (coeffNorm1_prod_le _ _).trans (by simp)
  have hdeg : 2 * ∑ i, m i / 2 + #S = m.degree := two_mul_sum_div_two_add_card m
  refine ((((hP.mul_left (IsSumSq.sq Q)).C_mul hc).mono ?_ ?_).mono_width ?_).congr ?_
  · simp only [sum_const, smul_eq_mul, mul_one]
    omega
  · simpa using mul_le_of_le_one_right hc (by simpa using coeffNorm1_pow_le_of_le hQn 2)
  · simp only [mul_one]
    exact le_min (card_le_univ S) (by omega)
  · rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, prod_X_pow_eq]

end CoeffNonneg

namespace Derives

variable {ι : Type*} [Fintype ι]

theorem of_coeff_nonneg {g : MvPolynomial ι ℝ} (hg : ∀ m, 0 ≤ g.coeff m) {k : ℕ}
    (hk : g.totalDegree ≤ k) :
    Derives (System.ineqs (Set.range X)) k (min (Fintype.card ι) k) (coeffNorm1 g) g := by
  have h := Derives.sum g.support fun m hm ↦
    CoeffNonneg.derives_monomial m (hg m) ((le_totalDegree hm).trans hk)
  refine (h.mono_size (sum_congr rfl fun m _ ↦ (abs_of_nonneg (hg m)).symm).le).congr ?_
  exact g.as_sum.symm

theorem sq_sub_mul_of_coeff_nonneg (a b : ι) {g : MvPolynomial ι ℝ} (hg : ∀ m, 0 ≤ g.coeff m)
    {k : ℕ} (hk : g.totalDegree ≤ k) :
    Derives (System.ineqs (Set.range X)) (k + 2) (min (Fintype.card ι) k) (4 * coeffNorm1 g)
      ((X a - X b) ^ 2 * g) := by
  have h := (of_coeff_nonneg hg hk).mul_left (IsSumSq.sq (X a - X b : MvPolynomial ι ℝ))
  refine h.mono ?_ ?_
  · have := totalDegree_pow_le_of_le 2
      (totalDegree_sub_le_of_le (totalDegree_X (R := ℝ) a).le (totalDegree_X (R := ℝ) b).le)
    omega
  · refine mul_le_mul_of_nonneg_right ((coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le
      (coeffNorm1_X a).le (coeffNorm1_X b).le) 2).trans (by norm_num)) (coeffNorm1_nonneg g)

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Hypercube.Hypercontractivity -/
 

namespace SoS

open MvPolynomial Finset

section OnePoint

variable {κ : Type*} {s : ℕ}

private theorem two_pow_le_centralBinom : ∀ m : ℕ, 2 ^ m ≤ m.centralBinom
  | 0 => by simp
  | m + 1 => by
    have h := Nat.succ_mul_centralBinom_succ m
    have ih := two_pow_le_centralBinom m
    refine Nat.le_of_mul_le_mul_left
      (?_ : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * (m + 1).centralBinom) (Nat.succ_pos m)
    rw [h, pow_succ]
    nlinarith

private theorem weight_le {t N : ℕ} {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (ht : t ≤ s) (hN : N ≤ (s - t).choose t) :
    (N : ℝ) * ((2 * ρ) ^ (2 * t) / ((2 * t).choose t : ℕ)) ≤ (1 - ρ ^ 2) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp only [Nat.choose_zero_right] at hN
    simpa using (show (N : ℝ) ≤ 1 by exact_mod_cast hN)
  have hc : (2 : ℝ) ^ t ≤ ((2 * t).choose t : ℕ) := by
    have := two_pow_le_centralBinom t
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have hst : (0 : ℝ) ≤ s - t := by
    rw [sub_nonneg]
    exact_mod_cast ht
  have hN' : (N : ℝ) ≤ ((s : ℝ) - t) ^ t := by
    rw [← Nat.cast_sub ht]
    exact_mod_cast hN.trans (Nat.choose_le_pow _ _)
  have h₁ : (2 * ρ) ^ (2 * t) / ((2 * t).choose t : ℕ) ≤ (2 * ρ ^ 2) ^ t := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))]
    calc (2 * ρ) ^ (2 * t) = (2 * ρ ^ 2) ^ t * 2 ^ t := by
          rw [pow_mul, ← mul_pow]
          ring
      _ ≤ (2 * ρ ^ 2) ^ t * ((2 * t).choose t : ℕ) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
  have h₂ : 2 * ((s : ℝ) - t) * ρ ^ 2 ≤ 1 - ρ ^ 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht0
    nlinarith [sq_nonneg ρ]
  calc (N : ℝ) * ((2 * ρ) ^ (2 * t) / ((2 * t).choose t : ℕ))
      ≤ ((s : ℝ) - t) ^ t * (2 * ρ ^ 2) ^ t :=
        mul_le_mul hN' h₁ (div_nonneg (by rw [pow_mul]; positivity) (by positivity))
          (by positivity)
    _ = (2 * ((s : ℝ) - t) * ρ ^ 2) ^ t := by
        rw [← mul_pow]
        ring
    _ ≤ (1 - ρ ^ 2) ^ t := pow_le_pow_left₀ (by positivity) h₂ t

private theorem sum_two_points (G H : Fin s → MvPolynomial κ ℝ) (ρ : ℝ) :
    ∏ i, (H i + C ρ * G i) ^ 2 + ∏ i, (H i - C ρ * G i) ^ 2 =
      2 * ∑ V with Even V.card, (∏ i ∈ V, C (2 * ρ) * (G i * H i)) *
        ∏ i ∈ Vᶜ, (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) := by
  have h₁ : ∀ i, (H i + C ρ * G i) ^ 2 =
      C (2 * ρ) * (G i * H i) + (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) := fun i ↦ by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have h₂ : ∀ i, (H i - C ρ * G i) ^ 2 =
      -(C (2 * ρ) * (G i * H i)) + (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) := fun i ↦ by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  simp_rw [h₁, h₂, Fintype.prod_add, prod_neg, ← sum_add_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun V _ ↦ ?_
  rcases Nat.even_or_odd V.card with h | h
  · rw [if_pos h, h.neg_one_pow]
    ring
  · rw [if_neg (Nat.not_even_iff_odd.2 h), h.neg_one_pow]
    ring

private theorem isSumSq_halves (G H : Fin s → MvPolynomial κ ℝ) {V : Finset (Fin s)} {m : ℕ}
    (hV : V.card = 2 * m) :
    IsSumSq (∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 -
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i) := by
  set p : Finset (Fin s) → MvPolynomial κ ℝ := fun T ↦ (∏ i ∈ T, G i) * ∏ i ∈ V \ T, H i
  have hmem : ∀ T ∈ V.powersetCard m, T ⊆ V ∧ T.card = m := fun T hT ↦ mem_powersetCard.1 hT
  have hsdiff : ∀ T ∈ V.powersetCard m, V \ T ∈ V.powersetCard m := fun T hT ↦ by
    obtain ⟨hTV, hT⟩ := hmem T hT
    exact mem_powersetCard.2 ⟨sdiff_subset, by rw [card_sdiff_of_subset hTV, hV, hT]; omega⟩
  have hsq : ∀ T ∈ V.powersetCard m, p T ^ 2 = (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 :=
    fun T _ ↦ by simp only [p, mul_pow, prod_pow]
  have hpq : ∀ T ∈ V.powersetCard m, p T * p (V \ T) = ∏ i ∈ V, G i * H i := fun T hT ↦ by
    have hTV := (hmem T hT).1
    simp only [p, Finset.sdiff_sdiff_eq_self hTV, prod_mul_distrib]
    rw [← prod_sdiff hTV (f := G), ← prod_sdiff hTV (f := H)]
    ring
  have hinv : ∑ T ∈ V.powersetCard m, p (V \ T) ^ 2 = ∑ T ∈ V.powersetCard m, p T ^ 2 :=
    sum_nbij' (V \ ·) (V \ ·) hsdiff hsdiff
      (fun T hT ↦ Finset.sdiff_sdiff_eq_self (hmem T hT).1)
      (fun T hT ↦ Finset.sdiff_sdiff_eq_self (hmem T hT).1) fun _ _ ↦ rfl
  have h₁ : ∑ T ∈ V.powersetCard m, (p T - p (V \ T)) ^ 2 =
      ∑ T ∈ V.powersetCard m, p T ^ 2 + ∑ T ∈ V.powersetCard m, p (V \ T) ^ 2 -
        2 * ∑ T ∈ V.powersetCard m, p T * p (V \ T) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun T _ ↦ by ring
  have h₂ : ∑ T ∈ V.powersetCard m, p T * p (V \ T) =
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i := by
    rw [sum_congr rfl hpq, sum_const, nsmul_eq_mul, card_powersetCard, hV]
  rw [hinv, h₂, sum_congr rfl hsq] at h₁
  have e : ∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 -
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i =
      C (1 / 2) * ∑ T ∈ V.powersetCard m, (p T - p (V \ T)) ^ 2 := by
    rw [h₁]
    linear_combination (-(∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2 -
      ((2 * m).choose m : MvPolynomial κ ℝ) * ∏ i ∈ V, G i * H i)) * C_half_mul_two
  rw [e]
  exact (isSumSq_C (by norm_num)).mul (IsSumSq.sum_sq _ _)

private theorem isSumSq_even (G H : Fin s → MvPolynomial κ ℝ) (ρ : ℝ) {V : Finset (Fin s)}
    (hV : Even V.card) :
    IsSumSq (C ((2 * ρ) ^ V.card / (V.card.choose (V.card / 2) : ℕ)) *
        ∑ T ∈ V.powersetCard (V.card / 2),
          (∏ i ∈ T, G i ^ 2) * ∏ i ∈ Tᶜ, (H i ^ 2 + C (ρ ^ 2) * G i ^ 2) -
      (∏ i ∈ V, C (2 * ρ) * (G i * H i)) * ∏ i ∈ Vᶜ, (H i ^ 2 + C (ρ ^ 2) * G i ^ 2)) := by
  set m := V.card / 2
  have hm : V.card = 2 * m := (Nat.two_mul_div_two_of_even hV).symm
  set α : Fin s → MvPolynomial κ ℝ := fun i ↦ H i ^ 2 + C (ρ ^ 2) * G i ^ 2
  set Q := ∏ i ∈ Vᶜ, α i
  set GH := ∏ i ∈ V, G i * H i
  set S₁ := ∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ Tᶜ, α i
  set S₂ := ∑ T ∈ V.powersetCard m, (∏ i ∈ T, G i ^ 2) * ∏ i ∈ V \ T, H i ^ 2
  set b := ((2 * m).choose m : MvPolynomial κ ℝ)
  have hα : ∀ i, IsSumSq (α i) := fun i ↦
    (IsSumSq.sq _).add ((isSumSq_C (sq_nonneg ρ)).mul (IsSumSq.sq _))
  have hαH : ∀ i, IsSumSq (α i - H i ^ 2) := fun i ↦ by
    simpa [α] using (isSumSq_C (sq_nonneg ρ)).mul (IsSumSq.sq (G i))
  have hsplit : ∀ T ⊆ V, ∏ i ∈ Tᶜ, α i = (∏ i ∈ V \ T, α i) * Q := fun T hTV ↦ by
    rw [← prod_sdiff (compl_subset_compl.2 hTV)]
    congr 2
    ext i
    simp only [mem_sdiff, mem_compl, not_not]
    tauto
  
  have hA : IsSumSq (S₁ - S₂ * Q) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine IsSumSq.sum fun T hT ↦ ?_
    rw [hsplit T (mem_powersetCard.1 hT).1]
    have e : (∏ i ∈ T, G i ^ 2) * ((∏ i ∈ V \ T, α i) * Q) -
        (∏ i ∈ T, G i ^ 2) * (∏ i ∈ V \ T, H i ^ 2) * Q =
        (∏ i ∈ T, G i ^ 2) * (∏ i ∈ V \ T, α i - ∏ i ∈ V \ T, H i ^ 2) * Q := by ring
    rw [e]
    exact ((IsSumSq.prod fun i _ ↦ IsSumSq.sq _).mul (isSumSq_prod_sub_prod _
      (fun i _ ↦ IsSumSq.sq _) fun i _ ↦ hαH i)).mul (IsSumSq.prod fun i _ ↦ hα i)
  have hB : IsSumSq (S₂ - b * GH) := isSumSq_halves G H hm
  have hβ : ∏ i ∈ V, C (2 * ρ) * (G i * H i) = C ((2 * ρ) ^ V.card) * GH := by
    rw [prod_mul_distrib, prod_const, map_pow]
  have hb : ((V.card.choose m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc : C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * b = C ((2 * ρ) ^ V.card) := by
    rw [show b = C ((V.card.choose m : ℕ) : ℝ) by rw [map_natCast, hm], ← C_mul,
      div_mul_cancel₀ _ hb]
  have hc0 : 0 ≤ (2 * ρ) ^ V.card / (V.card.choose m : ℕ) := by
    rw [hm, pow_mul]
    positivity
  have e : C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * S₁ -
      (∏ i ∈ V, C (2 * ρ) * (G i * H i)) * Q =
      C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * (S₁ - S₂ * Q) +
        C ((2 * ρ) ^ V.card / (V.card.choose m : ℕ)) * (S₂ - b * GH) * Q := by
    linear_combination (GH * Q) * hc - Q * hβ
  rw [e]
  exact ((isSumSq_C hc0).mul hA).add (((isSumSq_C hc0).mul hB).mul
    (IsSumSq.prod fun i _ ↦ hα i))

private theorem sum_even_eq (Y : Finset (Fin s) → MvPolynomial κ ℝ) (c : ℕ → ℝ) :
    ∑ V : Finset (Fin s) with Even V.card, C (c V.card) *
        ∑ T ∈ V.powersetCard (V.card / 2), Y T =
      ∑ T, (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card •
        (C (c (2 * T.card)) * Y T) := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := univ)
    (s' := fun T ↦ univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card)]
  · refine sum_congr rfl fun T _ ↦ ?_
    rw [sum_congr rfl fun V hV ↦ by rw [(mem_filter.1 hV).2.2], sum_const]
  · intro V T
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, and_true, Nat.even_iff]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, by omega⟩
    · rintro ⟨h₂, h₃⟩
      exact ⟨by omega, h₂, by omega⟩

private theorem card_supsets_le (T : Finset (Fin s)) :
    (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card ≤
      (s - T.card).choose T.card := by
  calc (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card
      ≤ (Tᶜ.powersetCard T.card).card := by
        refine card_le_card_of_injOn (· \ T) (fun V hV ↦ ?_) fun V₁ hV₁ V₂ hV₂ h ↦ ?_
        · obtain ⟨hTV, hV⟩ := (mem_filter.1 (mem_coe.1 hV)).2
          refine mem_coe.2 (mem_powersetCard.2 ⟨fun i hi ↦ ?_, ?_⟩)
          · exact mem_compl.2 (mem_sdiff.1 hi).2
          · rw [card_sdiff_of_subset hTV, hV]
            omega
        · have h₁ := (mem_filter.1 (mem_coe.1 hV₁)).2.1
          have h₂ := (mem_filter.1 (mem_coe.1 hV₂)).2.1
          rw [← sdiff_union_of_subset h₁, ← sdiff_union_of_subset h₂]
          exact congrArg (· ∪ T) h
    _ = (s - T.card).choose T.card := by
        rw [card_powersetCard, card_compl, Fintype.card_fin]

private theorem isSumSq_onePoint (G H : Fin s → MvPolynomial κ ℝ) {ρ : ℝ}
    (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1) :
    IsSumSq (2 * ∏ i, (G i ^ 2 + H i ^ 2) -
      (∏ i, (H i + C ρ * G i) ^ 2 + ∏ i, (H i - C ρ * G i) ^ 2)) := by
  set α : Fin s → MvPolynomial κ ℝ := fun i ↦ H i ^ 2 + C (ρ ^ 2) * G i ^ 2
  set Y : Finset (Fin s) → MvPolynomial κ ℝ := fun T ↦ (∏ i ∈ T, G i ^ 2) * ∏ i ∈ Tᶜ, α i
  set c : ℕ → ℝ := fun k ↦ (2 * ρ) ^ k / (k.choose (k / 2) : ℕ)
  set N : Finset (Fin s) → ℕ := fun T ↦
    (univ.filter fun V : Finset (Fin s) ↦ T ⊆ V ∧ V.card = 2 * T.card).card
  have hY : ∀ T, IsSumSq (Y T) := fun T ↦ (IsSumSq.prod fun i _ ↦ IsSumSq.sq _).mul
    (IsSumSq.prod fun i _ ↦ (IsSumSq.sq _).add ((isSumSq_C (sq_nonneg ρ)).mul (IsSumSq.sq _)))
  
  have hf : ∏ i, (G i ^ 2 + H i ^ 2) = ∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T := by
    have h : ∀ i, G i ^ 2 + H i ^ 2 = C (1 - ρ ^ 2) * G i ^ 2 + α i := fun i ↦ by
      simp only [α, map_sub, map_one, map_pow]
      ring
    simp_rw [h, Fintype.prod_add, prod_mul_distrib, prod_const, ← map_pow, mul_assoc]
    rfl
  
  have he : IsSumSq (∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T -
      ∑ T, N T • (C (c (2 * T.card)) * Y T)) := by
    rw [← sum_sub_distrib]
    refine IsSumSq.sum fun T _ ↦ ?_
    have e : C ((1 - ρ ^ 2) ^ T.card) * Y T - N T • (C (c (2 * T.card)) * Y T) =
        C ((1 - ρ ^ 2) ^ T.card - N T * c (2 * T.card)) * Y T := by
      rw [nsmul_eq_mul, map_sub, map_mul, map_natCast]
      ring
    rw [e]
    refine (isSumSq_C (sub_nonneg.2 ?_)).mul (hY T)
    have hc : c (2 * T.card) = (2 * ρ) ^ (2 * T.card) / ((2 * T.card).choose T.card : ℕ) := by
      simp only [c, Nat.mul_div_cancel_left _ two_pos]
    rw [hc]
    exact weight_le hρ (card_le_univ T |>.trans_eq (Fintype.card_fin s))
      (card_supsets_le T)
  rw [sum_two_points, hf]
  set E := ∑ V : Finset (Fin s) with Even V.card,
    (∏ i ∈ V, C (2 * ρ) * (G i * H i)) * ∏ i ∈ Vᶜ, α i
  set B := ∑ V : Finset (Fin s) with Even V.card,
    C (c V.card) * ∑ T ∈ V.powersetCard (V.card / 2), Y T
  have hbc : IsSumSq (B - E) := by
    rw [← sum_sub_distrib]
    exact IsSumSq.sum fun V hV ↦ isSumSq_even G H ρ (mem_filter.1 hV).2
  have e : 2 * ∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T - 2 * E =
      2 * ((∑ T, C ((1 - ρ ^ 2) ^ T.card) * Y T - ∑ T, N T • (C (c (2 * T.card)) * Y T)) +
        (B - E)) := by
    rw [show B = _ from sum_even_eq Y c]
    ring
  rw [e]
  exact (IsSumSq.ofNat 2).mul (he.add hbc)

end OnePoint

section Induction

variable {ι κ : Type*} [DecidableEq ι] {s : ℕ}

private theorem prod_add_eq_sum_ite {R : Type*} [CommSemiring R] (f g : Fin s → R) :
    ∏ i, (f i + g i) = ∑ T : Finset (Fin s), ∏ i, if i ∈ T then f i else g i := by
  rw [Fintype.prod_add]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← prod_mul_prod_compl T]
  congr 1
  · exact prod_congr rfl fun i hi ↦ by rw [if_pos hi]
  · exact prod_congr rfl fun i hi ↦ by rw [if_neg (mem_compl.1 hi)]

private noncomputable def walsh (ρ : ℝ) (D : Finset ι) (a : Finset ι → MvPolynomial κ ℝ)
    (U : Finset ι) : MvPolynomial κ ℝ :=
  ∑ S ∈ D.powerset, (-1) ^ (S ∩ U).card * C (ρ ^ S.card) * a S

private noncomputable def norm2 (D : Finset ι) (a : Finset ι → MvPolynomial κ ℝ) :
    MvPolynomial κ ℝ :=
  ∑ S ∈ D.powerset, a S ^ 2

private theorem walsh_insert (ρ : ℝ) {e : ι} {D : Finset ι} (he : e ∉ D)
    (a : Finset ι → MvPolynomial κ ℝ) {V : Finset ι} (hV : V ⊆ D) :
    walsh ρ (insert e D) a V = walsh ρ D a V + C ρ * walsh ρ D (fun S ↦ a (insert e S)) V ∧
      walsh ρ (insert e D) a (insert e V) =
        walsh ρ D a V - C ρ * walsh ρ D (fun S ↦ a (insert e S)) V := by
  have hS : ∀ S ∈ D.powerset, e ∉ S := fun S hS h ↦ he (mem_powerset.1 hS h)
  have heV : e ∉ V := fun h ↦ he (hV h)
  have hcard : ∀ S ∈ D.powerset, C (ρ ^ (insert e S).card) = (C ρ * C (ρ ^ S.card) :
      MvPolynomial κ ℝ) := fun S hS' ↦ by
    rw [card_insert_of_notMem (hS S hS'), pow_succ, map_mul, mul_comm]
  constructor
  · rw [walsh, sum_powerset_insert he, walsh, walsh, mul_sum]
    congr 1
    refine sum_congr rfl fun S hS' ↦ ?_
    rw [insert_inter_of_notMem heV, hcard S hS']
    ring
  · rw [walsh, sum_powerset_insert he, sub_eq_add_neg, walsh, walsh, mul_sum, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun S hS' ↦ by rw [inter_insert_of_notMem (hS S hS')]
    · refine sum_congr rfl fun S hS' ↦ ?_
      rw [← insert_inter_distrib, card_insert_of_notMem fun h ↦ hS S hS' (mem_inter.1 h).1,
        pow_succ, hcard S hS']
      ring

private theorem norm2_insert {e : ι} {D : Finset ι} (he : e ∉ D)
    (a : Finset ι → MvPolynomial κ ℝ) :
    norm2 (insert e D) a = norm2 D a + norm2 D (fun S ↦ a (insert e S)) := by
  rw [norm2, sum_powerset_insert he]
  rfl

private theorem isSumSq_core {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (D : Finset ι) :
    ∀ a : Fin s → Finset ι → MvPolynomial κ ℝ, IsSumSq (2 ^ D.card * ∏ i, norm2 D (a i) -
      ∑ U ∈ D.powerset, ∏ i, walsh ρ D (a i) U ^ 2) := by
  induction D using Finset.induction_on with
  | empty =>
    intro a
    have e : (2 ^ (∅ : Finset ι).card * ∏ i, norm2 ∅ (a i) -
        ∑ U ∈ (∅ : Finset ι).powerset, ∏ i, walsh ρ ∅ (a i) U ^ 2 : MvPolynomial κ ℝ) = 0 := by
      simp [norm2, walsh]
    rw [e]
    exact IsSumSq.zero
  | insert e D he ih =>
    intro a
    
    set a' : Fin s → Finset ι → MvPolynomial κ ℝ := fun i S ↦ a i (insert e S)
    set b : Finset (Fin s) → Fin s → Finset ι → MvPolynomial κ ℝ :=
      fun R i ↦ if i ∈ R then a' i else a i
    set G : Fin s → Finset ι → MvPolynomial κ ℝ := fun i ↦ walsh ρ D (a' i)
    set H : Fin s → Finset ι → MvPolynomial κ ℝ := fun i ↦ walsh ρ D (a i)
    have hU : ∑ U ∈ (insert e D).powerset, ∏ i, walsh ρ (insert e D) (a i) U ^ 2 =
        ∑ V ∈ D.powerset, (∏ i, (H i V + C ρ * G i V) ^ 2 + ∏ i, (H i V - C ρ * G i V) ^ 2) := by
      rw [sum_powerset_insert he, ← sum_add_distrib]
      refine sum_congr rfl fun V hV ↦ ?_
      congr 1 <;> refine prod_congr rfl fun i _ ↦ ?_
      · rw [(walsh_insert ρ he (a i) (mem_powerset.1 hV)).1]
      · rw [(walsh_insert ρ he (a i) (mem_powerset.1 hV)).2]
    have hN : ∏ i, norm2 (insert e D) (a i) = ∑ R, ∏ i, norm2 D (b R i) := by
      simp_rw [norm2_insert he, add_comm (norm2 D (a _)), prod_add_eq_sum_ite]
      refine sum_congr rfl fun R _ ↦ prod_congr rfl fun i _ ↦ ?_
      simp only [b]
      split_ifs <;> rfl
    have hP : ∀ V, ∏ i, (G i V ^ 2 + H i V ^ 2) = ∑ R, ∏ i, walsh ρ D (b R i) V ^ 2 := by
      intro V
      rw [prod_add_eq_sum_ite]
      refine sum_congr rfl fun R _ ↦ prod_congr rfl fun i _ ↦ ?_
      simp only [b, G, H]
      split_ifs <;> rfl
    have h₁ : ∑ R, (2 ^ D.card * ∏ i, norm2 D (b R i) -
        ∑ U ∈ D.powerset, ∏ i, walsh ρ D (b R i) U ^ 2) =
        2 ^ D.card * ∑ R, ∏ i, norm2 D (b R i) -
          ∑ V ∈ D.powerset, ∏ i, (G i V ^ 2 + H i V ^ 2) := by
      rw [sum_sub_distrib, ← mul_sum, sum_comm]
      exact congrArg _ (sum_congr rfl fun V _ ↦ (hP V).symm)
    have key : 2 ^ (insert e D).card * ∏ i, norm2 (insert e D) (a i) -
        ∑ U ∈ (insert e D).powerset, ∏ i, walsh ρ (insert e D) (a i) U ^ 2 =
        2 * ∑ R, (2 ^ D.card * ∏ i, norm2 D (b R i) -
          ∑ U ∈ D.powerset, ∏ i, walsh ρ D (b R i) U ^ 2) +
        ∑ V ∈ D.powerset, (2 * ∏ i, (G i V ^ 2 + H i V ^ 2) -
          (∏ i, (H i V + C ρ * G i V) ^ 2 + ∏ i, (H i V - C ρ * G i V) ^ 2)) := by
      rw [h₁, sum_sub_distrib, ← mul_sum, card_insert_of_notMem he, hU, hN, pow_succ]
      ring
    rw [key]
    exact ((IsSumSq.ofNat 2).mul (IsSumSq.sum fun R _ ↦ ih (b R))).add
      (IsSumSq.sum fun V _ ↦ isSumSq_onePoint (fun i ↦ G i V) (fun i ↦ H i V) hρ)

end Induction

section Cube

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι]

theorem Cube.isSumSq_hypercontractive {s : ℕ} {ρ : ℝ} (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1)
    (a : Fin s → Finset ι → MvPolynomial κ ℝ) :
    IsSumSq (∏ i, ∑ S : Finset ι, a i S ^ 2 - C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
      ∑ x : ι → Bool, ∏ i, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S) ^ 2) := by
  have hcore := isSumSq_core hρ (univ : Finset ι) a
  have hnorm : ∀ i, norm2 (univ : Finset ι) (a i) = ∑ S : Finset ι, a i S ^ 2 := fun i ↦ by
    simp only [norm2, powerset_univ]
  have hwalsh : ∀ x i, walsh ρ (univ : Finset ι) (a i) (Cube.equivFinset x) =
      ∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S := fun x i ↦ by
    simp only [walsh, powerset_univ, Cube.neg_one_pow_card_inter_equivFinset]
    exact sum_congr rfl fun S _ ↦ by rw [← map_mul, mul_comm (Cube.chi S x)]
  rw [card_univ, Cube.sum_powerset_univ] at hcore
  simp only [hnorm, hwalsh] at hcore
  have hc : C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 : MvPolynomial κ ℝ) ^ Fintype.card ι = 1 := by
    rw [← map_ofNat C 2, ← map_pow, ← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  have e : ∏ i, ∑ S : Finset ι, a i S ^ 2 - C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
      ∑ x : ι → Bool, ∏ i, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S) ^ 2 =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * (2 ^ Fintype.card ι * ∏ i, ∑ S : Finset ι, a i S ^ 2 -
        ∑ x : ι → Bool, ∏ i, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * a i S) ^ 2) := by
    linear_combination (-(∏ i, ∑ S : Finset ι, a i S ^ 2)) * hc
  rw [e]
  exact (isSumSq_C (by positivity)).mul hcore

end Cube

namespace Derives

theorem hypercontractive {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) {ρ : ℝ}
    (hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0 (2 * 4 ^ (s * Fintype.card ι))
      (∏ i : Fin s, ∑ S : Finset ι, X (i, S) ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool,
          ∏ i : Fin s, (∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * X (i, S)) ^ 2) := by
  set R := MvPolynomial (Fin s × Finset ι) ℝ
  set n := Fintype.card ι
  set N : Fin s → R := fun i ↦ ∑ S : Finset ι, X (i, S) ^ 2
  set W : (ι → Bool) → Fin s → R := fun x i ↦
    ∑ S : Finset ι, C (ρ ^ S.card * Cube.chi S x) * X (i, S)
  have hprod : ∀ f : Fin s → R, (∀ i, (f i).totalDegree ≤ 2) →
      (∏ i, f i).totalDegree ≤ 2 * s := fun f hf ↦
    (totalDegree_prod_le_of_le _ fun i _ ↦ hf i).trans_eq
      (by rw [card_univ, Fintype.card_fin, mul_comm])
  have hWdeg : ∀ x i, (W x i).totalDegree ≤ 1 := fun x i ↦
    totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
  have hNnorm : ∀ i, coeffNorm1 (N i) ≤ 2 ^ n := fun i ↦
    (coeffNorm1_sum_le_card_mul _ _ fun S _ ↦ (coeffNorm1_X_pow _ 2).le).trans_eq (by
      rw [card_univ, Fintype.card_finset, mul_one]
      norm_cast)
  have hWnorm : ∀ x i, coeffNorm1 (W x i) ≤ 2 ^ n := fun x i ↦ by
    have hs : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (Fin.pos i)
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
    have hρ1 : |ρ| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans_eq ?_
    · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_mul, Cube.chi_eq_neg_one_pow, abs_pow,
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact pow_le_one₀ (abs_nonneg ρ) hρ1
    · rw [card_univ, Fintype.card_finset, mul_one]
      norm_cast
  refine of_isSumSq ∅ (Cube.isSumSq_hypercontractive hρ fun i S ↦ X (i, S)) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le (hprod N fun i ↦ ?_) ?_)
    · exact totalDegree_finsetSum_le fun S _ ↦ (totalDegree_X_pow _ _).le
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦ hprod _ fun i ↦
        (totalDegree_pow_le_of_le 2 (hWdeg x i)).trans_eq (mul_one 2))
  · have h₁ : coeffNorm1 (∏ i, N i) ≤ (4 ^ n) ^ s :=
      calc coeffNorm1 (∏ i, N i) ≤ ∏ i, coeffNorm1 (N i) := coeffNorm1_prod_le _ _
        _ ≤ ∏ _i : Fin s, (4 : ℝ) ^ n := prod_le_prod (fun i _ ↦ coeffNorm1_nonneg _)
            fun i _ ↦ (hNnorm i).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
        _ = (4 ^ n) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
    have h₂ : coeffNorm1 (C ((2 ^ n : ℝ)⁻¹) * ∑ x, ∏ i, W x i ^ 2) ≤ (4 ^ n) ^ s := by
      rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
      have hx : ∀ x, coeffNorm1 (∏ i, W x i ^ 2) ≤ (4 ^ n) ^ s := fun x ↦ by
        have hi : ∀ i, coeffNorm1 (W x i ^ 2) ≤ 4 ^ n := fun i ↦
          (coeffNorm1_pow_le_of_le (hWnorm x i) 2).trans_eq (by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num)
        calc coeffNorm1 (∏ i, W x i ^ 2) ≤ ∏ i, coeffNorm1 (W x i ^ 2) := coeffNorm1_prod_le _ _
          _ ≤ ∏ _i : Fin s, (4 : ℝ) ^ n :=
              prod_le_prod (fun i _ ↦ coeffNorm1_nonneg _) fun i _ ↦ hi i
          _ = (4 ^ n) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
      calc (2 ^ n : ℝ)⁻¹ * coeffNorm1 (∑ x, ∏ i, W x i ^ 2)
          ≤ (2 ^ n : ℝ)⁻¹ * (((univ : Finset (ι → Bool)).card : ℝ) * (4 ^ n) ^ s) :=
            mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _ fun x _ ↦ hx x)
              (by positivity)
        _ = (4 ^ n) ^ s := by
            rw [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
              ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact (coeffNorm1_sub_le_of_le h₁ h₂).trans_eq (by rw [mul_comm s n, pow_mul]; ring)

private theorem bonami_mono {ι : Type*} [Fintype ι] {s : ℕ} (d : Fin s → ℕ)
    {r : ℝ} (hr1 : 1 ≤ r) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      (2 * r ^ (∑ i, d i) * (2 ^ Fintype.card ι) ^ s)
      (∏ i : Fin s, C (r ^ d i) * ∑ S with S.card ≤ d i, X (i, S) ^ 2 -
        ∏ i : Fin s, ∑ S with S.card ≤ d i, C (r ^ S.card) * X (i, S) ^ 2) := by
  set R := MvPolynomial (Fin s × Finset ι) ℝ
  set A : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, C (r ^ S.card) * X (i, S) ^ 2
  set B : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, X (i, S) ^ 2
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hAs : ∀ i ∈ (univ : Finset (Fin s)), IsSumSq (A i) := fun i _ ↦
    IsSumSq.sum fun S _ ↦ (isSumSq_C (pow_nonneg hr0 _)).mul (IsSumSq.sq _)
  have hBA : ∀ i ∈ (univ : Finset (Fin s)), IsSumSq (C (r ^ d i) * B i - A i) := fun i _ ↦ by
    have e : C (r ^ d i) * B i - A i =
        ∑ S with S.card ≤ d i, C (r ^ d i - r ^ S.card) * X (i, S) ^ 2 := by
      simp only [A, B, mul_sum, ← sum_sub_distrib, map_sub]
      exact sum_congr rfl fun S _ ↦ by ring
    rw [e]
    exact IsSumSq.sum fun S hS ↦ (isSumSq_C (sub_nonneg.2
      (pow_le_pow_right₀ hr1 (mem_filter.1 hS).2))).mul (IsSumSq.sq _)
  have hcard : ∀ i,
      ((univ.filter fun S : Finset ι ↦ S.card ≤ d i).card : ℝ) ≤ 2 ^ Fintype.card ι := fun i ↦ by
    have := card_filter_le (univ : Finset (Finset ι)) fun S ↦ S.card ≤ d i
    rw [card_univ, Fintype.card_finset] at this
    exact_mod_cast this
  have hAn : ∀ i, coeffNorm1 (A i) ≤ r ^ d i * 2 ^ Fintype.card ι := fun i ↦ by
    refine (coeffNorm1_sum_le_card_mul _ _ (b := r ^ d i) fun S hS ↦ ?_).trans ?_
    · rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (pow_nonneg hr0 _)]
      exact pow_le_pow_right₀ hr1 (mem_filter.1 hS).2
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hcard i) (pow_nonneg hr0 _)
  have hBn : ∀ i, coeffNorm1 (C (r ^ d i) * B i) ≤ r ^ d i * 2 ^ Fintype.card ι := fun i ↦ by
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    refine mul_le_mul_of_nonneg_left ((coeffNorm1_sum_le_card_mul _ _ (b := 1)
      fun S _ ↦ (coeffNorm1_X_pow _ 2).le).trans ?_) (pow_nonneg hr0 _)
    rw [mul_one]
    exact hcard i
  have hprod : ∀ f : Fin s → R, (∀ i, (f i).totalDegree ≤ 2) →
      (∏ i, f i).totalDegree ≤ 2 * s := fun f hf ↦
    (totalDegree_prod_le_of_le _ fun i _ ↦ hf i).trans_eq
      (by rw [card_univ, Fintype.card_fin, mul_comm])
  have hAd : ∀ i, (A i).totalDegree ≤ 2 := fun i ↦ totalDegree_finsetSum_le fun S _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ _).le
  have hBd : ∀ i, (C (r ^ d i) * B i).totalDegree ≤ 2 := fun i ↦ (totalDegree_C_mul_le _ _).trans
    (totalDegree_finsetSum_le fun S _ ↦ (totalDegree_X_pow _ _).le)
  have hpn : ∀ f : Fin s → R, (∀ i, coeffNorm1 (f i) ≤ r ^ d i * 2 ^ Fintype.card ι) →
      coeffNorm1 (∏ i, f i) ≤ r ^ (∑ i, d i) * (2 ^ Fintype.card ι) ^ s := fun f hf ↦
    calc coeffNorm1 (∏ i, f i) ≤ ∏ i, coeffNorm1 (f i) := coeffNorm1_prod_le _ _
      _ ≤ ∏ i, (r ^ d i * 2 ^ Fintype.card ι) :=
          prod_le_prod (fun i _ ↦ coeffNorm1_nonneg _) fun i _ ↦ hf i
      _ = r ^ (∑ i, d i) * (2 ^ Fintype.card ι) ^ s := by
          rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
  exact of_isSumSq ∅ (isSumSq_prod_sub_prod univ hAs hBA)
    ((totalDegree_sub _ _).trans (max_le (hprod _ hBd) (hprod _ hAd)))
    ((coeffNorm1_sub_le_of_le (hpn _ hBn) (hpn _ hAn)).trans_eq (by ring))

theorem bonami {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ) (d : Fin s → ℕ) :
    Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      (4 * (2 * s - 1 : ℝ) ^ (s * ∑ i, d i) * 4 ^ (s * Fintype.card ι))
      (C ((2 * s - 1 : ℝ) ^ ∑ i, d i) * ∏ i : Fin s, ∑ S with S.card ≤ d i, X (i, S) ^ 2 -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool,
          ∏ i : Fin s, (∑ S with S.card ≤ d i, C (Cube.chi S x) * X (i, S)) ^ 2) := by
  set R := MvPolynomial (Fin s × Finset ι) ℝ
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine (zero _ _ _ (by norm_num)).congr ?_
    simp only [univ_eq_empty, prod_empty, sum_empty, pow_zero, map_one, sum_const,
      card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← map_ofNat C 2, ← map_pow, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, sub_self]
  set r : ℝ := 2 * s - 1 with hr
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    linarith
  set q : ℝ := Real.sqrt r
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hr1
  have hq2 : q ^ 2 = r := Real.sq_sqrt (by linarith)
  set ρ : ℝ := q⁻¹
  have hρ : (2 * s - 1 : ℝ) * ρ ^ 2 ≤ 1 := by
    rw [← hr, inv_pow, hq2, mul_inv_cancel₀ (by positivity)]
  have hρq : ∀ m : ℕ, ρ ^ m * q ^ m = 1 := fun m ↦ by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  set D := ∑ i, d i
  have hdD : ∀ i, d i ≤ D := fun i ↦ single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (mem_univ i)
  
  set φ : Fin s × Finset ι → R := fun j ↦ if j.2.card ≤ d j.1 then C (q ^ j.2.card) * X j else 0
  have hφd : ∀ j, (φ j).totalDegree ≤ 1 := fun j ↦ by
    simp only [φ]
    split_ifs
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
    · simp
  have hφn : ∀ j, coeffNorm1 (φ j) ≤ q ^ D := fun j ↦ by
    simp only [φ]
    split_ifs with h
    · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ hq1 (h.trans (hdD j.1))
    · rw [coeffNorm1_zero]
      positivity
  have h1 := (hypercontractive (ι := ι) s hρ).subst φ (e := 1) hφd (one_le_pow₀ hq1) hφn
  set A : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, C (r ^ S.card) * X (i, S) ^ 2
  set B : Fin s → R := fun i ↦ ∑ S with S.card ≤ d i, X (i, S) ^ 2
  set F : (ι → Bool) → Fin s → R := fun x i ↦ ∑ S with S.card ≤ d i, C (Cube.chi S x) * X (i, S)
  have hA : ∀ i, ∑ S : Finset ι, φ (i, S) ^ 2 = A i := fun i ↦ by
    simp only [A, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [φ]
    split_ifs
    · rw [mul_pow, ← map_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hq2]
    · rw [zero_pow two_ne_zero]
  have hF : ∀ x i, ∑ S : Finset ι, C ρ ^ S.card * C (Cube.chi S x) * φ (i, S) = F x i :=
    fun x i ↦ by
    simp only [F, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [φ]
    split_ifs
    · rw [← map_pow, show ∀ a b c : ℝ, ∀ y : R, C a * C b * (C c * y) = C (a * c) * (C b * y) by
        intro a b c y; rw [C_mul]; ring, hρq, C_1, one_mul]
    · rw [mul_zero]
  have h1' : Derives (∅ : System (Fin s × Finset ι)) (2 * s) 0
      (r ^ (s * D) * (2 * 4 ^ (s * Fintype.card ι)))
      (∏ i, A i - C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, ∏ i, F x i ^ 2) := by
    refine ((h1.of_subset (by simp)).mono (by rw [mul_one])
      (le_of_eq ?_)).congr ?_
    · rw [← pow_mul, show D * (2 * s) = 2 * (s * D) by ring, pow_mul, hq2]
    · simp only [map_sub, map_prod, map_sum, map_pow, map_mul, aeval_X, aeval_C, algebraMap_eq,
        hA, hF]
  
  refine ((h1'.add (bonami_mono d hr1)).mono_size ?_).congr ?_
  · have hD : r ^ D ≤ r ^ (s * D) := pow_le_pow_right₀ hr1 (Nat.le_mul_of_pos_left D hs)
    have h4 : ((2 : ℝ) ^ Fintype.card ι) ^ s ≤ 4 ^ (s * Fintype.card ι) := by
      rw [← pow_mul, mul_comm (Fintype.card ι) s]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have := mul_le_mul hD h4 (by positivity) (by positivity)
    linarith
  · rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
    ring

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Product.SignMoments -/


namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace SignMoments

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private theorem sum_pow_odd (c : Ω → ℝ) (b : Ω → MvPolynomial σ ℝ) {k : ℕ} (hk : Odd k) :
    ∑ ε : Ω → Bool, (∑ v, C (c v * Cube.sgn (ε v)) * b v) ^ k = 0 := by
  have hinv : Function.Involutive fun (ε : Ω → Bool) v ↦ !ε v := fun ε ↦ by
    funext v
    simp
  have hneg : ∀ (ε : Ω → Bool), (∑ v, C (c v * Cube.sgn (!ε v)) * b v) ^ k =
      -(∑ v, C (c v * Cube.sgn (ε v)) * b v) ^ k := by
    intro ε
    simp only [Cube.sgn_not, mul_neg, map_neg, neg_mul, Finset.sum_neg_distrib, hk.neg_pow]
  have h := (Equiv.sum_comp (hinv.toPerm _)
    fun ε ↦ (∑ v, C (c v * Cube.sgn (ε v)) * b v) ^ k).symm
  simp only [Function.Involutive.coe_toPerm, hneg, Finset.sum_neg_distrib] at h
  exact CharZero.eq_neg_self_iff.1 h

private theorem sum_sgn_mul_sgn (v w : Ω) :
    ∑ ε : Ω → Bool, Cube.sgn (ε v) * Cube.sgn (ε w) =
      if v = w then (2 : ℝ) ^ Fintype.card Ω else 0 := by
  have h : ∀ ε : Ω → Bool, Cube.sgn (ε v) * Cube.sgn (ε w) = Cube.chi {v} ε * Cube.chi {w} ε :=
    fun ε ↦ by rw [Cube.chi_singleton, Cube.chi_singleton]
  simp_rw [h]
  rw [Cube.sum_chi_mul_chi]
  simp [Finset.singleton_inj]

private theorem sum_sq (μ : Ω → ℝ) (hμ : ∀ v, 0 ≤ μ v) (b : Ω → MvPolynomial σ ℝ) :
    ∑ ε : Ω → Bool, (∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v) ^ 2 =
      C (2 ^ Fintype.card Ω) * ∑ v, C (μ v) * b v ^ 2 := by
  have h1 : ∀ ε : Ω → Bool, (∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v) ^ 2 =
      ∑ v, ∑ w, C (Real.sqrt (μ v) * Real.sqrt (μ w)) *
        C (Cube.sgn (ε v) * Cube.sgn (ε w)) * (b v * b w) := by
    intro ε
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h2 : ∀ w, ∑ ε : Ω → Bool, C (Real.sqrt (μ v) * Real.sqrt (μ w)) *
      C (Cube.sgn (ε v) * Cube.sgn (ε w)) * (b v * b w) =
        if v = w then C (μ v * 2 ^ Fintype.card Ω) * (b v * b v) else 0 := by
    intro w
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_sgn_mul_sgn, ← map_mul]
    split_ifs with hvw
    · subst hvw
      rw [Real.mul_self_sqrt (hμ v)]
    · simp
  rw [Finset.sum_comm]
  simp_rw [h2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_mul]
  ring

private theorem sum_range_even {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ m, Odd m → f m = 0) (s : ℕ) :
    ∑ m ∈ range (2 * s + 1), f m = ∑ l ∈ range (s + 1), f (2 * l) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := s + 1), hf (2 * s + 1) (odd_two_mul_add_one s), add_zero,
      show 2 * s + 1 + 1 = 2 * (s + 1) by ring]

private theorem sum_add_pow {ι : Type*} [Fintype ι] (c : ℝ) (e : MvPolynomial σ ℝ)
    (h : ι → MvPolynomial σ ℝ) (hodd : ∀ k, Odd k → ∑ i, h i ^ k = 0) (s : ℕ) :
    C c * ∑ i, (e + h i) ^ (2 * s) =
      ∑ l ∈ range (s + 1), C (((2 * s).choose (2 * l) : ℝ) * c) *
        ∑ i, (e ^ (s - l) * h i ^ l) ^ 2 := by
  have h1 : ∑ i, (e + h i) ^ (2 * s) = ∑ m ∈ range (2 * s + 1),
      (∑ i, h i ^ m) * e ^ (2 * s - m) * ((2 * s).choose m : MvPolynomial σ ℝ) := by
    simp_rw [add_comm e, add_pow, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h1, sum_range_even _ (fun m hm ↦ by rw [hodd m hm, zero_mul, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl : l ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have h2 : ∀ i, (e ^ (s - l) * h i ^ l) ^ 2 = e ^ (2 * s - 2 * l) * h i ^ (2 * l) := by
    intro i
    rw [mul_pow, ← pow_mul, ← pow_mul, show (s - l) * 2 = 2 * s - 2 * l by omega, mul_comm l]
  simp_rw [h2, ← Finset.mul_sum, map_mul, map_natCast]
  ring

private theorem isSumSq_sum_sub {T : ℕ → MvPolynomial σ ℝ} {t : ℕ}
    (hT : ∀ l, IsSumSq (T (l + 1 + 1))) {X Y : MvPolynomial σ ℝ} (h0 : T 0 = X) (h1 : T 1 = Y) :
    IsSumSq (∑ l ∈ range (t + 1 + 1), T l - X - Y) := by
  rw [sum_range_succ', sum_range_succ', zero_add, ← h0, ← h1, add_sub_cancel_right,
    add_sub_cancel_right]
  exact IsSumSq.sum fun l _ ↦ hT l

end SignMoments

theorem isSumSq_sign_moment {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : Ω → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (e : MvPolynomial σ ℝ) (b : Ω → MvPolynomial σ ℝ) (s : ℕ) :
    IsSumSq (C ((2 ^ Fintype.card Ω : ℝ)⁻¹) *
        ∑ ε : Ω → Bool, (e + ∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v) ^ (2 * s) -
      e ^ (2 * s) - C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * ∑ v, C (μ v) * b v ^ 2) := by
  have hconst : ∀ p : MvPolynomial σ ℝ,
      C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * ∑ _ε : Ω → Bool, p = p := by
    intro p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      ← mul_assoc, ← map_natCast C, ← map_mul]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), map_one, one_mul]
  rcases s with _ | t
  · simp only [mul_zero, pow_zero]
    rw [hconst]
    simp
  · rw [SignMoments.sum_add_pow _ e
      (fun ε : Ω → Bool ↦ ∑ v, C (Real.sqrt (μ v) * Cube.sgn (ε v)) * b v)
      (fun k hk ↦ SignMoments.sum_pow_odd _ b hk)]
    refine SignMoments.isSumSq_sum_sub (fun l ↦ ?_) ?_ ?_
    · exact (isSumSq_C (by positivity)).mul (IsSumSq.sum_sq _ _)
    · simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero,
        mul_one]
      rw [hconst, ← pow_mul, mul_comm]
    · simp only [mul_one, pow_one, Nat.add_sub_cancel, mul_pow, ← Finset.mul_sum]
      rw [SignMoments.sum_sq μ hμ b, show 2 * (t + 1) - 2 = t * 2 by omega, pow_mul, map_mul]
      have hc : C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * C (2 ^ Fintype.card Ω) =
          (1 : MvPolynomial σ ℝ) := by
        rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
      linear_combination
        (C (((2 * (t + 1)).choose 2 : ℕ) : ℝ) * (e ^ t) ^ 2 * ∑ v, C (μ v) * b v ^ 2) * hc

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Space -/


namespace SoS

open MvPolynomial Finset

structure FinProb (Ω : Type*) [Fintype Ω] where
   
  μ : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ μ ω
  sum_eq_one : ∑ ω, μ ω = 1

namespace Product

variable {ι Ω α σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

noncomputable def op (k : ι → α → Ω → ℝ) (p : ι → α) : MvPolynomial (ι → Ω) ℝ :=
  ∑ w : ι → Ω, C (∏ i, k i (p i) (w i)) * X w

noncomputable def avg [Fintype α] (ν : α → ℝ) (F : (ι → α) → MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ p : ι → α, C (∏ i, ν (p i)) * F p

section Avg

variable [Fintype α] (ν : α → ℝ)

theorem sum_prod_eq_pow : ∑ p : ι → α, ∏ i, ν (p i) = (∑ a, ν a) ^ Fintype.card ι := by
  rw [← Fintype.prod_sum (fun (_ : ι) (a : α) ↦ ν a)]
  simp

theorem avg_add (F G : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ F p + G p) = avg ν F + avg ν G := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (F G : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ F p - G p) = avg ν F - avg ν G := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul_left (c : MvPolynomial σ ℝ) (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ c * F p) = c * avg ν F := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun p _ ↦ by ring

theorem avg_sum {β : Type*} (s : Finset β) (F : β → (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ ∑ b ∈ s, F b p) = ∑ b ∈ s, avg ν (F b) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem isSumSq_avg (hν : ∀ a, 0 ≤ ν a) {F : (ι → α) → MvPolynomial σ ℝ}
    (hF : ∀ p, IsSumSq (F p)) : IsSumSq (avg ν F) :=
  IsSumSq.sum fun p _ ↦ (isSumSq_C (prod_nonneg fun _ _ ↦ hν _)).mul (hF p)

omit [Fintype ι] [Fintype α] in
 
private theorem update_funSplitAt (j : ι) (a b : α) (r : {i // i ≠ j} → α) :
    Function.update ((Equiv.funSplitAt j α).symm (b, r)) j a =
      (Equiv.funSplitAt j α).symm (a, r) := by
  funext i
  by_cases h : i = j
  · subst h
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · simp [Equiv.funSplitAt, Equiv.piSplitAt, h]

omit [Fintype α] in
 
private theorem prod_funSplitAt (j : ι) (a : α) (r : {i // i ≠ j} → α) :
    ∏ i, ν ((Equiv.funSplitAt j α).symm (a, r) i) = ν a * ∏ i : {i // i ≠ j}, ν (r i) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  congr 1
  · simp [Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Fintype.prod_congr _ _ fun i ↦ ?_
    simp [Equiv.funSplitAt, Equiv.piSplitAt, i.2]

private theorem avg_funSplitAt (j : ι) (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν F = ∑ a, ∑ r : {i // i ≠ j} → α,
      C (ν a * ∏ i : {i // i ≠ j}, ν (r i)) * F ((Equiv.funSplitAt j α).symm (a, r)) := by
  rw [avg, ← (Equiv.funSplitAt j α).symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun r _ ↦ by rw [prod_funSplitAt]

theorem avg_update (j : ι) (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun p ↦ ∑ a, C (ν a) * F (Function.update p j a)) = C (∑ a, ν a) * avg ν F := by
  rw [avg_funSplitAt ν j, avg_funSplitAt ν j F]
  simp only [update_funSplitAt]
  calc ∑ a, ∑ r : {i // i ≠ j} → α, C (ν a * ∏ i : {i // i ≠ j}, ν (r i)) *
        ∑ a', C (ν a') * F ((Equiv.funSplitAt j α).symm (a', r))
      = ∑ a, C (ν a) * ∑ r : {i // i ≠ j} → α, ∑ a', C (∏ i : {i // i ≠ j}, ν (r i)) *
          (C (ν a') * F ((Equiv.funSplitAt j α).symm (a', r))) := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun a' _ ↦ ?_
        simp only [map_mul]
        ring
    _ = C (∑ a, ν a) * ∑ r : {i // i ≠ j} → α, ∑ a', C (∏ i : {i // i ≠ j}, ν (r i)) *
          (C (ν a') * F ((Equiv.funSplitAt j α).symm (a', r))) := by
        rw [← sum_mul, ← map_sum]
    _ = _ := by
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun a' _ ↦ sum_congr rfl fun r _ ↦ ?_
        simp only [map_mul]
        ring

end Avg

noncomputable def opRest [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (p : ι → α) (v : Ω) :
    MvPolynomial (ι → Ω) ℝ :=
  ∑ w : ι → Ω, C ((if w j = v then 1 else 0) * ∏ i ∈ univ.erase j, k i (p i) (w i)) * X w

theorem op_split [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (p : ι → α) :
    op k p = ∑ v, C (k j (p j) v) * opRest k j p v := by
  simp only [op, opRest, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← mul_prod_erase univ (fun i ↦ k i (p i) (w i)) (mem_univ j)]
  have e : ∀ v, C (k j (p j) v) * (C ((if w j = v then 1 else 0) *
      ∏ i ∈ univ.erase j, k i (p i) (w i)) * X w) =
      if w j = v then C (k j (p j) (w j) * ∏ i ∈ univ.erase j, k i (p i) (w i)) * X w else 0 :=
    fun v ↦ by
      split_ifs with h
      · subst h
        simp only [one_mul, map_mul]
        ring
      · simp
  rw [sum_congr rfl fun v _ ↦ e v, sum_ite_eq]
  simp

theorem opRest_update [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (p : ι → α) (a : α) (v : Ω) :
    opRest k j (Function.update p j a) v = opRest k j p v := by
  refine sum_congr rfl fun w _ ↦ ?_
  congr 3
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]

theorem opRest_update_kernel [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (kj : α → Ω → ℝ)
    (p : ι → α) (v : Ω) : opRest (Function.update k j kj) j p v = opRest k j p v := by
  refine sum_congr rfl fun w _ ↦ ?_
  congr 3
  exact prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]

theorem op_update_kernel [DecidableEq Ω] (k : ι → α → Ω → ℝ) (j : ι) (kj : α → Ω → ℝ)
    (p : ι → α) :
    op (Function.update k j kj) p = ∑ v, C (kj (p j) v) * opRest k j p v := by
  rw [op_split _ j]
  simp only [Function.update_self, opRest_update_kernel]

theorem aeval_op (k : ι → α → Ω → ℝ) (l : ι → Ω → Ω → ℝ) (p : ι → α) :
    aeval (fun w ↦ op l w) (op k p) = op (fun i a w ↦ ∑ v, k i a v * l i v w) p := by
  simp only [op, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w' _ ↦ ?_
  simp only [← mul_assoc, ← map_mul]
  rw [← sum_mul, ← map_sum]
  congr 2
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun w _ ↦ by rw [prod_mul_distrib]

theorem op_add (k k' : ι → α → Ω → ℝ) (p : ι → α) :
    op (fun i a w ↦ k i a w + k' i a w) p =
      ∑ E : Finset ι, op (fun i ↦ if i ∈ E then k i else k' i) p := by
  simp only [op]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [← sum_mul, ← map_sum, prod_add, powerset_univ]
  congr 2
  refine sum_congr rfl fun E _ ↦ ?_
  simp only [ite_apply]
  rw [prod_ite]
  congr 1
  · exact prod_congr (by ext; simp) fun _ _ ↦ rfl
  · exact prod_congr (by ext; simp) fun _ _ ↦ rfl

theorem op_smul (c : ι → ℝ) (k : ι → α → Ω → ℝ) (p : ι → α) :
    op (fun i a w ↦ c i * k i a w) p = C (∏ i, c i) * op k p := by
  simp only [op, mul_sum, ← mul_assoc, ← map_mul, prod_mul_distrib]

theorem op_eq_zero {k : ι → α → Ω → ℝ} {j : ι} (hj : ∀ a w, k j a w = 0) (p : ι → α) :
    op k p = 0 :=
  sum_eq_zero fun w _ ↦ by rw [prod_eq_zero (mem_univ j) (hj _ _), map_zero, zero_mul]

theorem avg_op_mul_op [Fintype α] (ν : α → ℝ) (k k' : ι → α → Ω → ℝ) :
    avg ν (fun p ↦ op k p * op k' p) =
      ∑ w : ι → Ω, ∑ w' : ι → Ω,
        C (∏ i, ∑ a, ν a * k i a (w i) * k' i a (w' i)) * (X w * X w') := by
  calc avg ν (fun p ↦ op k p * op k' p)
      = ∑ p : ι → α, ∑ w : ι → Ω, ∑ w' : ι → Ω, C ((∏ i, ν (p i)) * (∏ i, k i (p i) (w i)) *
          ∏ i, k' i (p i) (w' i)) * (X w * X w') := by
        simp only [avg, op]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun w _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun w' _ ↦ ?_
        simp only [map_mul]
        ring
    _ = ∑ w : ι → Ω, ∑ w' : ι → Ω, ∑ p : ι → α, C ((∏ i, ν (p i)) * (∏ i, k i (p i) (w i)) *
          ∏ i, k' i (p i) (w' i)) * (X w * X w') := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun w _ ↦ sum_congr rfl fun w' _ ↦ ?_
        rw [← sum_mul, ← map_sum]
        congr 2
        rw [Fintype.prod_sum]
        exact sum_congr rfl fun p _ ↦ by rw [prod_mul_distrib, prod_mul_distrib]

omit [Fintype ι] in
 
private theorem piecewise_piecewise (S : Finset ι) (z y : ι → α) :
    (S.piecewise (S.piecewise z y) (S.piecewise y z), S.piecewise (S.piecewise y z)
      (S.piecewise z y)) = (z, y) := by
  ext i <;> by_cases hi : i ∈ S <;> simp [hi]

theorem avg_avg_piecewise [Fintype α] (ν : α → ℝ) (S : Finset ι)
    (F : (ι → α) → MvPolynomial σ ℝ) :
    avg ν (fun z ↦ avg ν (fun y ↦ F (S.piecewise z y))) =
      C ((∑ a, ν a) ^ Fintype.card ι) * avg ν F := by
  set e : (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) :=
    { toFun := fun zy ↦ (S.piecewise zy.1 zy.2, S.piecewise zy.2 zy.1)
      invFun := fun zy ↦ (S.piecewise zy.1 zy.2, S.piecewise zy.2 zy.1)
      left_inv := fun zy ↦ piecewise_piecewise S zy.1 zy.2
      right_inv := fun zy ↦ piecewise_piecewise S zy.1 zy.2 }
  have hw : ∀ z y : ι → α, (∏ i, ν (z i)) * ∏ i, ν (y i) =
      (∏ i, ν (S.piecewise z y i)) * ∏ i, ν (S.piecewise y z i) := fun z y ↦ by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi, mul_comm]
  calc avg ν (fun z ↦ avg ν (fun y ↦ F (S.piecewise z y)))
      = ∑ zy : (ι → α) × (ι → α), C ((∏ i, ν (zy.1 i)) * ∏ i, ν (zy.2 i)) *
          F (S.piecewise zy.1 zy.2) := by
        simp only [avg, mul_sum, Fintype.sum_prod_type]
        exact sum_congr rfl fun z _ ↦ sum_congr rfl fun y _ ↦ by simp only [map_mul]; ring
    _ = ∑ zy : (ι → α) × (ι → α), C ((∏ i, ν ((e zy).1 i)) * ∏ i, ν ((e zy).2 i)) *
          F (e zy).1 := sum_congr rfl fun zy _ ↦ by rw [hw zy.1 zy.2]; rfl
    _ = ∑ zy : (ι → α) × (ι → α), C ((∏ i, ν (zy.1 i)) * ∏ i, ν (zy.2 i)) * F zy.1 :=
        e.sum_comp (fun zy ↦ C ((∏ i, ν (zy.1 i)) * ∏ i, ν (zy.2 i)) * F zy.1)
    _ = C ((∑ a, ν a) ^ Fintype.card ι) * avg ν F := by
        rw [Fintype.sum_prod_type, avg, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_prod_eq_pow, map_sum, sum_mul]
        refine sum_congr rfl fun y _ ↦ ?_
        simp only [map_mul]
        ring

end Product

namespace FinProb

open Product

variable {Ω ι σ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

omit [DecidableEq Ω] in
 
theorem sum_prod_μ : ∑ y : ι → Ω, ∏ i, P.μ (y i) = 1 := by
  rw [sum_prod_eq_pow, P.sum_eq_one, one_pow]

def kId (a w : Ω) : ℝ := if a = w then 1 else 0

def kAvg (_a w : Ω) : ℝ := P.μ w

def kL (a w : Ω) : ℝ := kId a w - P.μ w

def kT (ρ : ℝ) (a w : Ω) : ℝ := P.kAvg a w + ρ * P.kL a w

noncomputable def expect (F : (ι → Ω) → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := avg P.μ F

noncomputable def noise (ρ : ℝ) (x : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  op (fun _ ↦ P.kT ρ) x

noncomputable def normSq : MvPolynomial (ι → Ω) ℝ := P.expect fun x : ι → Ω ↦ X x ^ 2

noncomputable def restrSq (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun y ↦ X (S.piecewise z y) ^ 2

noncomputable def deriv (S : Finset ι) (x : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  op (fun i ↦ if i ∈ S then P.kL else kId) x

noncomputable def derivSq (S : Finset ι) (z : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun y ↦ P.deriv S (S.piecewise z y) ^ 2

noncomputable def esPart (E : Finset ι) (x : ι → Ω) : MvPolynomial (ι → Ω) ℝ :=
  op (fun i ↦ if i ∈ E then P.kL else P.kAvg) x

noncomputable def esSq (E : Finset ι) : MvPolynomial (ι → Ω) ℝ :=
  P.expect fun x ↦ P.esPart E x ^ 2

omit [Fintype Ω] in
theorem op_kId (x : ι → Ω) [Fintype Ω] : op (fun _ ↦ kId) x = X x := by
  simp only [op, kId, prod_boole]
  rw [sum_eq_single x]
  · simp
  · intro w _ hw
    have h : ¬ ∀ i ∈ univ, x i = w i := fun h ↦ hw (funext fun i ↦ (h i (mem_univ i)).symm)
    simp only [h, ↓reduceIte, map_zero, zero_mul]
  · simp

theorem kId_eq (a w : Ω) : kId a w = P.kAvg a w + P.kL a w := by
  simp only [kAvg, kL]
  ring

theorem X_eq_sum (x : ι → Ω) : (X x : MvPolynomial (ι → Ω) ℝ) = ∑ E : Finset ι, P.esPart E x := by
  rw [← op_kId x, show (fun _ : ι ↦ (kId : Ω → Ω → ℝ)) = fun _ a w ↦ P.kL a w + P.kAvg a w from
    by funext _ a w; rw [P.kId_eq]; ring, op_add]
  rfl

theorem sum_μ_kL (w : Ω) : ∑ a, P.μ a * P.kL a w = 0 := by
  simp only [kL, kId, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, ← sum_mul, P.sum_eq_one, one_mul, sub_self]

theorem sum_μ_kL_kAvg (w w' : Ω) : ∑ a, P.μ a * P.kL a w * P.kAvg a w' = 0 := by
  simp only [kAvg, ← sum_mul, P.sum_μ_kL, zero_mul]

theorem expect_esPart_mul {E E' : Finset ι} (h : E ≠ E') :
    P.expect (fun x ↦ P.esPart E x * P.esPart E' x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (i ∈ E ∧ i ∉ E') ∨ (i ∉ E ∧ i ∈ E') := by
    by_contra hc
    simp only [not_exists, not_or, not_and, not_not] at hc
    exact h (ext fun i ↦ ⟨fun hE ↦ (hc i).1 hE, fun hE' ↦ by_contra fun hE ↦ (hc i).2 hE hE'⟩)
  simp only [expect, esPart]
  rw [avg_op_mul_op]
  refine sum_eq_zero fun w _ ↦ sum_eq_zero fun w' _ ↦ ?_
  rw [prod_eq_zero (mem_univ i), map_zero, zero_mul]
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2, ↓reduceIte]
    exact P.sum_μ_kL_kAvg _ _
  · simp only [h1, h2, ↓reduceIte]
    rw [← P.sum_μ_kL_kAvg (w' i) (w i)]
    exact sum_congr rfl fun a _ ↦ by simp only [kAvg]; ring

theorem expect_sum_esPart_sq (c : Finset ι → ℝ) :
    P.expect (fun x ↦ (∑ E : Finset ι, C (c E) * P.esPart E x) ^ 2) =
      ∑ E : Finset ι, C (c E ^ 2) * P.esSq E := by
  have e : ∀ x : ι → Ω, (∑ E : Finset ι, C (c E) * P.esPart E x) ^ 2 =
      ∑ E : Finset ι, ∑ E' : Finset ι, C (c E * c E') * (P.esPart E x * P.esPart E' x) :=
    fun x ↦ by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun E _ ↦ sum_congr rfl fun E' _ ↦ by simp only [map_mul]; ring
  simp only [expect] at *
  simp only [e, avg_sum, avg_mul_left]
  refine sum_congr rfl fun E _ ↦ ?_
  rw [sum_eq_single E]
  · simp only [esSq, expect, sq]
  · intro E' _ hE'
    have := P.expect_esPart_mul (Ne.symm hE')
    rw [expect] at this
    rw [this, mul_zero]
  · simp

theorem normSq_eq_sum : P.normSq = ∑ E : Finset ι, P.esSq E := by
  have h := P.expect_sum_esPart_sq (ι := ι) (fun _ ↦ 1)
  simp only [map_one, one_mul, one_pow] at h
  rw [normSq, ← h]
  simp only [← P.X_eq_sum]

theorem deriv_eq_sum (S : Finset ι) (x : ι → Ω) :
    P.deriv S x = ∑ E : Finset ι, C (if S ⊆ E then 1 else 0) * P.esPart E x := by
  rw [deriv, show (fun i ↦ if i ∈ S then P.kL else kId) =
      fun i a w ↦ P.kL a w + (if i ∈ S then 0 else P.kAvg a w) from by
    funext i a w
    split_ifs <;> simp [P.kId_eq, add_comm], op_add]
  refine sum_congr rfl fun E _ ↦ ?_
  by_cases hSE : S ⊆ E
  · simp only [hSE, ↓reduceIte, map_one, one_mul, esPart]
    congr 1
    funext i a w
    by_cases hi : i ∈ E
    · simp [hi]
    · simp [hi, show i ∉ S from fun h ↦ hi (hSE h)]
  · obtain ⟨j, hjS, hjE⟩ := not_subset.1 hSE
    simp only [hSE, ↓reduceIte, map_zero, zero_mul]
    exact op_eq_zero (j := j) (fun a w ↦ by simp [hjS, hjE]) x

theorem expect_derivSq (S : Finset ι) :
    P.expect (fun z ↦ P.derivSq S z) =
      ∑ E : Finset ι, C (if S ⊆ E then 1 else 0) * P.esSq E := by
  have h := avg_avg_piecewise P.μ S (fun x ↦ P.deriv S x ^ 2)
  rw [P.sum_eq_one, one_pow, map_one, one_mul] at h
  simp only [expect, derivSq] at *
  rw [h]
  have h2 := P.expect_sum_esPart_sq (fun E ↦ if S ⊆ E then 1 else 0)
  simp only [expect] at h2
  simp only [P.deriv_eq_sum, h2]
  refine sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> simp

end FinProb

end SoS

end
section
/- SumOfSquares.Toolkit.Inequalities.Muirhead -/


namespace SoS

open MvPolynomial Finset Equiv

open scoped Nat

variable {ι : Type*} [Fintype ι]

def Majorizes (α β : ι → ℕ) : Prop :=
  ∑ i, α i = ∑ i, β i ∧ ∀ c : ℕ, ∑ i, (β i - c) ≤ ∑ i, (α i - c)

namespace Muirhead

variable [DecidableEq ι]

private noncomputable def orbitSum (f : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ σ : Perm ι, rename σ f

private theorem orbitSum_rename (τ : Perm ι) (f : MvPolynomial ι ℝ) :
    orbitSum (rename τ f) = orbitSum f := by
  simp only [orbitSum, rename_rename, ← Perm.coe_mul]
  exact Equiv.sum_comp (Equiv.mulRight τ) fun σ : Perm ι ↦ rename σ f

private theorem sum_rename_add_rename_sub (τ : Perm ι) (A B : MvPolynomial ι ℝ) :
    ∑ σ : Perm ι, rename σ (A + rename τ A - B - rename τ B) = 2 * (orbitSum A - orbitSum B) := by
  have h := orbitSum_rename τ A
  have h' := orbitSum_rename τ B
  simp only [orbitSum] at h h' ⊢
  simp only [map_add, map_sub, sum_add_distrib, sum_sub_distrib, h, h']
  ring

private theorem orbitSum_prod_X_pow (γ : ι → ℕ) :
    orbitSum (∏ i, X i ^ γ i) = ∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^ γ (σ i) := by
  refine (Equiv.sum_comp (Equiv.inv (Perm ι)) _).symm.trans (sum_congr rfl fun σ _ ↦ ?_)
  simp only [Equiv.inv_apply, map_prod, map_pow, rename_X]
  rw [← Equiv.prod_comp σ]
  simp

private theorem prod_eq_mul_mul_prod {M : Type*} [CommMonoid M] {k l : ι} (hkl : k ≠ l)
    (f : ι → M) : ∏ i, f i = f k * f l * ∏ i ∈ (univ.erase k).erase l, f i := by
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.2 ⟨hkl.symm, mem_univ l⟩),
    mul_prod_erase _ _ (mem_univ k)]

private theorem sum_eq_add_add_sum {M : Type*} [AddCommMonoid M] {k l : ι} (hkl : k ≠ l)
    (f : ι → M) : ∑ i, f i = f k + f l + ∑ i ∈ (univ.erase k).erase l, f i := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.2 ⟨hkl.symm, mem_univ l⟩),
    add_sum_erase _ _ (mem_univ k)]

private theorem update_update_eq {α : ι → ℕ} {k l : ι} (u v : ℕ) {i : ι}
    (hi : i ∈ (univ.erase k).erase l) : Function.update (Function.update α k u) l v i = α i := by
  obtain ⟨hil, hi⟩ := mem_erase.1 hi
  rw [Function.update_of_ne hil, Function.update_of_ne (mem_erase.1 hi).1]

private theorem sum_update_update {M : Type*} [AddCommMonoid M] (g : ℕ → M) (α : ι → ℕ) {k l : ι}
    (hkl : k ≠ l) (u v : ℕ) :
    ∑ i, g (Function.update (Function.update α k u) l v i) + (g (α k) + g (α l)) =
      ∑ i, g (α i) + (g u + g v) := by
  rw [sum_eq_add_add_sum hkl, sum_eq_add_add_sum hkl (fun i ↦ g (α i)),
    sum_congr rfl fun i hi ↦ congrArg g (update_update_eq u v hi), Function.update_self,
    Function.update_of_ne hkl, Function.update_self]
  abel

private theorem prod_X_pow_eq {α γ : ι → ℕ} {k l : ι} (hkl : k ≠ l)
    (hγ : ∀ i ∈ (univ.erase k).erase l, γ i = α i) :
    (∏ i, X i ^ γ i : MvPolynomial ι ℝ) =
        X k ^ γ k * X l ^ γ l * ∏ i ∈ (univ.erase k).erase l, X i ^ α i ∧
      rename (swap k l) (∏ i, X i ^ γ i : MvPolynomial ι ℝ) =
        X l ^ γ k * X k ^ γ l * ∏ i ∈ (univ.erase k).erase l, X i ^ α i := by
  have hR : ∏ i ∈ (univ.erase k).erase l, (X i : MvPolynomial ι ℝ) ^ γ i =
      ∏ i ∈ (univ.erase k).erase l, X i ^ α i := prod_congr rfl fun i hi ↦ by rw [hγ i hi]
  refine ⟨by rw [prod_eq_mul_mul_prod hkl, hR], ?_⟩
  simp only [map_prod, map_pow, rename_X]
  rw [prod_eq_mul_mul_prod hkl, swap_apply_left, swap_apply_right, ← hR]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  obtain ⟨hil, hi⟩ := mem_erase.1 hi
  rw [swap_apply_of_ne_of_ne (mem_erase.1 hi).1 hil]

private noncomputable def factor (α : ι → ℕ) (k l : ι) (c : ℕ) : MvPolynomial ι ℝ :=
  (∏ i ∈ (univ.erase k).erase l, X i ^ α i) * (X k * X l) ^ α l *
    ∑ j ∈ range (c + 1), X k ^ j * X l ^ (c + 1 - 1 - j)

private theorem transfer_eq {α : ι → ℕ} {k l : ι} (hkl : k ≠ l) {c : ℕ}
    (hc : α k = α l + c + 2) :
    (∏ i, X i ^ α i : MvPolynomial ι ℝ) + rename (swap k l) (∏ i, X i ^ α i) -
        ∏ i, X i ^ Function.update (Function.update α k (α k - 1)) l (α l + 1) i -
        rename (swap k l)
          (∏ i, X i ^ Function.update (Function.update α k (α k - 1)) l (α l + 1) i) =
      (X k - X l) ^ 2 * factor α k l c := by
  have hk' : Function.update (Function.update α k (α k - 1)) l (α l + 1) k = α l + c + 1 := by
    rw [Function.update_of_ne hkl, Function.update_self]
    omega
  have hl' : Function.update (Function.update α k (α k - 1)) l (α l + 1) l = α l + 1 :=
    Function.update_self _ _ _
  obtain ⟨h₁, h₂⟩ := prod_X_pow_eq (α := α) (γ := α) hkl fun _ _ ↦ rfl
  obtain ⟨h₃, h₄⟩ := prod_X_pow_eq (α := α)
    (γ := Function.update (Function.update α k (α k - 1)) l (α l + 1)) hkl
    fun i hi ↦ update_update_eq _ _ hi
  have hgeom := geom_sum₂_mul (X k : MvPolynomial ι ℝ) (X l) (c + 1)
  rw [h₂, h₁, h₄, h₃, hk', hl', hc, factor]
  linear_combination (-(X k - X l) * (∏ i ∈ (univ.erase k).erase l, X i ^ α i) *
    (X k * X l) ^ α l) * hgeom

private theorem transfer_factor {α : ι → ℕ} {k l : ι} (hkl : k ≠ l) {c : ℕ}
    (hc : α k = α l + c + 2) :
    (∀ m, 0 ≤ (factor α k l c).coeff m) ∧ (factor α k l c).totalDegree ≤ ∑ i, α i - 2 ∧
      coeffNorm1 (factor α k l c) ≤ c + 1 := by
  unfold factor
  have hX : ∀ i, ∀ m, 0 ≤ (X i : MvPolynomial ι ℝ).coeff m := coeff_X_nonneg
  refine ⟨coeff_mul_nonneg (coeff_mul_nonneg
      (coeff_prod_nonneg _ fun i _ ↦ coeff_pow_nonneg (hX i) _)
      (coeff_pow_nonneg (coeff_mul_nonneg (hX k) (hX l)) _))
      (coeff_sum_nonneg _ fun j _ ↦ coeff_mul_nonneg (coeff_pow_nonneg (hX k) _)
        (coeff_pow_nonneg (hX l) _)), ?_, ?_⟩
  · have hR : (∏ i ∈ (univ.erase k).erase l, (X i : MvPolynomial ι ℝ) ^ α i).totalDegree ≤
        ∑ i ∈ (univ.erase k).erase l, α i :=
      (totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ ↦ (totalDegree_X_pow i _).le)
    have hB := totalDegree_pow_le_of_le (α l) (totalDegree_mul_le_of_le
      (totalDegree_X (R := ℝ) k).le (totalDegree_X (R := ℝ) l).le)
    have hS : (∑ j ∈ range (c + 1), (X k : MvPolynomial ι ℝ) ^ j *
        X l ^ (c + 1 - 1 - j)).totalDegree ≤ c :=
      totalDegree_finsetSum_le fun j hj ↦ (totalDegree_mul_le_of_le
        (totalDegree_X_pow k j).le (totalDegree_X_pow l _).le).trans (by
          rw [mem_range] at hj
          omega)
    have hsum := sum_eq_add_add_sum hkl α
    have := totalDegree_mul_le_of_le (totalDegree_mul_le_of_le hR hB) hS
    omega
  · have hR : coeffNorm1 (∏ i ∈ (univ.erase k).erase l, (X i : MvPolynomial ι ℝ) ^ α i) ≤ 1 :=
      (coeffNorm1_prod_le _ _).trans (by simp)
    have hB : coeffNorm1 (((X k : MvPolynomial ι ℝ) * X l) ^ α l) ≤ 1 :=
      (coeffNorm1_pow_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_X k).le
        (coeffNorm1_X l).le) _).trans (by simp)
    have hS := coeffNorm1_sum_le_card_mul (range (c + 1))
      (fun j ↦ (X k : MvPolynomial ι ℝ) ^ j * X l ^ (c + 1 - 1 - j)) (b := 1) fun j _ ↦
        (coeffNorm1_mul_le_of_le (coeffNorm1_X_pow k j).le (coeffNorm1_X_pow l _).le).trans
          (by simp)
    have := coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le hR hB) hS
    simpa using this

end Muirhead

namespace Derives

variable [DecidableEq ι]

theorem muirhead_transfer {α : ι → ℕ} {k l : ι} (h : α l + 2 ≤ α k) :
    Derives (System.ineqs (Set.range X)) (∑ i, α i) (min (Fintype.card ι) (∑ i, α i - 2))
      (2 * (Fintype.card ι)! * ((α k : ℝ) - α l - 1))
      (∑ σ : Perm ι, ∏ i, X i ^ α (σ i) - ∑ σ : Perm ι,
        ∏ i, X i ^ Function.update (Function.update α k (α k - 1)) l (α l + 1) (σ i)) := by
  have hkl : k ≠ l := by rintro rfl; omega
  obtain ⟨c, hc⟩ : ∃ c, α k = α l + c + 2 := ⟨α k - α l - 2, by omega⟩
  obtain ⟨hG, hGd, hGn⟩ := Muirhead.transfer_factor hkl hc
  have hd : 2 ≤ ∑ i, α i := (by omega : 2 ≤ α k).trans
    (single_le_sum (fun i _ ↦ Nat.zero_le (α i)) (mem_univ k))
  have hterm : ∀ σ ∈ (univ : Finset (Perm ι)), Derives (System.ineqs (Set.range X)) (∑ i, α i)
      (min (Fintype.card ι) (∑ i, α i - 2)) (2 * (c + 1))
      (C (1 / 2 : ℝ) * rename σ ((X k - X l) ^ 2 * Muirhead.factor α k l c)) := fun σ _ ↦ by
    have h := (sq_sub_mul_of_coeff_nonneg (σ k) (σ l) (coeff_rename_nonneg σ hG)
      ((totalDegree_rename_le σ _).trans hGd)).C_mul (c := 1 / 2) (by norm_num)
    rw [Nat.sub_add_cancel hd] at h
    refine (h.mono_size ?_).congr (by simp only [map_mul, map_pow, map_sub, rename_X])
    have := (coeffNorm1_rename_le σ _).trans hGn
    linarith
  refine ((sum univ hterm).mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, hc]
    push_cast
    ring
  · have hC : (C (1 / 2 : ℝ) : MvPolynomial ι ℝ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    rw [← mul_sum, ← Muirhead.transfer_eq hkl hc, Muirhead.sum_rename_add_rename_sub,
      Muirhead.orbitSum_prod_X_pow, Muirhead.orbitSum_prod_X_pow]
    linear_combination (∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^ α (σ i) -
      ∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^
        Function.update (Function.update α k (α k - 1)) l (α l + 1) (σ i)) * hC

end Derives

namespace Muirhead

private theorem sum_sub_eq_add_card (γ : ι → ℕ) (c : ℕ) :
    ∑ i, (γ i - c) = ∑ i, (γ i - (c + 1)) + (univ.filter (c < γ ·)).card := by
  rw [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

private theorem sum_sub_add_le {α β : ι → ℕ} {c : ℕ} (h : ∀ i, α i ≠ c + 1)
    (h₁ : ∑ i, (α i - (c + 1)) ≤ ∑ i, (β i - (c + 1))) :
    ∑ i, (α i - c) + ∑ i, (α i - (c + 2)) ≤ ∑ i, (β i - c) + ∑ i, (β i - (c + 2)) := by
  have hα : ∑ i, (α i - c) + ∑ i, (α i - (c + 2)) = 2 * ∑ i, (α i - (c + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by have := h i; omega
  have hβ : 2 * ∑ i, (β i - (c + 1)) ≤ ∑ i, (β i - c) + ∑ i, (β i - (c + 2)) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ by omega
  omega

private theorem sum_sub_one_le {α β : ι → ℕ} (h : ∀ i, α i ≠ 0)
    (h₀ : ∑ i, (α i - 0) ≤ ∑ i, (β i - 0)) : ∑ i, (α i - 1) ≤ ∑ i, (β i - 1) := by
  have hα := sum_sub_eq_add_card α 0
  have hβ := sum_sub_eq_add_card β 0
  rw [zero_add] at hα hβ
  have hc : (univ.filter (0 < α ·)).card = (univ.filter (0 < β ·)).card +
      (univ.filter fun i ↦ ¬0 < β i).card := by
    rw [card_filter_add_card_filter_not, filter_true_of_mem fun i _ ↦ Nat.pos_of_ne_zero (h i)]
  omega

private theorem exists_perm {α β : ι → ℕ} (h : ∀ c, ∑ i, (α i - c) = ∑ i, (β i - c)) :
    ∃ π : Perm ι, ∀ i, β (π i) = α i := by
  have hgt : ∀ c, (univ.filter (c < α ·)).card = (univ.filter (c < β ·)).card := fun c ↦ by
    have := sum_sub_eq_add_card α c
    have := sum_sub_eq_add_card β c
    have := h c
    have := h (c + 1)
    omega
  have hsplit : ∀ (γ : ι → ℕ) (v : ℕ), (univ.filter (v ≤ γ ·)).card =
      (univ.filter (γ · = v)).card + (univ.filter (v < γ ·)).card := fun γ v ↦ by
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  have hcard : ∀ v, Fintype.card {i // α i = v} = Fintype.card {i // β i = v} := fun v ↦ by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hge : (univ.filter (v ≤ α ·)).card = (univ.filter (v ≤ β ·)).card := by
      rcases v with _ | v
      · simp
      · simpa only [Nat.succ_le_iff] using hgt v
    have := hsplit α v
    have := hsplit β v
    have := hgt v
    omega
  exact ⟨Equiv.ofFiberEquiv fun v ↦ Fintype.equivOfCardEq (hcard v),
    fun i ↦ Equiv.ofFiberEquiv_map _ i⟩

variable [DecidableEq ι]

private theorem exists_transfer {α β : ι → ℕ} (h : Majorizes α β) {c₀ : ℕ}
    (hc₀ : ∑ i, (β i - c₀) < ∑ i, (α i - c₀)) :
    ∃ k l, α l + 2 ≤ α k ∧
      Majorizes (Function.update (Function.update α k (α k - 1)) l (α l + 1)) β := by
  have h0 : ∑ i, (α i - 0) = ∑ i, (β i - 0) := by simpa using h.1
  
  have hex : ∃ c, c₀ ≤ c ∧ ∑ i, (α i - c) ≤ ∑ i, (β i - c) := by
    refine ⟨∑ i, α i + c₀, by omega, le_of_eq_of_le (sum_eq_zero fun i _ ↦ ?_) (Nat.zero_le _)⟩
    have := single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (mem_univ i)
    omega
  have ha := Nat.find_spec hex
  have hlt : ∀ c, c₀ ≤ c → c < Nat.find hex → ∑ i, (β i - c) < ∑ i, (α i - c) :=
    fun c h₁ h₂ ↦ by
      have := Nat.find_min hex h₂
      push Not at this
      exact this h₁
  have ha₀ : c₀ < Nat.find hex := lt_of_le_of_ne ha.1 fun e ↦ by rw [← e] at ha; omega
  obtain ⟨k, hk⟩ : ∃ k, α k = Nat.find hex := by
    by_contra hno
    push Not at hno
    obtain ⟨a, ha'⟩ : ∃ a, Nat.find hex = a + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := sum_sub_add_le (c := a) (by rwa [← ha']) (ha' ▸ ha.2)
    have := h.2 (a + 2)
    have := hlt a (by omega) (by omega)
    omega
  
  have hb : ∑ i, (α i - Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀) ≤
      ∑ i, (β i - Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀) :=
    Nat.findGreatest_spec (P := fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) (m := 0)
      (Nat.zero_le _) h0.le
  have hgt : ∀ c, Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀ < c →
      c ≤ c₀ → ∑ i, (β i - c) < ∑ i, (α i - c) := fun c h₁ h₂ ↦
    not_le.1 (Nat.findGreatest_is_greatest (P := fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) h₁ h₂)
  set b := Nat.findGreatest (fun c ↦ ∑ i, (α i - c) ≤ ∑ i, (β i - c)) c₀
  have hb₀ : b < c₀ := lt_of_le_of_ne (Nat.findGreatest_le c₀) fun e ↦ by rw [e] at hb; omega
  obtain ⟨l, hl⟩ : ∃ l, α l = b := by
    by_contra hno
    push Not at hno
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · have := sum_sub_one_le (by rwa [← hb0]) h0.le
      have := hgt 1 (by omega) (by omega)
      omega
    · obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have := sum_sub_add_le (c := b') (by rwa [← hb']) (hb' ▸ hb)
      have := h.2 b'
      have := hgt (b' + 2) (by omega) (by omega)
      omega
  
  have hkl : k ≠ l := by rintro rfl; omega
  refine ⟨k, l, by omega, ?_, fun c ↦ ?_⟩
  · have e := sum_update_update id α hkl (α k - 1) (α l + 1)
    simp only [id] at e
    rw [← h.1]
    omega
  · have e := sum_update_update (· - c) α hkl (α k - 1) (α l + 1)
    have h₁ := h.2 c
    have h₂ : b < c → c < Nat.find hex → ∑ i, (β i - c) < ∑ i, (α i - c) := fun h₃ h₄ ↦
      (le_or_gt c c₀).elim (hgt c h₃) fun h₅ ↦ hlt c h₅.le h₄
    omega

private theorem muirhead_of_sum_sq {β : ι → ℕ} (N : ℕ) : ∀ α : ι → ℕ, ∑ i, α i ^ 2 = N →
    Majorizes α β →
    Derives (System.ineqs (Set.range X)) (∑ i, α i) (min (Fintype.card ι) (∑ i, α i - 2))
      ((Fintype.card ι)! * (∑ i, (α i : ℝ) ^ 2 - ∑ i, (β i : ℝ) ^ 2))
      (∑ σ : Perm ι, ∏ i, X i ^ α (σ i) - ∑ σ : Perm ι, ∏ i, X i ^ β (σ i)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro α hN h
  by_cases hall : ∀ c, ∑ i, (α i - c) = ∑ i, (β i - c)
  · 
    obtain ⟨π, hπ⟩ := exists_perm hall
    have e : ∑ σ : Perm ι, ∏ i, (X i : MvPolynomial ι ℝ) ^ α (σ i) =
        ∑ σ : Perm ι, ∏ i, X i ^ β (σ i) := by
      simp only [← hπ]
      exact Equiv.sum_comp (Equiv.mulLeft π) fun σ ↦ ∏ i, (X i : MvPolynomial ι ℝ) ^ β (σ i)
    have e' : ∑ i, (α i : ℝ) ^ 2 = ∑ i, (β i : ℝ) ^ 2 := by
      simp only [← hπ]
      exact Equiv.sum_comp π fun i ↦ (β i : ℝ) ^ 2
    exact (Derives.zero _ _ _ (by rw [e', sub_self, mul_zero])).congr (by rw [e, sub_self])
  
  push Not at hall
  obtain ⟨c₀, hc₀⟩ := hall
  obtain ⟨k, l, hkl, hα'⟩ := exists_transfer h (lt_of_le_of_ne (h.2 c₀) (Ne.symm hc₀))
  have hk : k ≠ l := by rintro rfl; omega
  have hsq := sum_update_update (· ^ 2) α hk (α k - 1) (α l + 1)
  have hsq' := sum_update_update (fun x : ℕ ↦ (x : ℝ) ^ 2) α hk (α k - 1) (α l + 1)
  set α' := Function.update (Function.update α k (α k - 1)) l (α l + 1)
  have hsum : ∑ i, α' i = ∑ i, α i := hα'.1.trans h.1.symm
  have hlt : ∑ i, α' i ^ 2 < N := by
    obtain ⟨d, hd⟩ : ∃ d, α k = α l + 2 + d := ⟨α k - α l - 2, by omega⟩
    have : (α k - 1) ^ 2 + (α l + 1) ^ 2 + 2 ≤ α k ^ 2 + α l ^ 2 := by
      rw [hd, show α l + 2 + d - 1 = α l + 1 + d by omega]
      nlinarith
    omega
  have h₁ := ih _ hlt α' rfl hα'
  rw [hsum] at h₁
  refine ((Derives.muirhead_transfer hkl).add h₁ |>.mono_size (le_of_eq ?_)).congr (by ring)
  rw [Nat.cast_sub (by omega : 1 ≤ α k)] at hsq'
  push_cast at hsq'
  linear_combination ((Fintype.card ι)! : ℝ) * hsq'

end Muirhead

namespace Derives

variable [DecidableEq ι]

theorem muirhead {α β : ι → ℕ} (h : Majorizes α β) :
    Derives (System.ineqs (Set.range X)) (∑ i, α i) (min (Fintype.card ι) (∑ i, α i - 2))
      ((Fintype.card ι)! * (∑ i, (α i : ℝ) ^ 2 - ∑ i, (β i : ℝ) ^ 2))
      (∑ σ : Perm ι, ∏ i, X i ^ α (σ i) - ∑ σ : Perm ι, ∏ i, X i ^ β (σ i)) :=
  Muirhead.muirhead_of_sum_sq _ α rfl h

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Encoding -/


namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω σ : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinProb Ω)

noncomputable def hw (a : Ω × (Ω → Bool)) : ℝ := P.μ a.1 * (2 ^ Fintype.card Ω : ℝ)⁻¹

def lift (k : Ω → Ω → ℝ) (a : Ω × (Ω → Bool)) (w : Ω) : ℝ := k a.1 w

noncomputable def kEnc (θ : ℝ) (a : Ω × (Ω → Bool)) (w : Ω) : ℝ :=
  P.μ w + θ * ∑ v, Real.sqrt (P.μ v) * Cube.sgn (a.2 v) * P.kL v w

omit [DecidableEq Ω] in
theorem hw_nonneg (a : Ω × (Ω → Bool)) : 0 ≤ P.hw a :=
  mul_nonneg (P.nonneg _) (by positivity)

theorem sum_hw_fst (F : Ω → MvPolynomial σ ℝ) :
    ∑ a : Ω × (Ω → Bool), C (P.hw a) * F a.1 = ∑ x, C (P.μ x) * F x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [hw, map_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  have h : ((2 ^ Fintype.card Ω : ℕ) : MvPolynomial σ ℝ) * C (2 ^ Fintype.card Ω : ℝ)⁻¹ = 1 := by
    rw [← map_natCast C, ← C_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity), C_1]
  linear_combination (C (P.μ x) * F x) * h

theorem sum_hw_snd (H : (Ω → Bool) → MvPolynomial σ ℝ) :
    ∑ a : Ω × (Ω → Bool), C (P.hw a) * H a.2 =
      C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * ∑ ε, H ε := by
  rw [Fintype.sum_prod_type, mul_sum]
  simp only [hw, map_mul, mul_assoc, ← mul_sum]
  rw [← sum_mul, ← map_sum, P.sum_eq_one, C_1, one_mul]

theorem sum_hw : ∑ a : Ω × (Ω → Bool), P.hw a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : Ω, ∑ ε : Ω → Bool, P.hw (x, ε) = P.μ x := fun x ↦ by
    simp only [hw, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
  simp only [h, P.sum_eq_one]

noncomputable def mean (G : Ω → MvPolynomial σ ℝ) : MvPolynomial σ ℝ := ∑ v, C (P.μ v) * G v

theorem sum_kT_mul (ρ : ℝ) (G : Ω → MvPolynomial σ ℝ) (x : Ω) :
    ∑ v, C (P.kT ρ x v) * G v = P.mean G + C ρ * (G x - P.mean G) := by
  simp only [kT, kAvg, kL, kId, mean, map_add, map_mul, map_sub, add_mul, sum_add_distrib]
  simp only [mul_sub, sub_mul, sum_sub_distrib, apply_ite C, map_one, map_zero, ite_mul,
    zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, mul_sum]
  ring_nf

theorem sum_kL_mul (G : Ω → MvPolynomial σ ℝ) (x : Ω) :
    ∑ v, C (P.kL x v) * G v = G x - P.mean G := by
  simp only [kL, kId, mean, map_sub, sub_mul, sum_sub_distrib, apply_ite C, map_one, map_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem sum_kEnc_mul (θ : ℝ) (G : Ω → MvPolynomial σ ℝ) (ε : Ω → Bool) (x : Ω) :
    ∑ v, C (P.kEnc θ (x, ε) v) * G v = P.mean G +
      C θ * ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (ε v)) * (G v - P.mean G) := by
  have h : ∀ v, C (P.kEnc θ (x, ε) v) * G v = C (P.μ v) * G v + C θ *
      ∑ u, C (Real.sqrt (P.μ u) * Cube.sgn (ε u)) * (C (P.kL u v) * G v) := fun v ↦ by
    simp only [kEnc, map_add, map_mul, map_sum, add_mul, mul_sum, sum_mul]
    congr 1
    exact sum_congr rfl fun u _ ↦ by ring
  rw [sum_congr rfl fun v _ ↦ h v, sum_add_distrib, ← mul_sum]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sum, P.sum_kL_mul]

theorem avg_hw {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Ω × (Ω → Bool)) → MvPolynomial σ ℝ) :
    avg P.hw F = P.expect fun x ↦ C (((2 ^ Fintype.card Ω : ℝ)⁻¹) ^ Fintype.card ι) *
      ∑ ε : ι → Ω → Bool, F fun i ↦ (x i, ε i) := by
  rw [avg, ← (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Ω) (fun _ ↦ Ω → Bool)).symm.sum_comp,
    Fintype.sum_prod_type, expect, avg]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun ε _ ↦ ?_
  change C (∏ i, P.hw (x i, ε i)) * F (fun i ↦ (x i, ε i)) = _
  simp only [hw, prod_mul_distrib, prod_const, card_univ, map_mul]
  ring

end FinProb

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Noise -/
 

namespace SoS

open MvPolynomial Finset

namespace Product

variable {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem totalDegree_op_le (k : ι → α → Ω → ℝ) (p : ι → α) : (op k p).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_C_mul_le _ _).trans_eq (totalDegree_X _)

theorem coeffNorm1_op_le (k : ι → α → Ω → ℝ) (p : ι → α) :
    coeffNorm1 (op k p) ≤ ∏ i, ∑ w, |k i (p i) w| := by
  refine (coeffNorm1_sum_le _ _).trans (le_of_eq ?_)
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_prod]

theorem coeffNorm1_op_le_pow (k : ι → α → Ω → ℝ) (p : ι → α) (S : Finset ι) {c : ℝ}
    (hS : ∀ i ∈ S, ∑ w, |k i (p i) w| ≤ c) (hSc : ∀ i ∉ S, ∑ w, |k i (p i) w| ≤ 1) :
    coeffNorm1 (op k p) ≤ c ^ S.card := by
  refine (coeffNorm1_op_le k p).trans ?_
  calc ∏ i, ∑ w, |k i (p i) w| ≤ ∏ i, (if i ∈ S then c else 1) :=
        prod_le_prod (fun i _ ↦ sum_nonneg fun w _ ↦ abs_nonneg _) fun i _ ↦ by
          split_ifs with hi
          · exact hS i hi
          · exact hSc i hi
    _ = c ^ S.card := by rw [prod_ite_mem, univ_inter, prod_const]

omit [DecidableEq ι] in
 
theorem sum_pow_card (x : ℝ) : ∑ S : Finset ι, x ^ S.card = (1 + x) ^ Fintype.card ι := by
  have h := Fintype.sum_pow_mul_eq_add_pow ι x 1
  simp only [one_pow, mul_one] at h
  rw [h, add_comm]

end Product

namespace FinProb

open Product

variable {Ω ι σ τ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

theorem sum_kT_mul_kT (a b : ℝ) (x w : Ω) :
    ∑ v, P.kT a x v * P.kT b v w = P.kT (a * b) x w := by
  simp only [kT, kAvg, kL, kId, mul_add, add_mul, sum_add_distrib, mul_sub, sub_mul,
    sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, ↓reduceIte, ← sum_mul, ← mul_sum, P.sum_eq_one]
  ring

theorem aeval_noise (ρ η : ℝ) (x : ι → Ω) :
    aeval (fun w ↦ P.noise η w) (P.noise ρ x) = P.noise (ρ * η) x := by
  unfold noise
  rw [aeval_op]
  congr 1
  funext i a w
  exact P.sum_kT_mul_kT ρ η a w

omit [DecidableEq Ω] in
 
theorem aeval_expect (φ : σ → MvPolynomial τ ℝ) (F : (ι → Ω) → MvPolynomial σ ℝ) :
    aeval φ (P.expect F) = P.expect (fun x ↦ aeval φ (F x)) := by
  simp only [expect, avg, map_sum, map_mul, aeval_C, algebraMap_eq]

omit [DecidableEq Ω] in
theorem totalDegree_expect_le {F : (ι → Ω) → MvPolynomial σ ℝ} {d : ℕ}
    (h : ∀ x, (F x).totalDegree ≤ d) : (P.expect F).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun x _ ↦ (totalDegree_C_mul_le _ _).trans (h x)

omit [DecidableEq Ω] in
theorem coeffNorm1_expect_le {F : (ι → Ω) → MvPolynomial σ ℝ} {Z : ℝ}
    (h : ∀ x, coeffNorm1 (F x) ≤ Z) : coeffNorm1 (P.expect F) ≤ Z := by
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ x : ι → Ω, coeffNorm1 (C (∏ i, P.μ (x i)) * F x)
      ≤ ∑ x : ι → Ω, (∏ i, P.μ (x i)) * Z := sum_le_sum fun x _ ↦ by
        rw [coeffNorm1_C_mul, abs_of_nonneg (prod_nonneg fun i _ ↦ P.nonneg _)]
        exact mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun i _ ↦ P.nonneg _)
    _ = Z := by rw [← sum_mul, P.sum_prod_μ, one_mul]

theorem sum_abs_kT {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : Ω) : ∑ w, |P.kT ρ x w| = 1 := by
  have hnn : ∀ w, 0 ≤ P.kT ρ x w := fun w ↦ by
    simp only [kT, kAvg, kL, kId]
    split_ifs <;> nlinarith [P.nonneg w]
  simp only [abs_of_nonneg (hnn _)]
  simp only [kT, kAvg, kL, kId, sum_add_distrib, mul_sub, sum_sub_distrib,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum, P.sum_eq_one]
  ring

theorem coeffNorm1_noise_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : ι → Ω) :
    coeffNorm1 (P.noise ρ x) ≤ 1 :=
  (coeffNorm1_op_le _ _).trans (le_of_eq (by simp [P.sum_abs_kT h0 h1]))

omit [DecidableEq Ω] in
theorem isSumSq_normSq : IsSumSq (P.normSq (ι := ι)) :=
  isSumSq_avg _ P.nonneg fun _ ↦ IsSumSq.sq _

theorem isSumSq_esSq (E : Finset ι) : IsSumSq (P.esSq E) :=
  isSumSq_avg _ P.nonneg fun _ ↦ IsSumSq.sq _

theorem isSumSq_derivSq (S : Finset ι) (z : ι → Ω) : IsSumSq (P.derivSq S z) :=
  isSumSq_avg _ P.nonneg fun _ ↦ IsSumSq.sq _

theorem totalDegree_noise_le (ρ : ℝ) (x : ι → Ω) : (P.noise ρ x).totalDegree ≤ 1 :=
  totalDegree_op_le _ x

theorem totalDegree_deriv_le (S : Finset ι) (x : ι → Ω) : (P.deriv S x).totalDegree ≤ 1 :=
  totalDegree_op_le _ x

omit [DecidableEq Ω] in
theorem totalDegree_normSq_le : (P.normSq (ι := ι)).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun x ↦ (totalDegree_X_pow x 2).le

theorem totalDegree_esSq_le (E : Finset ι) : (P.esSq E).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun x ↦ totalDegree_pow_le_of_le 2 (totalDegree_op_le _ x)

theorem totalDegree_derivSq_le (S : Finset ι) (z : ι → Ω) : (P.derivSq S z).totalDegree ≤ 2 :=
  P.totalDegree_expect_le fun _ ↦ totalDegree_pow_le_of_le 2 (P.totalDegree_deriv_le S _)

theorem totalDegree_derivSq_noise_le (η : ℝ) (S : Finset ι) (z : ι → Ω) :
    (aeval (fun w ↦ P.noise η w) (P.derivSq S z)).totalDegree ≤ 2 := by
  rw [derivSq, P.aeval_expect]
  refine P.totalDegree_expect_le fun y ↦ ?_
  rw [map_pow, deriv]
  unfold noise
  rw [aeval_op]
  exact totalDegree_pow_le_of_le 2 (totalDegree_op_le _ _)

theorem sum_abs_kId (a : Ω) : ∑ w, |(kId a w : ℝ)| = 1 := by
  simp only [kId, apply_ite abs, abs_one, abs_zero, sum_ite_eq, mem_univ, ↓reduceIte]

omit [DecidableEq Ω] in
theorem sum_abs_kAvg (a : Ω) : ∑ w, |P.kAvg a w| = 1 := by
  simp only [kAvg, abs_of_nonneg (P.nonneg _), P.sum_eq_one]

theorem sum_abs_kL_le (a : Ω) : ∑ w, |P.kL a w| ≤ 2 :=
  calc ∑ w, |P.kL a w| ≤ ∑ w, (|kId a w| + |P.kAvg a w|) := sum_le_sum fun w _ ↦ abs_sub _ _
    _ = 2 := by rw [sum_add_distrib, sum_abs_kId, P.sum_abs_kAvg]; norm_num

theorem sum_kL_mul_kT (ρ : ℝ) (a w : Ω) : ∑ v, P.kL a v * P.kT ρ v w = ρ * P.kL a w := by
  have h : ∀ v, P.kL a v * P.kT ρ v w = P.kT 1 a v * P.kT ρ v w - P.kT 0 a v * P.kT ρ v w :=
    fun v ↦ by simp only [kT, kAvg]; ring
  rw [sum_congr rfl fun v _ ↦ h v, sum_sub_distrib, P.sum_kT_mul_kT, P.sum_kT_mul_kT]
  simp only [kT, kAvg]
  ring

omit [DecidableEq Ω] in
theorem coeffNorm1_normSq_le : coeffNorm1 (P.normSq (ι := ι)) ≤ 1 :=
  P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_X_pow _ 2).le

theorem coeffNorm1_deriv_le (S : Finset ι) (x : ι → Ω) : coeffNorm1 (P.deriv S x) ≤ 2 ^ S.card :=
  coeffNorm1_op_le_pow _ x S (fun i hi ↦ by simp only [hi, ↓reduceIte]; exact P.sum_abs_kL_le _)
    fun i hi ↦ by simp only [hi, ↓reduceIte]; exact (sum_abs_kId _).le

theorem coeffNorm1_esPart_le (E : Finset ι) (x : ι → Ω) :
    coeffNorm1 (P.esPart E x) ≤ 2 ^ E.card :=
  coeffNorm1_op_le_pow _ x E (fun i hi ↦ by simp only [hi, ↓reduceIte]; exact P.sum_abs_kL_le _)
    fun i hi ↦ by simp only [hi, ↓reduceIte]; exact (P.sum_abs_kAvg _).le

theorem coeffNorm1_derivSq_le (S : Finset ι) (z : ι → Ω) :
    coeffNorm1 (P.derivSq S z) ≤ 4 ^ S.card :=
  P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_pow_le_of_le (P.coeffNorm1_deriv_le S _) 2).trans_eq
    (by rw [pow_right_comm]; norm_num)

theorem coeffNorm1_esSq_le (E : Finset ι) : coeffNorm1 (P.esSq E) ≤ 4 ^ E.card :=
  P.coeffNorm1_expect_le fun _ ↦ (coeffNorm1_pow_le_of_le (P.coeffNorm1_esPart_le E _) 2).trans_eq
    (by rw [pow_right_comm]; norm_num)

theorem coeffNorm1_deriv_noise_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (S : Finset ι)
    (x : ι → Ω) : coeffNorm1 (aeval (fun w ↦ P.noise η w) (P.deriv S x)) ≤ (2 * η) ^ S.card := by
  rw [deriv]
  unfold noise
  rw [aeval_op]
  refine coeffNorm1_op_le_pow _ x S (fun i hi ↦ ?_) fun i hi ↦ ?_
  · simp only [hi, ↓reduceIte, P.sum_kL_mul_kT, abs_mul, abs_of_nonneg h0, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left (P.sum_abs_kL_le (x i)) h0]
  · simp only [hi, ↓reduceIte, kId, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ]
    exact (P.sum_abs_kT h0 h1 _).le

theorem coeffNorm1_derivSq_noise_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (S : Finset ι)
    (z : ι → Ω) :
    coeffNorm1 (aeval (fun w ↦ P.noise η w) (P.derivSq S z)) ≤ (4 * η ^ 2) ^ S.card := by
  rw [derivSq, P.aeval_expect]
  refine P.coeffNorm1_expect_le fun y ↦ ?_
  rw [map_pow]
  exact (coeffNorm1_pow_le_of_le (P.coeffNorm1_deriv_noise_le h0 h1 S _) 2).trans_eq
    (by rw [pow_right_comm]; ring)

end FinProb

end SoS

end
section
/- SumOfSquares.Toolkit.Inequalities.Maclaurin -/
 

namespace SoS

open MvPolynomial Finset

namespace Maclaurin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_exchange {M : Type*} [AddCommMonoid M] (S : Finset ι) (k : ℕ)
    (f : Finset ι → ι → ι → M) :
    ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S, f T a b =
      ∑ T ∈ powersetCard k univ, ∑ a ∈ S ∩ T, ∑ b ∈ univ \ (S ∪ T),
        f (insert b (T.erase a)) a b := by
  rw [sum_sigma', sum_sigma', sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨⟨insert x.1.2 (x.1.1.erase x.2), x.1.2⟩, x.2⟩)
    (fun x ↦ ⟨⟨insert x.2 (x.1.1.erase x.1.2), x.1.2⟩, x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨T, a⟩, b⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_inter,
      mem_union, mem_univ] at h ⊢
  · obtain ⟨⟨hT, haS, haT⟩, hbT, hbS⟩ := h
    have hab : b ≠ a := fun e ↦ hbS (e ▸ haS)
    refine ⟨⟨?_, haS, mem_insert_self _ _⟩, ?_⟩
    · rw [card_insert_of_notMem fun h ↦ haT (mem_of_mem_erase h), card_erase_of_mem hbT, hT]
      have : 0 < k := hT ▸ card_pos.2 ⟨b, hbT⟩
      omega
    · rw [mem_insert, mem_erase]
      tauto
  · obtain ⟨⟨hT, haS, haT⟩, hb⟩ := h
    have hab : a ≠ b := fun e ↦ hb (Or.inl (e ▸ haS))
    refine ⟨⟨?_, haS, ?_⟩, mem_insert_self _ _, fun h ↦ hb (Or.inl h)⟩
    · rw [card_insert_of_notMem fun h ↦ hb (Or.inr (mem_of_mem_erase h)),
        card_erase_of_mem haT, hT]
      have : 0 < k := hT ▸ card_pos.2 ⟨a, haT⟩
      omega
    · rw [mem_insert, mem_erase]
      tauto
  · obtain ⟨⟨-, -, haT⟩, hbT, -⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    rw [erase_insert fun h ↦ haT (mem_of_mem_erase h), insert_erase hbT]
  · obtain ⟨⟨-, -, haT⟩, hb⟩ := h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    rw [erase_insert fun h ↦ hb (Or.inr (mem_of_mem_erase h)), insert_erase haT]
  · obtain ⟨⟨-, -, haT⟩, hbT, -⟩ := h
    rw [erase_insert fun h ↦ haT (mem_of_mem_erase h), insert_erase hbT]

omit [Fintype ι] in

private theorem sq_sub_mul_prod_erase {S T : Finset ι} {a b : ι} (ha : a ∈ S \ T)
    (hb : b ∈ T \ S) :
    (X a - X b) ^ 2 * ((∏ j ∈ S.erase a, X j) * ∏ j ∈ T.erase b, X j : MvPolynomial ι ℝ) =
      (∏ j ∈ S, X j) * ∏ j ∈ insert a (T.erase b), X j +
        (∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, X j -
          2 * ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  rw [mem_sdiff] at ha hb
  rw [prod_insert fun h ↦ ha.2 (mem_of_mem_erase h), prod_insert fun h ↦ hb.2 (mem_of_mem_erase h),
    ← mul_prod_erase S (fun j ↦ (X j : MvPolynomial ι ℝ)) ha.1,
    ← mul_prod_erase T (fun j ↦ (X j : MvPolynomial ι ℝ)) hb.1]
  ring

private theorem sum_exchange_left (S : Finset ι) (k : ℕ) (u : ℕ → ℝ) :
    ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S,
        C (u #(S ∩ T)) * ((∏ j ∈ S, X j) * ∏ j ∈ insert a (T.erase b), X j) =
      ∑ T ∈ powersetCard k univ, C (#(S ∩ T) * (#(univ \ (S ∪ T)) * u (#(S ∩ T) - 1))) *
        ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  rw [sum_exchange]
  refine sum_congr rfl fun T _ ↦ ?_
  have h : ∀ a ∈ S ∩ T, ∀ b ∈ univ \ (S ∪ T),
      C (u #(S ∩ insert b (T.erase a))) * ((∏ j ∈ S, X j) *
        ∏ j ∈ insert a ((insert b (T.erase a)).erase b), X j) =
      C (u (#(S ∩ T) - 1)) * ((∏ j ∈ S, (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T, X j) := by
    intro a ha b hb
    simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or] at hb
    rw [inter_insert_of_notMem hb.1, inter_erase, card_erase_of_mem ha,
      erase_insert fun h ↦ hb.2 (mem_of_mem_erase h), insert_erase (mem_inter.1 ha).2]
  rw [sum_congr rfl fun a ha ↦ sum_congr rfl (h a ha),
    sum_congr rfl fun _ _ ↦ sum_const_C_mul _ _ _, sum_const_C_mul]

private theorem sum_exchange_right (T : Finset ι) (i : ℕ) (u : ℕ → ℝ) :
    ∑ S ∈ powersetCard i univ, ∑ b ∈ T \ S, ∑ a ∈ S \ T,
        C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, X j) =
      ∑ S ∈ powersetCard i univ, C (#(S ∩ T) * (#(univ \ (S ∪ T)) * u (#(S ∩ T) - 1))) *
        ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  rw [sum_exchange T i fun S b a ↦
    C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T, X j)]
  refine sum_congr rfl fun S _ ↦ ?_
  have h : ∀ b ∈ T ∩ S, ∀ a ∈ univ \ (T ∪ S),
      C (u #(insert a (S.erase b) ∩ T)) * ((∏ j ∈ insert b ((insert a (S.erase b)).erase a),
        X j) * ∏ j ∈ T, X j) =
      C (u (#(S ∩ T) - 1)) * ((∏ j ∈ S, (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T, X j) := by
    intro b hb a ha
    simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or] at ha
    rw [inter_comm] at hb
    rw [insert_inter_of_notMem ha.1, erase_inter, card_erase_of_mem hb,
      erase_insert fun h ↦ ha.2 (mem_of_mem_erase h), insert_erase (mem_inter.1 hb).1]
  rw [sum_congr rfl fun b hb ↦ sum_congr rfl (h b hb),
    sum_congr rfl fun _ _ ↦ sum_const_C_mul _ _ _, sum_const_C_mul, inter_comm T S, union_comm T S]

private noncomputable def lam (n i k : ℕ) : ℝ :=
  ((k : ℝ) - i + 1) / (2 * i * ((n : ℝ) - k) * n.choose i * n.choose k)

private noncomputable def wt (n i k t : ℕ) : ℝ := lam n i k / ((k : ℝ) - t)

private theorem mul_wt_sub_one (n i k t : ℕ) :
    (t : ℝ) * wt n i k (t - 1) = t * (lam n i k / (k + 1 - t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [wt, Nat.cast_sub ht, Nat.cast_one]
    ring_nf

private theorem mul_mul_wt {n i k t : ℕ} (hik : i ≤ k) (ht : t ≤ i) :
    ((i : ℝ) - t) * (((k : ℝ) - t) * wt n i k t) = ((i : ℝ) - t) * lam n i k := by
  rcases eq_or_lt_of_le (ht.trans hik) with htk | htk
  · have : i = t := le_antisymm (htk ▸ hik) ht
    simp [this]
  · have : (k : ℝ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast htk.ne')
    rw [wt]
    field_simp

private theorem kernel_eq {n i k t : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k < n) (ht : t ≤ i) :
    (n.choose i : ℝ)⁻¹ * (n.choose k : ℝ)⁻¹ -
        (n.choose (i - 1) : ℝ)⁻¹ * (n.choose (k + 1) : ℝ)⁻¹ *
          ((((i - 1 : ℕ) : ℝ) + 1 - t) / ((k : ℝ) + 1 - t)) =
      2 * ((t : ℝ) * (((n : ℝ) - (i + k - t)) * wt n i k (t - 1))) -
        ((i : ℝ) - t) * (((k : ℝ) - t) * (2 * wt n i k t)) := by
  have h₁ : ((t : ℝ) * (((n : ℝ) - (i + k - t)) * wt n i k (t - 1))) =
      (n - (i + k - t)) * (t * (lam n i k / (k + 1 - t))) := by
    rw [← mul_wt_sub_one]
    ring
  have h₂ : ((i : ℝ) - t) * (((k : ℝ) - t) * (2 * wt n i k t)) = 2 * (((i : ℝ) - t) * lam n i k) :=
    by rw [← mul_mul_wt hik ht]; ring
  rw [h₁, h₂, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]
  have hci := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (i - 1))
  have hck := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
  rw [Nat.sub_add_cancel hi] at hci
  push_cast [Nat.cast_sub (by omega : i - 1 ≤ n), Nat.cast_sub (by omega : k ≤ n),
    Nat.cast_sub hi] at hci hck
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have ht' : (t : ℝ) ≤ i := by exact_mod_cast ht
  have hA : (n.choose (i - 1) : ℝ) = n.choose i * i / (n - (i - 1)) := by
    rw [eq_div_iff (by linarith)]
    exact hci.symm
  have hB : (n.choose (k + 1) : ℝ) = n.choose k * (n - k) / (k + 1) := by
    rw [eq_div_iff (by linarith)]
    exact hck
  have hni : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have d₁ : (k : ℝ) + 1 - t ≠ 0 := by linarith
  have d₂ : (n : ℝ) - k ≠ 0 := by linarith
  have d₃ : (n : ℝ) - (i - 1) ≠ 0 := by linarith
  have d₄ : (i : ℝ) ≠ 0 := by linarith
  have d₅ : (k : ℝ) + 1 ≠ 0 := by linarith
  rw [lam, hA, hB]
  field_simp
  ring

private noncomputable def cert (i k : ℕ) : MvPolynomial ι ℝ :=
  ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S,
    C (wt (Fintype.card ι) i k #(S ∩ T)) *
      ((X a - X b) ^ 2 * ((∏ j ∈ S.erase a, X j) * ∏ j ∈ T.erase b, X j))

private theorem cert_eq (i k : ℕ) :
    cert (ι := ι) i k = ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
      C (2 * (#(S ∩ T) * (#(univ \ (S ∪ T)) * wt (Fintype.card ι) i k (#(S ∩ T) - 1))) -
        #(S \ T) * (#(T \ S) * (2 * wt (Fintype.card ι) i k #(S ∩ T)))) *
          ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
  set u := wt (Fintype.card ι) i k
  have e : cert (ι := ι) i k = ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
      ∑ a ∈ S \ T, ∑ b ∈ T \ S,
        (C (u #(S ∩ T)) * ((∏ j ∈ S, X j) * ∏ j ∈ insert a (T.erase b), X j) +
          C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, X j) -
          C (2 * u #(S ∩ T)) * ((∏ j ∈ S, X j) * ∏ j ∈ T, X j)) :=
    sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ sum_congr rfl fun a ha ↦
      sum_congr rfl fun b hb ↦ by
        rw [sq_sub_mul_prod_erase ha hb, map_mul, map_ofNat]
        ring
  have hB : ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ, ∑ a ∈ S \ T, ∑ b ∈ T \ S,
      C (u #(S ∩ T)) * ((∏ j ∈ insert b (S.erase a), X j) * ∏ j ∈ T, (X j : MvPolynomial ι ℝ)) =
      ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
        C (#(S ∩ T) * (#(univ \ (S ∪ T)) * u (#(S ∩ T) - 1))) *
          ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) := by
    rw [sum_comm, sum_congr rfl fun T _ ↦ sum_congr rfl fun S _ ↦ sum_comm,
      sum_congr rfl fun T _ ↦ sum_exchange_right T i u]
    exact sum_comm
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_congr rfl fun S _ ↦ sum_exchange_left S k u, hB]
  simp only [sum_const_C_mul]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← add_mul, ← sub_mul, ← map_add, ← map_sub]
  congr 2
  ring

omit [Fintype ι] in
 
private theorem card_sdiff_eq {S T : Finset ι} {i : ℕ} (hS : #S = i) :
    (#(S \ T) : ℝ) = i - #(S ∩ T) := by
  rw [card_sdiff, inter_comm, hS, Nat.cast_sub (hS ▸ card_le_card inter_subset_left)]

private theorem card_compl_union_eq {S T : Finset ι} {i k : ℕ} (hS : #S = i) (hT : #T = k) :
    (#(univ \ (S ∪ T)) : ℝ) = Fintype.card ι - (i + k - #(S ∩ T)) := by
  have h : (#(S ∪ T) : ℝ) + #(S ∩ T) = i + k := by
    rw [← hS, ← hT]
    exact_mod_cast card_union_add_card_inter S T
  rw [card_univ_sdiff, Nat.cast_sub (card_le_univ _)]
  linarith

private theorem esymm_sub_eq_cert {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hkn : k < Fintype.card ι) :
    C ((Fintype.card ι).choose i : ℝ)⁻¹ * esymm ι ℝ i *
        (C ((Fintype.card ι).choose k : ℝ)⁻¹ * esymm ι ℝ k) -
      C ((Fintype.card ι).choose (i - 1) : ℝ)⁻¹ * esymm ι ℝ (i - 1) *
        (C ((Fintype.card ι).choose (k + 1) : ℝ)⁻¹ * esymm ι ℝ (k + 1)) = cert i k := by
  have h₁ := Newton.esymm_mul_esymm (ι := ι) (m := i - 1) (l := k) (by omega)
  rw [Nat.sub_add_cancel hi] at h₁
  have h₂ : ∀ (a b : ℝ) (p p' : MvPolynomial ι ℝ), C a * p * (C b * p') = C (a * b) * (p * p') :=
    fun a b p p' ↦ by rw [C_mul]; ring
  rw [h₂, h₂, h₁, esymm, esymm, sum_mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, cert_eq]
  refine sum_congr rfl fun S hS ↦ ?_
  simp only [mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [mem_powersetCard] at hS hT
  have ht : #(S ∩ T) ≤ i := hS.2 ▸ card_le_card inter_subset_left
  rw [show ∀ (a b c : ℝ) (P : MvPolynomial ι ℝ), C a * P - C b * (C c * P) = C (a - b * c) * P
    from fun a b c P ↦ by rw [map_sub, map_mul]; ring]
  congr 2
  rw [card_sdiff_eq hS.2, card_sdiff_eq (S := T) hT.2, inter_comm T S,
    card_compl_union_eq hS.2 hT.2]
  exact kernel_eq hi hik hkn ht

private theorem derives_cert {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k < Fintype.card ι) :
    Derives (System.ineqs (Set.range X)) (i + k) (min (Fintype.card ι) (i + k - 2))
      (2 * ((k : ℝ) - i + 1)) (cert (ι := ι) i k) := by
  set n := Fintype.card ι
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have hlam : 0 ≤ lam n i k := div_nonneg (by linarith) (by
    have : (0 : ℝ) ≤ n - k := by linarith
    positivity)
  have hterm : ∀ S ∈ powersetCard i (univ : Finset ι), ∀ T ∈ powersetCard k univ, ∀ a ∈ S \ T,
      ∀ b ∈ T \ S, Derives (System.ineqs (Set.range X)) (i + k) (min n (i + k - 2))
        (4 * wt n i k #(S ∩ T)) (C (wt n i k #(S ∩ T)) *
          ((X a - X b) ^ 2 * ((∏ j ∈ S.erase a, X j) * ∏ j ∈ T.erase b, X j))) := by
    intro S hS T hT a ha b hb
    rw [mem_powersetCard] at hS hT
    have hX : ∀ j, ∀ m, 0 ≤ (X j : MvPolynomial ι ℝ).coeff m := coeff_X_nonneg
    have hg := coeff_mul_nonneg (coeff_prod_nonneg (S.erase a) fun j _ ↦ hX j)
      (coeff_prod_nonneg (T.erase b) fun j _ ↦ hX j)
    have hgd := totalDegree_mul_le_of_le (totalDegree_prod_X (R := ℝ) (S.erase a) id).le
      (totalDegree_prod_X (R := ℝ) (T.erase b) id).le
    rw [card_erase_of_mem (mem_sdiff.1 ha).1, card_erase_of_mem (mem_sdiff.1 hb).1, hS.2,
      hT.2] at hgd
    have hgn := coeffNorm1_mul_le_of_le (coeffNorm1_prod_X (S.erase a) id).le
      (coeffNorm1_prod_X (T.erase b) id).le
    simp only [id_eq] at hgd hgn
    have ht : #(S ∩ T) < k := (card_lt_card ((ssubset_iff_of_subset inter_subset_right).2
      ⟨b, (mem_sdiff.1 hb).1, fun h ↦ (mem_sdiff.1 hb).2 (mem_inter.1 h).1⟩)).trans_eq hT.2
    have hw : 0 ≤ wt n i k #(S ∩ T) := div_nonneg hlam (sub_nonneg.2 (by exact_mod_cast ht.le))
    have h := (Derives.sq_sub_mul_of_coeff_nonneg a b hg (k := i + k - 2) (by omega)).C_mul hw
    rw [show i + k - 2 + 2 = i + k by omega] at h
    refine h.mono_size ?_
    have : coeffNorm1 ((∏ j ∈ S.erase a, (X j : MvPolynomial ι ℝ)) * ∏ j ∈ T.erase b, X j) ≤ 1 :=
      by linarith
    nlinarith
  refine (Derives.sum _ fun S hS ↦ Derives.sum _ fun T hT ↦ Derives.sum _ fun a ha ↦
    Derives.sum _ (hterm S hS T hT a ha)).mono_size ?_
  simp only [sum_const, nsmul_eq_mul]
  calc ∑ S ∈ powersetCard i univ, ∑ T ∈ powersetCard k univ,
        (#(S \ T) : ℝ) * (#(T \ S) * (4 * wt n i k #(S ∩ T)))
      ≤ ∑ S ∈ powersetCard i univ, ∑ _T ∈ powersetCard k univ, 4 * (i * lam n i k) :=
        sum_le_sum fun S hS ↦ sum_le_sum fun T hT ↦ by
          rw [mem_powersetCard] at hS hT
          have ht : #(S ∩ T) ≤ i := hS.2 ▸ card_le_card inter_subset_left
          rw [card_sdiff_eq hS.2, card_sdiff_eq (S := T) hT.2, inter_comm T S]
          have := mul_mul_wt (n := n) hik ht
          have : (0 : ℝ) ≤ #(S ∩ T) * lam n i k := mul_nonneg (Nat.cast_nonneg _) hlam
          nlinarith
    _ = n.choose i * n.choose k * (4 * (i * lam n i k)) := by
        simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
        ring
    _ = 2 * (((k : ℝ) - i + 1) / (n - k)) := by
        have hni : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have hnk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
        have : (n : ℝ) - k ≠ 0 := by linarith
        have : (i : ℝ) ≠ 0 := by linarith
        rw [lam]
        field_simp
        ring
    _ ≤ 2 * ((k : ℝ) - i + 1) := by
        gcongr
        exact div_le_self (by linarith) (by linarith)

private noncomputable def mean (j : ℕ) : MvPolynomial ι ℝ :=
  C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j

omit [DecidableEq ι] in
private theorem coeff_mean_nonneg (j : ℕ) (m : ι →₀ ℕ) : 0 ≤ (mean (ι := ι) j).coeff m := by
  unfold mean esymm
  exact coeff_C_mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (coeff_sum_nonneg _ fun S _ ↦ coeff_prod_nonneg S fun i _ ↦ coeff_X_nonneg i) m

omit [DecidableEq ι] in
private theorem totalDegree_mean_le (j : ℕ) : (mean (ι := ι) j).totalDegree ≤ j :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_esymm_le j)

omit [DecidableEq ι] in
private theorem coeffNorm1_mean_le (j : ℕ) : coeffNorm1 (mean (ι := ι) j) ≤ 1 :=
  Newton.coeffNorm1_C_inv_mul_esymm_le j

omit [DecidableEq ι] in

private theorem derives_mean_mul_mean_card {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ Fintype.card ι) :
    Derives (System.ineqs (Set.range X)) (i + Fintype.card ι)
      (min (Fintype.card ι) (i + Fintype.card ι - 2)) 1
      (mean i * mean (Fintype.card ι) : MvPolynomial ι ℝ) := by
  classical
  set n := Fintype.card ι
  have hterm : ∀ S ∈ powersetCard i (univ : Finset ι), Derives (System.ineqs (Set.range X))
      (i + n) (min n (i + n - 2)) 1
      ((∏ j ∈ S, X j) ^ 2 * ∏ j ∈ univ \ S, (X j : MvPolynomial ι ℝ)) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hd : (∏ j ∈ univ \ S, (X j : MvPolynomial ι ℝ)).totalDegree ≤ n - i := by
      have := totalDegree_prod_X (R := ℝ) (univ \ S) id
      simp only [id_eq] at this
      rw [this, card_univ_sdiff, hS.2]
    have h := (Derives.of_coeff_nonneg (coeff_prod_nonneg _ fun j _ ↦ coeff_X_nonneg j) hd).mul_left
      (IsSumSq.sq (∏ j ∈ S, (X j : MvPolynomial ι ℝ)))
    refine ((h.mono ?_ ?_).mono_width ?_)
    · have := totalDegree_pow_le_of_le 2 (totalDegree_prod_X (R := ℝ) S id).le
      simp only [id_eq] at this
      rw [hS.2] at this
      omega
    · rw [coeffNorm1_prod_X, mul_one]
      exact (coeffNorm1_pow_le_of_le (coeffNorm1_prod_X S id).le 2).trans (by norm_num)
    · omega
  have hsum := (Derives.sum _ hterm).C_mul (inv_nonneg.2 (Nat.cast_nonneg (n.choose i)))
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.choose_pos hin).ne')] at hsum
  refine hsum.congr ?_
  have hn : esymm ι ℝ n = ∏ j, X j := by
    rw [esymm, show n = #(univ : Finset ι) from card_univ.symm, powersetCard_self, sum_singleton]
  rw [mean, mean, hn, Nat.choose_self, Nat.cast_one, inv_one, map_one, one_mul, esymm, mul_assoc,
    sum_mul]
  refine congrArg _ (sum_congr rfl fun S _ ↦ ?_)
  rw [← prod_sdiff (subset_univ S)]
  ring

end Maclaurin

namespace Derives

variable {ι : Type*} [Fintype ι]

theorem newton_of_nonneg {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    Derives (System.ineqs (Set.range X)) (i + k) (min (Fintype.card ι) (i + k - 2))
      (2 * ((k : ℝ) - i + 1))
      (C ((Fintype.card ι).choose i : ℝ)⁻¹ * esymm ι ℝ i *
          (C ((Fintype.card ι).choose k : ℝ)⁻¹ * esymm ι ℝ k) -
        C ((Fintype.card ι).choose (i - 1) : ℝ)⁻¹ * esymm ι ℝ (i - 1) *
          (C ((Fintype.card ι).choose (k + 1) : ℝ)⁻¹ * esymm ι ℝ (k + 1))) := by
  classical
  have hik' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have h0 : ∀ j, Fintype.card ι < j →
      (C ((Fintype.card ι).choose j : ℝ)⁻¹ * esymm ι ℝ j : MvPolynomial ι ℝ) = 0 := fun j hj ↦ by
    rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, inv_zero, map_zero, zero_mul]
  rcases lt_trichotomy k (Fintype.card ι) with hkn | hkn | hkn
  · rw [Maclaurin.esymm_sub_eq_cert hi hik hkn]
    exact Maclaurin.derives_cert hi hik hkn
  · 
    subst hkn
    rw [h0 _ (Nat.lt_succ_self _), mul_zero, sub_zero]
    exact (Maclaurin.derives_mean_mul_mean_card hi hik).mono_size (by linarith)
  · 
    rw [h0 k hkn, h0 (k + 1) (by omega), mul_zero, mul_zero, sub_zero]
    exact zero _ _ _ (by linarith)

end Derives

namespace Maclaurin

variable {ι : Type*} [Fintype ι]

private theorem derives_mean_prod (j₁ j₂ j₃ j₄ e₁ e₂ e₃ e₄ : ℕ) :
    Derives (System.ineqs (Set.range X)) (e₁ * j₁ + e₂ * j₂ + e₃ * j₃ + e₄ * j₄)
      (min (Fintype.card ι) (e₁ * j₁ + e₂ * j₂ + e₃ * j₃ + e₄ * j₄)) 1
      (mean j₁ ^ e₁ * mean j₂ ^ e₂ * mean j₃ ^ e₃ * mean j₄ ^ e₄ : MvPolynomial ι ℝ) := by
  have hc := fun j e ↦ coeff_pow_nonneg (coeff_mean_nonneg (ι := ι) j) e
  have hd := fun j e ↦ totalDegree_pow_le_of_le e (totalDegree_mean_le (ι := ι) j)
  have hn := fun j e ↦ coeffNorm1_pow_le_of_le (coeffNorm1_mean_le (ι := ι) j) e
  refine (Derives.of_coeff_nonneg (coeff_mul_nonneg (coeff_mul_nonneg (coeff_mul_nonneg
    (hc j₁ e₁) (hc j₂ e₂)) (hc j₃ e₃)) (hc j₄ e₄)) (totalDegree_mul_le_of_le
    (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (hd j₁ e₁) (hd j₂ e₂)) (hd j₃ e₃))
    (hd j₄ e₄))).mono_size ?_
  have := coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le
    (hn j₁ e₁) (hn j₂ e₂)) (hn j₃ e₃)) (hn j₄ e₄)
  simpa using this

private theorem maclaurin_aux (r l m : ℕ) :
    Derives (System.ineqs (Set.range X)) ((r + l) * (l + m))
      (min (Fintype.card ι) ((r + l) * (l + m) - 2)) (l * m * (l + m))
      (mean (r + l) ^ (l + m) - mean (r + l + m) ^ l * mean r ^ m : MvPolynomial ι ℝ) := by
  rw [← neg_sub, pow_mul_pow_sub_pow_eq_sum]
  simp only [← sum_neg_distrib]
  have hcard : (System.ineqs (Set.range (X : ι → MvPolynomial ι ℝ))).ineq.ncard =
      Fintype.card ι := by
    rw [show (System.ineqs (Set.range (X : ι → MvPolynomial ι ℝ))).ineq = Set.range X from rfl,
      Set.ncard_range_of_injective X_injective, Nat.card_eq_fintype_card]
  have hterm : ∀ a ∈ range l, ∀ b ∈ range m, Derives (System.ineqs (Set.range X))
      ((r + l) * (l + m)) (min (Fintype.card ι) ((r + l) * (l + m) - 2))
      (2 * ((l : ℝ) + b - a))
      (-((mean (r + a) * mean (r + l + b + 1) - mean (r + a + 1) * mean (r + l + b)) *
        (mean (r + a) ^ b * mean (r + a + 1) ^ (m - 1 - b) * mean (r + l + m) ^ (l - 1 - a) *
          mean (r + l) ^ a)) : MvPolynomial ι ℝ) := by
    intro a ha b hb
    rw [mem_range] at ha hb
    obtain ⟨l', rfl⟩ : ∃ l', l = a + 1 + l' := ⟨l - a - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = b + 1 + m' := ⟨m - b - 1, by omega⟩
    rw [show b + 1 + m' - 1 - b = m' by omega, show a + 1 + l' - 1 - a = l' by omega,
      ← neg_mul, neg_sub]
    have hN := Derives.newton_of_nonneg (ι := ι) (i := r + a + 1) (k := r + (a + 1 + l') + b)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hN
    have h := (hN.mul (derives_mean_prod (ι := ι) (r + a) (r + a + 1) (r + (a + 1 + l') +
      (b + 1 + m')) (r + (a + 1 + l')) b m' l' a)).min_ncard (Set.finite_range X)
    rw [hcard] at h
    have hdeg : r + a + 1 + (r + (a + 1 + l') + b) + (b * (r + a) + m' * (r + a + 1) +
        l' * (r + (a + 1 + l') + (b + 1 + m')) + a * (r + (a + 1 + l'))) =
        (r + (a + 1 + l')) * (a + 1 + l' + (b + 1 + m')) := by ring
    rw [hdeg] at h
    refine ((h.mono_width ?_).mono_size ?_).congr ?_
    · rw [← hdeg]
      omega
    · push_cast
      linarith
    · rfl
  exact (Derives.sum (range l) fun a ha ↦ Derives.sum (range m) (hterm a ha)).mono_size
    (le_of_eq (sum_range_sum_range_two_mul l m))

end Maclaurin

namespace Derives

variable {ι : Type*} [Fintype ι]

theorem maclaurin {p q r : ℕ} (hrq : r ≤ q) (hqp : q ≤ p) :
    Derives (System.ineqs (Set.range X)) (q * (p - r)) (min (Fintype.card ι) (q * (p - r) - 2))
      (((p - q) * (q - r) * (p - r) : ℕ) : ℝ)
      ((C ((Fintype.card ι).choose q : ℝ)⁻¹ * esymm ι ℝ q) ^ (p - r) -
        (C ((Fintype.card ι).choose p : ℝ)⁻¹ * esymm ι ℝ p) ^ (q - r) *
          (C ((Fintype.card ι).choose r : ℝ)⁻¹ * esymm ι ℝ r) ^ (p - q)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hqp
  rw [show r + l + m - r = l + m by omega, show r + l - r = l by omega,
    show r + l + m - (r + l) = m by omega]
  refine (Maclaurin.maclaurin_aux r l m).mono_size (le_of_eq ?_)
  push_cast
  ring

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Leaf -/


namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

omit [DecidableEq Ω] in
 
private theorem sum_finset_of_card_le_one {M : Type*} [AddCommMonoid M] (f : Finset Ω → M)
    (hf : ∀ U : Finset Ω, 2 ≤ U.card → f U = 0) : ∑ U, f U = f ∅ + ∑ v, f {v} := by
  classical
  have hsub : insert ∅ (univ.map ⟨singleton, singleton_injective⟩) ⊆
      (univ : Finset (Finset Ω)) := subset_univ _
  rw [← sum_subset hsub, sum_insert, sum_map]
  · rfl
  · simp
  · intro U _ hU
    apply hf
    simp only [mem_insert, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk, not_or,
      not_exists] at hU
    by_contra h
    rcases (by omega : U.card = 0 ∨ U.card = 1) with h0 | h1
    · exact hU.1 (card_eq_zero.1 h0)
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      exact hU.2 a rfl

private noncomputable def cEnc (U : Finset Ω) (w : Ω) : ℝ :=
  if U = ∅ then P.μ w else if U.card = 1 then ∑ v ∈ U, Real.sqrt (P.μ v) * P.kL v w else 0

private noncomputable def kc (S : Finset ι) (x : ι → Ω) (i : ι) (U : Finset Ω) (w : Ω) : ℝ :=
  if i ∈ S then (if U = ∅ then P.kL (x i) w else 0) else P.cEnc U w

private theorem cEnc_of_two_le {U : Finset Ω} (hU : 2 ≤ U.card) (w : Ω) : P.cEnc U w = 0 := by
  have h0 : U ≠ ∅ := fun h ↦ by simp [h] at hU
  have h1 : U.card ≠ 1 := by omega
  simp [cEnc, h0, h1]

private theorem cEnc_singleton (v w : Ω) :
    P.cEnc {v} w = Real.sqrt (P.μ v) * P.kL v w := by
  simp [cEnc]

private theorem kEnc_eq_sum (θ : ℝ) (x : Ω) (ε : Ω → Bool) (w : Ω) :
    P.kEnc θ (x, ε) w = ∑ U : Finset Ω, θ ^ U.card * Cube.chi U ε * P.cEnc U w := by
  rw [sum_finset_of_card_le_one _ fun U hU ↦ by rw [P.cEnc_of_two_le hU, mul_zero]]
  simp only [kEnc, cEnc_singleton, card_empty, pow_zero, Cube.chi_empty, card_singleton,
    pow_one, Cube.chi_singleton, mul_sum]
  simp only [cEnc, ↓reduceIte, one_mul]
  congr 1
  exact sum_congr rfl fun v _ ↦ by ring

omit [Fintype ι] in
 
private theorem kernel_eq_sum (S : Finset ι) (θ : ℝ) (x : ι → Ω) (ε : ι → Ω → Bool) (i : ι)
    (w : Ω) : (if i ∈ S then lift P.kL else P.kEnc θ) (x i, ε i) w =
      ∑ U : Finset Ω, θ ^ U.card * Cube.chi U (ε i) * P.kc S x i U w := by
  by_cases hi : i ∈ S
  · simp [hi, kc, lift, Cube.chi_empty]
  · simp only [hi, ↓reduceIte, kc]
    exact P.kEnc_eq_sum θ (x i) (ε i) w

omit [DecidableEq Ω] in

private theorem op_eq_sum {α β : Type*} [Fintype β] (k : ι → α → Ω → ℝ) (m : ι → β → ℝ)
    (l : ι → β → Ω → ℝ) (p : ι → α) (h : ∀ i w, k i (p i) w = ∑ b, m i b * l i b w) :
    op k p = ∑ b : ι → β, C (∏ i, m i (b i)) * op l b := by
  simp only [op, h, Fintype.prod_sum, prod_mul_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, mul_assoc]

private def blocks : Finset (ι × Ω) ≃ (ι → Finset Ω) where
  toFun T i := univ.filter fun v ↦ (i, v) ∈ T
  invFun U := univ.filter fun q ↦ q.2 ∈ U q.1
  left_inv T := by ext q; simp
  right_inv U := by funext i; ext v; simp

private theorem mem_blocks (T : Finset (ι × Ω)) (i : ι) (v : Ω) :
    v ∈ blocks T i ↔ (i, v) ∈ T := by
  simp [blocks]

private theorem card_eq_sum_blocks (T : Finset (ι × Ω)) : T.card = ∑ i, (blocks T i).card := by
  calc T.card = ∑ q : ι × Ω, if q ∈ T then 1 else 0 := by simp
    _ = ∑ i, ∑ v, if (i, v) ∈ T then 1 else 0 := Fintype.sum_prod_type _
    _ = _ := by simp [blocks]

private theorem chi_eq_prod_blocks (T : Finset (ι × Ω)) (c : ι × Ω → Bool) :
    Cube.chi T c = ∏ i, Cube.chi (blocks T i) (fun v ↦ c (i, v)) := by
  rw [Cube.chi_eq_prod_univ, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Cube.chi_eq_prod_univ]
  simp only [mem_blocks]

private theorem op_leaf_eq (S : Finset ι) (θ : ℝ) (x : ι → Ω) (c : ι × Ω → Bool) :
    op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) (fun i ↦ (x i, fun v ↦ c (i, v))) =
      ∑ T : Finset (ι × Ω), C (θ ^ T.card * Cube.chi T c) * op (P.kc S x) (blocks T) := by
  rw [op_eq_sum _ (fun i U ↦ θ ^ U.card * Cube.chi U (fun v ↦ c (i, v))) (P.kc S x) _
    (fun i w ↦ P.kernel_eq_sum S θ x (fun i v ↦ c (i, v)) i w)]
  refine (Fintype.sum_equiv blocks _ _ fun T ↦ ?_).symm
  congr 2
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, card_eq_sum_blocks, chi_eq_prod_blocks]

private def kd (S : Finset ι) (x : ι → Ω) (i : ι) (a w : Ω) : ℝ :=
  if i ∈ S then P.kL (x i) w else kId a w

private theorem deriv_piecewise (S : Finset ι) (x y : ι → Ω) :
    P.deriv S (S.piecewise x y) = op (P.kd S x) y := by
  refine sum_congr rfl fun w _ ↦ ?_
  congr 2
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [kd, hi]

omit [Fintype ι] in

private theorem sum_kc_mul (S : Finset ι) (x : ι → Ω) (i : ι) (w w' : Ω) :
    ∑ U, 1 * P.kc S x i U w * P.kc S x i U w' =
      ∑ a, P.μ a * P.kd S x i a w * P.kd S x i a w' := by
  by_cases hi : i ∈ S
  · simp [kc, kd, hi, ← sum_mul, P.sum_eq_one]
  · simp only [kc, kd, hi, ↓reduceIte, one_mul]
    rw [sum_finset_of_card_le_one _ fun U hU ↦ by rw [P.cEnc_of_two_le hU, zero_mul]]
    simp only [cEnc_singleton]
    simp only [cEnc, ↓reduceIte]
    have hs : ∀ v, Real.sqrt (P.μ v) * P.kL v w * (Real.sqrt (P.μ v) * P.kL v w') =
        P.μ v * P.kL v w * P.kL v w' := fun v ↦ by
      rw [show Real.sqrt (P.μ v) * P.kL v w * (Real.sqrt (P.μ v) * P.kL v w') =
        (Real.sqrt (P.μ v) * Real.sqrt (P.μ v)) * P.kL v w * P.kL v w' by ring,
        Real.mul_self_sqrt (P.nonneg v)]
    have e1 : ∀ w, ∑ v, P.μ v * kId v w = P.μ w := fun w ↦ by simp [kId]
    have e3 : ∑ v, P.μ v * P.kL v w * P.kL v w' = ∑ v, P.μ v * kId v w * kId v w' -
        P.μ w' * ∑ v, P.μ v * kId v w - P.μ w * ∑ v, P.μ v * kId v w' +
        P.μ w * P.μ w' * ∑ v, P.μ v := by
      simp only [kL, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ ↦ by ring
    rw [sum_congr rfl fun v _ ↦ hs v, e3, e1, e1, P.sum_eq_one]
    have e4 : ∑ v, P.μ v * kId v w * kId v w' = P.μ w * kId w w' := by
      by_cases h : w = w'
      · subst h
        simp [kId]
      · simp [kId, h, Ne.symm h]
    rw [e4]
    ring

private theorem sum_sq_op_kc (S : Finset ι) (x : ι → Ω) :
    ∑ T : Finset (ι × Ω), op (P.kc S x) (blocks T) ^ 2 = P.derivSq S x := by
  refine (blocks.sum_comp (fun U ↦ op (P.kc S x) U ^ 2)).trans ?_
  have h1 : ∑ U : ι → Finset Ω, op (P.kc S x) U ^ 2 =
      avg (fun _ ↦ (1 : ℝ)) (fun U ↦ op (P.kc S x) U * op (P.kc S x) U) := by
    simp [avg, sq]
  rw [h1, avg_op_mul_op, derivSq, expect]
  simp only [P.deriv_piecewise, sq]
  rw [avg_op_mul_op]
  simp only [P.sum_kc_mul]

private theorem isSumSq_point (S : Finset ι) {s : ℕ} {θ : ℝ} (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1)
    (x : ι → Ω) :
    IsSumSq (P.derivSq S x ^ s - C (((2 ^ Fintype.card Ω : ℝ)⁻¹) ^ Fintype.card ι) *
      ∑ ε : ι → Ω → Bool, op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ)
        (fun i ↦ (x i, ε i)) ^ (2 * s)) := by
  have H := Cube.isSumSq_hypercontractive (κ := ι → Ω) hθ
    (fun _ T ↦ op (P.kc S x) (blocks T))
  simp only [prod_const, card_univ, Fintype.card_fin, P.sum_sq_op_kc, ← P.op_leaf_eq,
    ← pow_mul] at H
  have e1 : ((2 ^ Fintype.card Ω : ℝ)⁻¹) ^ Fintype.card ι =
      (2 ^ Fintype.card (ι × Ω) : ℝ)⁻¹ := by
    rw [Fintype.card_prod, inv_pow, ← pow_mul, mul_comm]
  have e2 : ∑ ε : ι → Ω → Bool, op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ)
        (fun i ↦ (x i, ε i)) ^ (2 * s) =
      ∑ c : ι × Ω → Bool, op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ)
        (fun i ↦ (x i, fun v ↦ c (i, v))) ^ (2 * s) :=
    (Fintype.sum_equiv (Equiv.curry ι Ω Bool) _ _ fun c ↦ rfl).symm
  rw [e1, e2]
  exact H

theorem isSumSq_leaf (S : Finset ι) {s : ℕ} {θ : ℝ} (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    IsSumSq (P.expect (fun z ↦ P.derivSq S z ^ s) -
      avg P.hw (fun p : ι → Ω × (Ω → Bool) ↦
        op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p ^ (2 * s))) := by
  rw [P.avg_hw, expect, expect, ← avg_sub]
  exact isSumSq_avg _ P.nonneg fun x ↦ P.isSumSq_point S hθ x

end FinProb

end SoS

end
section
/- SumOfSquares.Toolkit.Inequalities.AMGM -/


namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Derives

private theorem tangent_eq (s a : MvPolynomial σ ℝ) (M : ℕ) :
    (s - a) ^ 2 * ∑ j ∈ range M, C ((j : ℝ) + 1) * (a ^ j * s ^ (M - 1 - j)) =
      s ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial σ ℝ) * a ^ M * s +
        (M : MvPolynomial σ ℝ) * a ^ (M + 1) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_add, pow_one, Nat.cast_one, pow_zero,
      one_mul, Nat.cast_zero, zero_mul, add_zero, sub_self]
  | succ M ih =>
    have h : ∑ j ∈ range M, C ((j : ℝ) + 1) * (a ^ j * s ^ (M + 1 - 1 - j)) =
        s * ∑ j ∈ range M, C ((j : ℝ) + 1) * (a ^ j * s ^ (M - 1 - j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [show M + 1 - 1 - j = M - 1 - j + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, mul_add, h, show M + 1 - 1 - M = 0 by omega, pow_zero, mul_one]
    have hc : C ((M : ℝ) + 1) = ((M : MvPolynomial σ ℝ) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hc]
    push_cast at ih ⊢
    linear_combination s * ih

private theorem sum_four_mul (M : ℕ) : ∑ j ∈ range M, ((j : ℝ) + 1) * 4 = 2 * M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem pow_tangent_of_derives_nonneg_aux {A : System σ} {s a : MvPolynomial σ ℝ}
    (hs : Derives A 1 1 1 s) (ha : Derives A 1 1 1 a) (M : ℕ) :
    Derives A (M + 1) (min M (M % 2 + 1)) (2 * M * (M + 1))
      (s ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial σ ℝ) * a ^ M * s +
        (M : MvPolynomial σ ℝ) * a ^ (M + 1)) := by
  have hd : ((s - a) ^ 2).totalDegree ≤ 2 := (totalDegree_pow_le_of_le 2
    (totalDegree_sub_le_of_le hs.totalDegree_le ha.totalDegree_le)).trans (by simp)
  have hn : coeffNorm1 ((s - a) ^ 2) ≤ 4 := (coeffNorm1_pow_le_of_le
    (coeffNorm1_sub_le_of_le hs.coeffNorm1_le ha.coeffNorm1_le) 2).trans (by norm_num)
  have hterm : ∀ j ∈ range M, Derives A (M + 1) (min M (M % 2 + 1)) (((j : ℝ) + 1) * 4)
      (C ((j : ℝ) + 1) * ((s - a) ^ 2 * (a ^ j * s ^ (M - 1 - j)))) := fun j hj ↦ by
    rw [mem_range] at hj
    have h := ((ha.pow j).mul (hs.pow (M - 1 - j))).mul_left (IsSumSq.sq (s - a))
    refine ((h.mono (k' := M + 1) (by omega) (Z' := 4) ?_).mono_width (by omega)).C_mul
      (by positivity)
    rwa [one_pow, one_pow, mul_one, mul_one]
  have hsum := sum (range M) hterm
  rw [sum_four_mul] at hsum
  refine hsum.congr ?_
  rw [← tangent_eq, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

private theorem pow_tangent_of_derives_nonneg {A : System σ} {s a : MvPolynomial σ ℝ}
    (hs : Derives A 1 1 1 s) (ha : Derives A 1 1 1 a) (M : ℕ) :
    Derives A (M + 1) (min M ((M + 1) % 2)) (2 * M * (M + 1))
      (s ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial σ ℝ) * a ^ M * s +
        (M : MvPolynomial σ ℝ) * a ^ (M + 1)) := by
  have h := pow_tangent_of_derives_nonneg_aux hs ha M
  rcases Nat.even_or_odd M with ⟨r, rfl⟩ | ⟨m, rfl⟩
  · exact h.mono_width (by omega)
  · refine of_isSumSq A ?_ h.totalDegree_le h.coeffNorm1_le
    convert isSumSq_pow_tangent s a (n := m + 1) (by omega) using 1
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
    push_cast
    ring

theorem pow_tangent_of_nonneg (M : ℕ) :
    Derives (System.ineqs {X 0, X 1} : System (Fin 2)) (M + 1) (min M ((M + 1) % 2))
      (2 * M * (M + 1))
      (X 0 ^ (M + 1) - ((M + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * X 1 ^ M * X 0 +
        (M : MvPolynomial (Fin 2) ℝ) * X 1 ^ (M + 1)) :=
  pow_tangent_of_derives_nonneg
    ((of_mem (by simp) (totalDegree_X _).le).mono_size (coeffNorm1_X _).le)
    ((of_mem (by simp) (totalDegree_X _).le).mono_size (coeffNorm1_X _).le) M

variable {ι : Type*}

theorem amgm (s : Finset ι) :
    Derives (System.ineqs (X '' (s : Set ι))) s.card (s.card - 2) (s.card * (s.card - 1))
      ((C ((s.card : ℝ)⁻¹) * ∑ i ∈ s, X i) ^ s.card - ∏ i ∈ s, X i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using zero (System.ineqs (X '' ((∅ : Finset ι) : Set ι))) 0 0 (le_refl (0 : ℝ))
  
  have he : esymm s ℝ (Fintype.card s) = ∏ i, X i := by
    rw [esymm, ← card_univ, powersetCard_self, sum_singleton]
  have h := (maclaurin (ι := s) (p := Fintype.card s) (q := 1) (r := 0) (Nat.zero_le 1)
    (by simpa using hs.card_pos)).subst (fun i ↦ (X (i : ι) : MvPolynomial ι ℝ)) (e := 1)
    (L := 1) (fun i ↦ (totalDegree_X _).le) le_rfl (fun i ↦ (coeffNorm1_X _).le)
  have hsub : System.ineqs (aeval (fun i : s ↦ (X (i : ι) : MvPolynomial ι ℝ)) ''
      Set.range (X : s → MvPolynomial s ℝ)) ⊆ System.ineqs (X '' (s : Set ι)) := by
    rw [System.ineqs_subset_iff, System.ineq_ineqs]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, i.2, by rw [aeval_X]⟩
  rw [he, System.map_ineqs, Fintype.card_coe] at h
  have hn : 1 ≤ s.card := hs.card_pos
  refine ((((of_subset hsub h).mono_degree (by omega)).mono_width (by omega)).mono_size
    (le_of_eq ?_)).congr ?_
  · push_cast [Nat.sub_zero, Nat.cast_sub hn]
    ring
  · simp only [map_sub, map_pow, map_mul, aeval_C, algebraMap_eq, map_sum, map_prod, aeval_X,
      esymm_one, esymm_zero, Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_right,
      Nat.sub_zero, pow_one, Nat.cast_one, inv_one, C_1, one_mul, one_pow, mul_one, sum_coe_sort,
      prod_coe_sort]

private theorem pow_tangent_odd_eq {R : Type*} [CommRing R] (a b : R) (r : ℕ) :
    a ^ (2 * r + 1) - b ^ (2 * r + 1) - ((2 * r + 1 : ℕ) : R) * b ^ (2 * r) * (a - b) =
      ∑ h ∈ range r, ((a - b) * a ^ (r - 1 - h) * b ^ h) ^ 2 *
        (((2 * h + 1 : ℕ) : R) * a + ((2 * h + 2 : ℕ) : R) * b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : ∀ h ∈ range r, ((a - b) * a ^ (r + 1 - 1 - h) * b ^ h) ^ 2 *
        (((2 * h + 1 : ℕ) : R) * a + ((2 * h + 2 : ℕ) : R) * b) =
        a ^ 2 * (((a - b) * a ^ (r - 1 - h) * b ^ h) ^ 2 *
          (((2 * h + 1 : ℕ) : R) * a + ((2 * h + 2 : ℕ) : R) * b)) := fun h hh ↦ by
      rw [mem_range] at hh
      rw [show r + 1 - 1 - h = r - 1 - h + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, sum_congr rfl e, ← mul_sum, ← ih, show r + 1 - 1 - r = 0 by omega,
      pow_zero]
    push_cast
    ring

private theorem sum_four_mul_four_add_three (r : ℕ) :
    ∑ h ∈ range r, 4 * (4 * (h : ℝ) + 3) = 4 * r * (2 * r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private theorem pow_mean_odd_of_nonneg {A : System ι} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hA : ∀ i ∈ s, X i ∈ A.ineq) (r : ℕ) :
    Derives A (2 * r + 1) 1 (4 * r * (2 * r + 1) * (∑ i ∈ s, w i) ^ (2 * r + 1))
      (C ((∑ i ∈ s, w i) ^ (2 * r)) * ∑ i ∈ s, C (w i) * X i ^ (2 * r + 1) -
        (∑ i ∈ s, C (w i) * X i) ^ (2 * r + 1)) := by
  have hW : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hw
  rcases hW.eq_or_lt with hW0 | hWpos
  · 
    have hz : ∀ i ∈ s, C (w i) = (0 : MvPolynomial ι ℝ) := fun i hi ↦ by
      rw [(sum_eq_zero_iff_of_nonneg hw).1 hW0.symm i hi, C_0]
    have e₁ : ∑ i ∈ s, C (w i) * X i ^ (2 * r + 1) = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
    have e₂ : ∑ i ∈ s, C (w i) * X i = 0 := sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul]
    refine (zero A _ _ (by rw [← hW0]; simp)).congr ?_
    rw [e₁, e₂]
    simp
  generalize hWdef : ∑ i ∈ s, w i = W at hW hWpos ⊢
  have hl : ∀ i ∈ s, 0 ≤ w i / W := fun i hi ↦ div_nonneg (hw i hi) hW
  have hl1 : ∑ i ∈ s, w i / W = 1 := by rw [← sum_div, hWdef, div_self hWpos.ne']
  have hwl : ∀ i, (C (w i) : MvPolynomial ι ℝ) = C W * C (w i / W) := fun i ↦ by
    rw [← C_mul, mul_div_cancel₀ _ hWpos.ne']
  have hX : ∀ i ∈ s, Derives A 1 1 1 (X i) := fun i hi ↦
    (of_mem (k := 1) (q := 1) (hA i hi) (totalDegree_X i).le).mono_size (coeffNorm1_X i).le
  
  have hμ : Derives A 1 1 1 (∑ i ∈ s, C (w i / W) * X i) :=
    (sum s fun i hi ↦ (hX i hi).C_mul (hl i hi)).mono_size (le_of_eq (by simp only [mul_one, hl1]))
  generalize hμdef : (∑ i ∈ s, C (w i / W) * X i : MvPolynomial ι ℝ) = μ at hμ
  have hμd := hμ.totalDegree_le
  have hμn := hμ.coeffNorm1_le
  
  have hterm : ∀ i ∈ s, ∀ h ∈ range r, Derives A (2 * r + 1) 1
      (W ^ (2 * r + 1) * (w i / W) * (4 * (4 * h + 3)))
      (C (W ^ (2 * r + 1) * (w i / W)) * (((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) ^ 2 *
        (((2 * h + 1 : ℕ) : MvPolynomial ι ℝ) * X i +
          ((2 * h + 2 : ℕ) : MvPolynomial ι ℝ) * μ))) := by
    intro i hi h hh
    rw [mem_range] at hh
    have hL := (((hX i hi).C_mul (Nat.cast_nonneg (2 * h + 1))).add
      (hμ.C_mul (Nat.cast_nonneg (2 * h + 2)))).mono_size
      (le_of_eq (show ((2 * h + 1 : ℕ) : ℝ) * 1 + ((2 * h + 2 : ℕ) : ℝ) * 1 = 4 * h + 3 by
        push_cast; ring))
    rw [map_natCast, map_natCast] at hL
    have hPn : coeffNorm1 ((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) ≤ 2 :=
      (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_sub_le_of_le
        (coeffNorm1_X i).le hμn) (coeffNorm1_X_pow i _).le) (coeffNorm1_pow_le_of_le hμn h)).trans
        (by norm_num)
    have hPd : ((X i - μ) * X i ^ (r - 1 - h) * μ ^ h).totalDegree ≤ r :=
      (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_sub_le_of_le
        (totalDegree_X i).le hμd) (totalDegree_X_pow i _).le)
        (totalDegree_pow_le_of_le h hμd)).trans (by omega)
    refine ((hL.mul_left (IsSumSq.sq _)).mono (k' := 2 * r + 1) ?_ ?_).C_mul
      (mul_nonneg (pow_nonneg hW _) (hl i hi))
    · have := totalDegree_pow ((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) 2
      omega
    · exact mul_le_mul_of_nonneg_right ((coeffNorm1_pow_le_of_le hPn 2).trans (by norm_num))
        (by positivity)
  refine ((sum s fun i hi ↦ sum (range r) (hterm i hi)).mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_congr rfl fun i _ ↦ by rw [← mul_sum, sum_four_mul_four_add_three], ← sum_mul,
      ← mul_sum, hl1]
    ring
  · 
    have key : ∀ i ∈ s, ∑ h ∈ range r, C (W ^ (2 * r + 1) * (w i / W)) *
        (((X i - μ) * X i ^ (r - 1 - h) * μ ^ h) ^ 2 * (((2 * h + 1 : ℕ) : MvPolynomial ι ℝ) *
          X i + ((2 * h + 2 : ℕ) : MvPolynomial ι ℝ) * μ)) =
        C (W ^ (2 * r + 1)) * (C (w i / W) * X i ^ (2 * r + 1)) -
          C (W ^ (2 * r + 1)) * μ ^ (2 * r + 1) * C (w i / W) -
          C (W ^ (2 * r + 1)) * ((2 * r + 1 : ℕ) : MvPolynomial ι ℝ) * μ ^ (2 * r) *
            (C (w i / W) * X i) +
          C (W ^ (2 * r + 1)) * ((2 * r + 1 : ℕ) : MvPolynomial ι ℝ) * μ ^ (2 * r) * μ *
            C (w i / W) := fun i _ ↦ by
      rw [← mul_sum, ← pow_tangent_odd_eq (X i) μ r, C_mul]
      ring
    rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, ← mul_sum, hμdef, ← map_sum, hl1, C_1]
    have e₁ : ∑ i ∈ s, C (w i) * X i ^ (2 * r + 1) =
        C W * ∑ i ∈ s, C (w i / W) * X i ^ (2 * r + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [hwl, mul_assoc]
    have e₂ : ∑ i ∈ s, C (w i) * X i = C W * μ := by
      rw [← hμdef, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [hwl, mul_assoc]
    rw [e₁, e₂]
    simp only [map_pow]
    ring

theorem pow_mean_of_nonneg (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) {p : ℕ}
    (hp : 1 ≤ p) :
    Derives (System.ineqs (X '' (s : Set ι))) p 1 (2 * p * (p - 1) * (∑ i ∈ s, w i) ^ p)
      (C ((∑ i ∈ s, w i) ^ (p - 1)) * ∑ i ∈ s, C (w i) * X i ^ p -
        (∑ i ∈ s, C (w i) * X i) ^ p) := by
  have hW := pow_nonneg (sum_nonneg hw) p
  rcases Nat.even_or_odd' p with ⟨t, rfl | rfl⟩
  · have h := of_subset (B := (System.ineqs (X '' (s : Set ι)))) (by simp [System.subset_def])
      (pow_mean s hw (t := t) (by omega))
    refine (h.mono_width (by omega)).mono_size ?_
    have ht : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) hW
  · have h := pow_mean_odd_of_nonneg (A := System.ineqs (X '' (s : Set ι))) s hw
      (fun _ hi ↦ Set.mem_image_of_mem X hi) t
    refine (h.mono_size (le_of_eq ?_)).congr (by rw [Nat.add_sub_cancel])
    push_cast
    ring

private theorem amgm_odd_eq {R : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι) (x : ι → R)
    {M : ℕ} (hs : s.card = M + 1) :
    (M : R) * ((M + 1 : ℕ) : R) * (∑ i ∈ s, x i ^ (M + 1) - ((M + 1 : ℕ) : R) * ∏ i ∈ s, x i) =
      ((M + 1 : ℕ) : R) * ∑ j ∈ s, x j *
          (∑ i ∈ s.erase j, x i ^ M - (M : R) * ∏ i ∈ s.erase j, x i) +
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (x j ^ (M + 1) - ((M + 1 : ℕ) : R) * x i ^ M * x j + (M : R) * x i ^ (M + 1)) := by
  have h₁ : ∀ j ∈ s, x j * (∑ i ∈ s.erase j, x i ^ M - (M : R) * ∏ i ∈ s.erase j, x i) =
      x j * ∑ i ∈ s, x i ^ M - x j ^ (M + 1) - (M : R) * ∏ i ∈ s, x i := fun j hj ↦ by
    rw [sum_erase_eq_sub hj, ← mul_prod_erase s x hj]
    ring
  have h₂ : ∀ i ∈ s, ∑ j ∈ s.erase i,
      (x j ^ (M + 1) - ((M + 1 : ℕ) : R) * x i ^ M * x j + (M : R) * x i ^ (M + 1)) =
      ∑ j ∈ s, x j ^ (M + 1) - x i ^ (M + 1) - ((M + 1 : ℕ) : R) * x i ^ M * ∑ j ∈ s, x j +
        ((M + 1 : ℕ) : R) * x i ^ (M + 1) + (M : R) * M * x i ^ (M + 1) := fun i hi ↦ by
    rw [sum_add_distrib, sum_sub_distrib, sum_erase_eq_sub hi, ← mul_sum, sum_erase_eq_sub hi,
      sum_const, card_erase_of_mem hi, hs, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_congr rfl h₁, sum_congr rfl h₂]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, hs,
    nsmul_eq_mul]
  push_cast
  ring

private theorem amgm_even_step {m : ℕ}
    (h : ∀ t : Finset ι, t.card = m → Derives (System.ineqs (X '' (t : Set ι))) m 1
      (4 * m * (m - 1)) (∑ i ∈ t, X i ^ m - C (m : ℝ) * ∏ i ∈ t, X i))
    (s : Finset ι) (hs : s.card = 2 * m) :
    Derives (∅ : System ι) (2 * m) 0 (4 * m * (2 * m - 1))
      (∑ i ∈ s, X i ^ (2 * m) - C ((2 * m : ℕ) : ℝ) * ∏ i ∈ s, X i) := by
  classical
  
  have half : ∀ u : Finset ι, u.card = m → Derives (∅ : System ι) (2 * m) 0
      (4 * m * (m - 1)) (∑ i ∈ u, X i ^ (2 * m) - C (m : ℝ) * (∏ i ∈ u, X i) ^ 2) :=
    fun u hu ↦ by
    have h' := (h u hu).apply (A := (∅ : System ι)) (fun i ↦ X i ^ 2) (e := 2) (L := 1)
      (c := 1) (d := 0) (q' := 0) (fun i ↦ by rw [totalDegree_X_pow]) le_rfl
      (fun i ↦ (coeffNorm1_X_pow i 2).le) le_rfl
      (fun b hb ↦ by
        obtain ⟨i, -, rfl⟩ := hb
        rw [aeval_X, add_zero, one_mul]
        exact of_isSumSq ∅ (IsSumSq.sq (X i)) le_rfl le_rfl)
      (fun b hb ↦ by simp at hb)
    refine (h'.mono (by omega) (le_of_eq (by simp))).congr ?_
    simp only [map_sub, map_sum, map_mul, map_pow, map_prod, aeval_X, aeval_C, algebraMap_eq]
    rw [prod_pow]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (s := s) (n := m) (by omega)
  have hu : (s \ t).card = m := by rw [card_sdiff_of_subset hts]; omega
  have hdeg : ∀ u : Finset ι, u.card = m → (∏ i ∈ u, (X i : MvPolynomial ι ℝ)).totalDegree ≤ m :=
    fun u hu ↦ ((totalDegree_prod_X u id).trans hu).le
  have hab : Derives (∅ : System ι) (2 * m) 0 (m * 4) (C (m : ℝ) *
      (∏ i ∈ t, (X i : MvPolynomial ι ℝ) - ∏ i ∈ s \ t, X i) ^ 2) := by
    refine (of_isSumSq (Z := 4) ∅ (IsSumSq.sq _) ?_ ?_).C_mul (Nat.cast_nonneg m)
    · exact (totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le (hdeg t htc) (hdeg _ hu))).trans
        (by omega)
    · exact (coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le (coeffNorm1_prod_X t id).le
        (coeffNorm1_prod_X (s \ t) id).le) 2).trans (by norm_num)
  refine (((half t htc).add (half _ hu)).add hab |>.mono_size (le_of_eq ?_)).congr ?_
  · ring
  · rw [← sum_sdiff hts, ← prod_sdiff hts, Nat.cast_mul, Nat.cast_ofNat,
      show (C (2 * (m : ℝ)) : MvPolynomial ι ℝ) = C (m : ℝ) + C (m : ℝ) by rw [two_mul, map_add]]
    ring

private theorem amgm_odd_step {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ t : Finset ι, t.card = 2 * m → Derives (∅ : System ι) (2 * m) 0
      (4 * m * (2 * m - 1)) (∑ i ∈ t, X i ^ (2 * m) - C ((2 * m : ℕ) : ℝ) * ∏ i ∈ t, X i))
    (s : Finset ι) (hs : s.card = 2 * m + 1) :
    Derives (System.ineqs (X '' (s : Set ι))) (2 * m + 1) 1 (2 * (2 * m + 1) * (4 * m - 1))
      (∑ i ∈ s, X i ^ (2 * m + 1) - C ((2 * m + 1 : ℕ) : ℝ) * ∏ i ∈ s, X i) := by
  classical
  have hX : ∀ i ∈ s, Derives (System.ineqs (X '' (s : Set ι))) 1 1 1 (X i) := fun i hi ↦
    (of_mem (k := 1) (q := 1) (Set.mem_image_of_mem X hi)
      (totalDegree_X i).le).mono_size (coeffNorm1_X i).le
  have h₁ : ∀ j ∈ s, Derives (System.ineqs (X '' (s : Set ι))) (2 * m + 1) 1 (4 * m * (2 * m - 1))
      (X j * (∑ i ∈ s.erase j, X i ^ (2 * m) -
        ((2 * m : ℕ) : MvPolynomial ι ℝ) * ∏ i ∈ s.erase j, X i)) := fun j hj ↦ by
    have hB := of_subset (B := (System.ineqs (X '' (s : Set ι)))) (by simp [System.subset_def])
      (h (s.erase j) (by rw [card_erase_of_mem hj, hs]; omega))
    rw [map_natCast] at hB
    exact ((hX j hj).mul hB).mono (by omega) (by rw [one_mul])
  have h₂ : ∀ i ∈ s, ∀ j ∈ s.erase i, Derives (System.ineqs (X '' (s : Set ι))) (2 * m + 1) 1
      (2 * (2 * m : ℕ) * ((2 * m : ℕ) + 1)) (X j ^ (2 * m + 1) -
        ((2 * m + 1 : ℕ) : MvPolynomial ι ℝ) * X i ^ (2 * m) * X j +
          ((2 * m : ℕ) : MvPolynomial ι ℝ) * X i ^ (2 * m + 1)) := fun i hi j hj ↦
    (pow_tangent_of_derives_nonneg (hX j (mem_of_mem_erase hj)) (hX i hi) (2 * m)).mono_width
      (by omega)
  have hM : (0 : ℝ) < 2 * m := by positivity
  refine ((((sum s h₁).C_mul (c := ((2 * m + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)).add
    (sum s fun i hi ↦ sum (s.erase i) (h₂ i hi))).C_mul (c := 1 / ((2 * m : ℕ) * (2 * m + 1 : ℕ)))
      (by positivity) |>.mono_size (le_of_eq ?_)).congr ?_
  · rw [sum_const, sum_congr rfl fun i hi ↦ by rw [sum_const, card_erase_of_mem hi], sum_const,
      hs]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · have hc : (C (1 / ((2 * m : ℕ) * (2 * m + 1 : ℕ) : ℝ)) : MvPolynomial ι ℝ) *
        (((2 * m : ℕ) : MvPolynomial ι ℝ) * ((2 * m + 1 : ℕ) : MvPolynomial ι ℝ)) = 1 := by
      rw [← map_natCast C, ← map_natCast C, ← C_mul, ← C_mul, one_div_mul_cancel (by positivity),
        C_1]
    rw [map_natCast, ← amgm_odd_eq s X hs, ← mul_assoc, hc, one_mul]

private theorem amgm_pow_of_card (n : ℕ) : ∀ s : Finset ι, s.card = n →
    Derives (System.ineqs (X '' (s : Set ι))) n 1 (4 * n * (n - 1))
      (∑ i ∈ s, X i ^ n - C (n : ℝ) * ∏ i ∈ s, X i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [card_eq_zero.1 hs]
      exact (zero _ _ _ (by norm_num)).congr (by simp)
    have h := amgm_even_step (fun t ht ↦ ih m (by omega) t ht) s hs
    refine ((of_subset (by simp [System.subset_def]) h).mono_width (by omega)).mono_size ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    nlinarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨a, rfl⟩ := card_eq_one.1 hs
      exact (zero _ _ _ (by norm_num)).congr (by simp)
    have h := amgm_odd_step hm
      (fun t ht ↦ amgm_even_step (fun u hu ↦ ih m (by omega) u hu) t ht) s hs
    refine h.mono_size ?_
    push_cast
    linarith

theorem amgm_pow_of_nonneg (s : Finset ι) :
    Derives (System.ineqs (X '' (s : Set ι))) s.card 1 (4 * s.card * (s.card - 1))
      (∑ i ∈ s, X i ^ s.card - C (s.card : ℝ) * ∏ i ∈ s, X i) :=
  amgm_pow_of_card s.card s rfl

theorem amgm_pow (s : Finset ι) (hs : Even s.card) :
    Derives (∅ : System ι) s.card 0 (2 * s.card * (s.card - 1))
      (∑ i ∈ s, X i ^ s.card - C (s.card : ℝ) * ∏ i ∈ s, X i) := by
  obtain ⟨m, hm⟩ := hs
  have h := amgm_even_step (fun t ht ↦ by rw [← ht]; exact amgm_pow_of_nonneg t) s
    (by omega : s.card = 2 * m)
  rw [show s.card = 2 * m by omega]
  refine h.mono_size (le_of_eq ?_)
  push_cast
  ring

private theorem aeval_amgm_pow_sigma (s : Finset ι) (a : ι → ℕ) {N : ℕ} (hN : ∑ i ∈ s, a i = N) :
    (s.sigma fun i ↦ range (a i)).card = N ∧
      aeval (fun p : (_ : ι) × ℕ ↦ (X p.1 : MvPolynomial ι ℝ))
        (∑ p ∈ s.sigma fun i ↦ range (a i), X p ^ N -
          C (N : ℝ) * ∏ p ∈ s.sigma fun i ↦ range (a i), X p) =
        ∑ i ∈ s, C (a i : ℝ) * X i ^ N - C (N : ℝ) * ∏ i ∈ s, X i ^ a i := by
  refine ⟨by rw [card_sigma]; simpa using hN, ?_⟩
  simp only [map_sub, map_sum, map_mul, map_prod, map_pow, aeval_X, sum_sigma, prod_sigma,
    sum_const, prod_const, card_range, nsmul_eq_mul, map_natCast]

theorem amgm_pow_weighted_of_nonneg (s : Finset ι) (a : ι → ℕ) {N : ℕ}
    (hN : ∑ i ∈ s, a i = N) :
    Derives (System.ineqs (X '' (s : Set ι))) N 1 (4 * N * (N - 1))
      (∑ i ∈ s, C (a i : ℝ) * X i ^ N - C (N : ℝ) * ∏ i ∈ s, X i ^ a i) := by
  obtain ⟨hcard, e⟩ := aeval_amgm_pow_sigma s a hN
  have h := amgm_pow_of_nonneg (s.sigma fun i ↦ range (a i))
  rw [hcard] at h
  have h' := h.apply (A := System.ineqs (X '' (s : Set ι))) (fun p ↦ X p.1) (e := 1) (L := 1)
    (c := 1) (d := 0) (q' := 1) (fun p ↦ (totalDegree_X _).le) le_rfl
    (fun p ↦ (coeffNorm1_X _).le) le_rfl
    (fun b hb ↦ by
      obtain ⟨p, hp, rfl⟩ := hb
      rw [aeval_X, one_mul, add_zero]
      exact of_mem (Set.mem_image_of_mem X (mem_sigma.1 hp).1) le_rfl)
    (fun b hb ↦ by simp at hb)
  rw [e] at h'
  simpa using h'

theorem amgm_pow_weighted (s : Finset ι) (a : ι → ℕ) {N : ℕ} (hN : ∑ i ∈ s, a i = N)
    (hNe : Even N) :
    Derives (∅ : System ι) N 0 (2 * N * (N - 1))
      (∑ i ∈ s, C (a i : ℝ) * X i ^ N - C (N : ℝ) * ∏ i ∈ s, X i ^ a i) := by
  obtain ⟨hcard, e⟩ := aeval_amgm_pow_sigma s a hN
  have h := amgm_pow (s.sigma fun i ↦ range (a i)) (hcard ▸ hNe)
  rw [hcard] at h
  have h' := h.apply (A := (∅ : System ι)) (fun p ↦ X p.1) (e := 1) (L := 1)
    (c := 1) (d := 0) (q' := 1) (fun p ↦ (totalDegree_X _).le) le_rfl
    (fun p ↦ (coeffNorm1_X _).le) le_rfl (fun b hb ↦ by simp at hb) (fun b hb ↦ by simp at hb)
  rw [e] at h'
  simpa using h'

end Derives

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Young -/
 

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Young

private theorem isSumSq_young_mul (x y : MvPolynomial σ ℝ) {N k : ℕ} (hN : Even N) (hk : k ≤ N) :
    IsSumSq (C (((N - k : ℕ) : ℝ)) * x ^ N + C (k : ℝ) * y ^ N -
      C (N : ℝ) * x ^ (N - k) * y ^ k) := by
  have h := ((Derives.amgm_pow_weighted (univ : Finset (Fin 2)) ![N - k, k]
    (by simp [Fin.sum_univ_two]; omega) hN).isSumSq_of_empty).map (aeval ![x, y])
  simpa [Fin.sum_univ_two, Fin.prod_univ_two, mul_assoc] using h

private theorem pow_mul_div_pow {a : ℝ} (ha : a ≠ 0) (ω : ℝ) (j : ℕ) :
    a ^ (j + 2) * (ω / a) ^ j = a ^ 2 * ω ^ j := by
  rw [div_pow, pow_add]
  field_simp

private theorem choose_le_choose_two_mul {n j : ℕ} :
    (2 * n + 2).choose (j + 2) ≤ (2 * n + 2).choose 2 * (2 * n).choose j := by
  have h := Nat.choose_mul (n := 2 * n + 2) (k := j + 2) (s := 2) (by omega)
  rw [show 2 * n + 2 - 2 = 2 * n by omega, show j + 2 - 2 = j by omega] at h
  rw [← h]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

private theorem coeff_term_le {n j : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j) ≤
      ((2 * n + 2).choose 2 : ℝ) * a ^ 2 * (ω ^ j * 1 ^ (2 * n - j) * ((2 * n).choose j : ℝ)) := by
  have hu : ((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg _)
  have hK : ((2 * n + 2).choose (j + 2) : ℝ) ≤
      ((2 * n + 2).choose 2 : ℝ) * ((2 * n).choose j : ℝ) := by
    exact_mod_cast choose_le_choose_two_mul
  have hp : 0 ≤ a ^ 2 * ω ^ j := by positivity
  calc ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
        (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j)
      = ((2 * n + 2).choose (j + 2) : ℝ) * (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) *
          (a ^ 2 * ω ^ j) := by
        rw [← pow_mul_div_pow ha.ne']
        ring
    _ ≤ ((2 * n + 2).choose 2 : ℝ) * ((2 * n).choose j : ℝ) * (a ^ 2 * ω ^ j) :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans hK) hp
    _ = _ := by ring

private theorem sum_coeff_le {n : ℕ} {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * n) ≤ 1) :
    ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      (((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j) ≤ ((2 * n + 2).choose 2 : ℝ) :=
  calc _ ≤ ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose 2 : ℝ) * a ^ 2 *
        (ω ^ j * 1 ^ (2 * n - j) * ((2 * n).choose j : ℝ)) :=
        sum_le_sum fun _ _ ↦ coeff_term_le ha hω
    _ = ((2 * n + 2).choose 2 : ℝ) * (a ^ 2 * (1 + ω) ^ (2 * n)) := by
        rw [← mul_sum, add_comm 1 ω, add_pow, mul_assoc]
    _ ≤ ((2 * n + 2).choose 2 : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) h

private theorem sum_choose_mul_pow_le (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2) ≤
      (1 + ω) ^ (2 * n + 2) := by
  have hb := add_pow ω 1 (2 * n + 2)
  rw [show 2 * n + 2 + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ'] at hb
  rw [add_comm 1 ω, hb, add_assoc]
  have he : ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2) =
      ∑ j ∈ range (2 * n + 1), ω ^ (j + 1 + 1) * 1 ^ (2 * n + 2 - (j + 1 + 1)) *
        ((2 * n + 2).choose (j + 1 + 1) : ℝ) :=
    sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

private theorem coeff_b_term_le {n j : ℕ} (hj : j ≤ 2 * n) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) :
    ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      ((j : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j * (ω / a)⁻¹ ^ (2 * n)) ≤
      (a / ω) ^ (2 * n + 2) * (((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2)) := by
  have hv : (j : ℝ) / ((2 * n : ℕ) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hj) (Nat.cast_nonneg _)
  have hp : 0 ≤ ((2 * n + 2).choose (j + 2) : ℝ) * (a ^ 2 * ω ^ j * (a / ω) ^ (2 * n)) := by
    positivity
  have e₁ : ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      ((j : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j * (ω / a)⁻¹ ^ (2 * n)) =
      (j : ℝ) / ((2 * n : ℕ) : ℝ) *
        (((2 * n + 2).choose (j + 2) : ℝ) * (a ^ 2 * ω ^ j * (a / ω) ^ (2 * n))) := by
    rw [inv_div, ← pow_mul_div_pow ha.ne' ω j]
    ring
  have h₂ : a ^ 2 / ω ^ 2 * ω ^ 2 = a ^ 2 := div_mul_cancel₀ _ (by positivity)
  have e₂ : (a / ω) ^ (2 * n + 2) * (((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2)) =
      ((2 * n + 2).choose (j + 2) : ℝ) * (a ^ 2 * ω ^ j * (a / ω) ^ (2 * n)) := by
    rw [pow_add (a / ω) (2 * n) 2, pow_add ω j 2, div_pow a ω 2]
    linear_combination ((a / ω) ^ (2 * n) * ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ j) * h₂
  rw [e₁, e₂]
  exact mul_le_of_le_one_left hp hv

private theorem sum_coeff_b_le (n : ℕ) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) :
    ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2) *
      ((j : ℝ) / ((2 * n : ℕ) : ℝ) * (ω / a) ^ j * (ω / a)⁻¹ ^ (2 * n)) ≤
      (a * (1 + ω⁻¹)) ^ (2 * n + 2) :=
  calc _ ≤ ∑ j ∈ range (2 * n + 1),
        (a / ω) ^ (2 * n + 2) * (((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2)) :=
        sum_le_sum fun j hj ↦ coeff_b_term_le (Nat.lt_succ_iff.1 (mem_range.1 hj)) ha hω
    _ = (a / ω) ^ (2 * n + 2) *
        ∑ j ∈ range (2 * n + 1), ((2 * n + 2).choose (j + 2) : ℝ) * ω ^ (j + 2) :=
        (mul_sum _ _ _).symm
    _ ≤ (a / ω) ^ (2 * n + 2) * (1 + ω) ^ (2 * n + 2) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_pow_le n hω.le) (by positivity)
    _ = (a * (1 + ω⁻¹)) ^ (2 * n + 2) := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring

private theorem term_eq (e b : MvPolynomial σ ℝ) (c u v : ℝ) {t : ℝ} (ht : t ≠ 0) (N j : ℕ) :
    C c * (C (t ^ j) * b ^ 2 *
      (C u * e ^ N + C v * (C t⁻¹ * b) ^ N - e ^ (N - j) * (C t⁻¹ * b) ^ j)) =
      C (c * (u * t ^ j)) * e ^ N * b ^ 2 + C (c * (v * t ^ j * t⁻¹ ^ N)) * b ^ (N + 2) -
        C c * e ^ (N - j) * b ^ (j + 2) := by
  have h₁ : C (t ^ j) * C (t⁻¹ ^ j) = (1 : MvPolynomial σ ℝ) := by
    rw [← C_mul, ← mul_pow, mul_inv_cancel₀ ht, one_pow, C_1]
  simp only [map_mul, mul_pow, map_pow] at h₁ ⊢
  linear_combination (-(C c * e ^ (N - j) * b ^ (j + 2))) * h₁

private theorem sum_eq (e b : MvPolynomial σ ℝ) (c u v : ℕ → ℝ) {t : ℝ} (ht : t ≠ 0)
    (N M : ℕ) :
    ∑ j ∈ range M, C (c j) * (C (t ^ j) * b ^ 2 *
      (C (u j) * e ^ N + C (v j) * (C t⁻¹ * b) ^ N - e ^ (N - j) * (C t⁻¹ * b) ^ j)) =
      C (∑ j ∈ range M, c j * (u j * t ^ j)) * e ^ N * b ^ 2 +
        C (∑ j ∈ range M, c j * (v j * t ^ j * t⁻¹ ^ N)) * b ^ (N + 2) -
        ∑ j ∈ range M, C (c j) * e ^ (N - j) * b ^ (j + 2) := by
  rw [sum_congr rfl fun j _ ↦ term_eq e b (c j) (u j) (v j) ht N j]
  simp only [sum_sub_distrib, sum_add_distrib, map_sum, sum_mul]

private theorem add_pow_eq (e b : MvPolynomial σ ℝ) (a : ℝ) (n : ℕ) :
    (e + C a * b) ^ (2 * n + 2) =
      e ^ (2 * n + 2) + C (2 * ((n + 1 : ℕ) : ℝ) * a) * e ^ (2 * n + 1) * b +
        ∑ j ∈ range (2 * n + 1),
          C (((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2)) * e ^ (2 * n - j) * b ^ (j + 2) := by
  rw [add_comm e, add_pow, show 2 * n + 2 + 1 = 2 * n + 1 + 1 + 1 by omega, sum_range_succ',
    sum_range_succ']
  have hs : ∀ j ∈ range (2 * n + 1), (C a * b) ^ (j + 1 + 1) * e ^ (2 * n + 2 - (j + 1 + 1)) *
      ((2 * n + 2).choose (j + 1 + 1) : MvPolynomial σ ℝ) =
      C (((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2)) * e ^ (2 * n - j) * b ^ (j + 2) :=
    fun j _ ↦ by
      rw [show 2 * n + 2 - (j + 1 + 1) = 2 * n - j by omega]
      simp only [map_mul, map_pow, map_natCast]
      ring
  rw [sum_congr rfl hs, show 2 * n + 2 - (0 + 1) = 2 * n + 1 by omega]
  simp only [zero_add, pow_one, pow_zero, Nat.sub_zero, Nat.choose_one_right,
    Nat.choose_zero_right, map_mul, map_natCast, map_ofNat]
  push_cast
  ring

end Young

open Young in

theorem isSumSq_young (x y : MvPolynomial σ ℝ) {N k : ℕ} (hN : Even N) (hN0 : 0 < N) (hk : k ≤ N) :
    IsSumSq (C (((N - k : ℕ) : ℝ) / N) * x ^ N + C ((k : ℝ) / N) * y ^ N -
      x ^ (N - k) * y ^ k) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  convert (isSumSq_C (inv_nonneg.2 (Nat.cast_nonneg N))).mul (isSumSq_young_mul x y hN hk) using 1 <;> try rfl
  have h1 : C ((N : ℝ)⁻¹) * C (N : ℝ) = (1 : MvPolynomial σ ℝ) := by
    rw [← C_mul, inv_mul_cancel₀ hN', C_1]
  rw [div_eq_mul_inv, div_eq_mul_inv, C_mul, C_mul]
  linear_combination (x ^ (N - k) * y ^ k) * h1

open Young in

theorem isSumSq_replacement (e b : MvPolynomial σ ℝ) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) :
    IsSumSq (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b +
      C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b ^ (2 * s) - (e + C a * b) ^ (2 * s)) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [show 2 * (n + 1) - 2 = 2 * n by omega] at h
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
    show 2 * n + 2 - 2 = 2 * n by omega]
  have ht : ω / a ≠ 0 := by positivity
  have hsum := sum_eq e b (fun j ↦ ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2))
    (fun j ↦ ((2 * n - j : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) (fun j ↦ (j : ℝ) / ((2 * n : ℕ) : ℝ))
    ht (2 * n) (2 * n + 1)
  have hA := sum_coeff_le ha hω h
  have hB := sum_coeff_b_le n ha hω
  have hS := (((isSumSq_C (sub_nonneg.2 hA)).mul (IsSumSq.sq (e ^ n * b))).add
    ((isSumSq_C (sub_nonneg.2 hB)).mul (IsSumSq.sq (b ^ (n + 1))))).add
    (IsSumSq.sum (I := range (2 * n + 1)) fun j hj ↦
      (isSumSq_C (by positivity : (0 : ℝ) ≤ ((2 * n + 2).choose (j + 2) : ℝ) * a ^ (j + 2))).mul
        (((isSumSq_C (by positivity : (0 : ℝ) ≤ (ω / a) ^ j)).mul (IsSumSq.sq b)).mul
          (isSumSq_young e (C (ω / a)⁻¹ * b) (even_two_mul n) (by omega)
            (Nat.lt_succ_iff.1 (mem_range.1 hj)))))
  convert hS using 1 <;> try rfl
  rw [map_sub, map_sub]
  linear_combination (-1 : MvPolynomial σ ℝ) * add_pow_eq e b a n - hsum

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Replacement -/
 

namespace SoS

open MvPolynomial Finset

namespace FinProb

variable {Ω σ : Type*} [Fintype Ω] [DecidableEq Ω] (P : FinProb Ω)

omit [DecidableEq Ω] in
theorem sum_C_μ : ∑ x, C (P.μ x) = (1 : MvPolynomial σ ℝ) := by
  rw [← map_sum, P.sum_eq_one, C_1]

omit [DecidableEq Ω] in
 
theorem sum_C_μ_mul_sub_mean (G : Ω → MvPolynomial σ ℝ) :
    ∑ x, C (P.μ x) * (G x - P.mean G) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, P.sum_C_μ, one_mul, mean, sub_self]

theorem isSumSq_local (G : Ω → MvPolynomial σ ℝ) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ} (ha : 0 < a)
    (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) :
    IsSumSq (C ((2 ^ Fintype.card Ω : ℝ)⁻¹) * ∑ ε : Ω → Bool, (P.mean G +
        ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (ε v)) * (G v - P.mean G)) ^ (2 * s) +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * ∑ x, C (P.μ x) * (G x - P.mean G) ^ (2 * s) -
      ∑ x, C (P.μ x) * (P.mean G + C a * (G x - P.mean G)) ^ (2 * s)) := by
  set e := P.mean G with hedef
  set b : Ω → MvPolynomial σ ℝ := fun x ↦ G x - e with hbdef
  have h1 := isSumSq_sign_moment P.μ P.nonneg e b s
  have h2 : IsSumSq (∑ x, C (P.μ x) * (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b x +
      C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b x ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b x ^ (2 * s) - (e + C a * b x) ^ (2 * s))) :=
    IsSumSq.sum fun x _ ↦ (isSumSq_C (P.nonneg x)).mul (isSumSq_replacement e (b x) hs ha hω h)
  have hb0 : ∑ x, C (P.μ x) * b x = 0 := P.sum_C_μ_mul_sub_mean G
  have key : ∑ x, C (P.μ x) * (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b x +
      C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b x ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b x ^ (2 * s) - (e + C a * b x) ^ (2 * s)) =
      e ^ (2 * s) + C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * ∑ x, C (P.μ x) * b x ^ 2 +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) * ∑ x, C (P.μ x) * b x ^ (2 * s) -
      ∑ x, C (P.μ x) * (e + C a * b x) ^ (2 * s) := by
    have hx : ∀ x, C (P.μ x) * (e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * b x +
        C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * b x ^ 2 +
        C ((a * (1 + ω⁻¹)) ^ (2 * s)) * b x ^ (2 * s) - (e + C a * b x) ^ (2 * s)) =
        C (P.μ x) * e ^ (2 * s) + C (2 * s * a) * e ^ (2 * s - 1) * (C (P.μ x) * b x) +
        C ((2 * s).choose 2 : ℝ) * e ^ (2 * s - 2) * (C (P.μ x) * b x ^ 2) +
        C ((a * (1 + ω⁻¹)) ^ (2 * s)) * (C (P.μ x) * b x ^ (2 * s)) -
        C (P.μ x) * (e + C a * b x) ^ (2 * s) := fun x ↦ by ring
    rw [sum_congr rfl fun x _ ↦ hx x]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, P.sum_C_μ, one_mul, hb0,
      mul_zero, add_zero]
  have h3 := h1.add h2
  rw [key] at h3
  convert h3 using 1 <;> try rfl
  ring

end FinProb

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Tensorization -/


namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι σ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

omit [DecidableEq Ω] in
 
private theorem mean_noise (G : Ω → MvPolynomial σ ℝ) (θ : ℝ) :
    P.mean (fun v ↦ P.mean G + C θ * (G v - P.mean G)) = P.mean G := by
  have e : P.mean (fun v ↦ P.mean G + C θ * (G v - P.mean G)) =
      P.mean G * ∑ v, C (P.μ v) + C θ * ∑ v, C (P.μ v) * (G v - P.mean G) := by
    rw [mean, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [e, P.sum_C_μ, P.sum_C_μ_mul_sub_mean, mul_one, mul_zero, add_zero]

private theorem avg_hw_update (j : ι) (F : (ι → Ω × (Ω → Bool)) → MvPolynomial σ ℝ) :
    avg P.hw F = avg P.hw (fun p ↦ ∑ c, C (P.hw c) * F (Function.update p j c)) := by
  rw [avg_update, P.sum_hw, C_1, one_mul]

theorem isSumSq_step (k : ι → Ω × (Ω → Bool) → Ω → ℝ) (j : ι) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ}
    (ha : 0 < a) (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (θ : ℝ) :
    IsSumSq (avg P.hw (fun p ↦ op (Function.update k j (P.kEnc θ)) p ^ (2 * s)) +
      C ((a * (1 + ω⁻¹)) ^ (2 * s)) *
        avg P.hw (fun p ↦ op (Function.update k j (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)) -
      avg P.hw (fun p ↦ op (Function.update k j (lift (P.kT (a * θ)))) p ^ (2 * s))) := by
  rw [P.avg_hw_update j, P.avg_hw_update j (fun p ↦ op (Function.update k j
      (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)),
    P.avg_hw_update j (fun p ↦ op (Function.update k j (lift (P.kT (a * θ)))) p ^ (2 * s)),
    ← avg_mul_left, ← avg_add, ← avg_sub]
  refine isSumSq_avg P.hw P.hw_nonneg fun p ↦ ?_
  set G : Ω → MvPolynomial (ι → Ω) ℝ := fun v ↦ opRest k j p v with hG
  set G' : Ω → MvPolynomial (ι → Ω) ℝ := fun v ↦ P.mean G + C θ * (G v - P.mean G) with hG'
  have hm : P.mean G' = P.mean G := P.mean_noise G θ
  have hsplit : ∀ (kj : Ω × (Ω → Bool) → Ω → ℝ) (c : Ω × (Ω → Bool)),
      op (Function.update k j kj) (Function.update p j c) = ∑ v, C (kj c v) * G v := by
    intro kj c
    rw [op_update_kernel, Function.update_self]
    exact sum_congr rfl fun v _ ↦ by rw [opRest_update]
  have hE : ∀ c : Ω × (Ω → Bool), op (Function.update k j (P.kEnc θ)) (Function.update p j c) =
      P.mean G' + ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (c.2 v)) * (G' v - P.mean G') := by
    intro c
    rw [hsplit, show c = (c.1, c.2) from rfl, P.sum_kEnc_mul, hm, mul_sum]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [hG']
    ring
  have hL : ∀ c : Ω × (Ω → Bool),
      op (Function.update k j (fun c w ↦ θ * P.kL c.1 w)) (Function.update p j c) =
        G' c.1 - P.mean G' := by
    intro c
    rw [hsplit, hm]
    simp only [map_mul, mul_assoc, ← mul_sum, P.sum_kL_mul, hG']
    ring
  have hT : ∀ c : Ω × (Ω → Bool),
      op (Function.update k j (lift (P.kT (a * θ)))) (Function.update p j c) =
        P.mean G' + C a * (G' c.1 - P.mean G') := by
    intro c
    rw [hsplit, hm]
    simp only [lift]
    rw [P.sum_kT_mul]
    simp only [hG', map_mul]
    ring
  simp only [hE, hL, hT]
  rw [P.sum_hw_snd (fun ε ↦ (P.mean G' + ∑ v, C (Real.sqrt (P.μ v) * Cube.sgn (ε v)) *
      (G' v - P.mean G')) ^ (2 * s)), P.sum_hw_fst (fun x ↦ (G' x - P.mean G') ^ (2 * s)),
    P.sum_hw_fst (fun x ↦ (P.mean G' + C a * (G' x - P.mean G')) ^ (2 * s))]
  exact P.isSumSq_local G' hs ha hω h

noncomputable def hk (a θ : ℝ) (D S : Finset ι) (i : ι) : Ω × (Ω → Bool) → Ω → ℝ :=
  if i ∈ S then fun c w ↦ θ * P.kL c.1 w else if i ∈ D then P.kEnc θ else lift (P.kT (a * θ))

noncomputable def hyb (a θ β : ℝ) (q : ℕ) (D : Finset ι) : MvPolynomial (ι → Ω) ℝ :=
  ∑ S ∈ D.powerset, C (β ^ (q * S.card)) * avg P.hw (fun p ↦ op (P.hk a θ D S) p ^ q)

private theorem isSumSq_hyb_insert {D : Finset ι} {j : ι} (hj : j ∉ D) {s : ℕ} (hs : 2 ≤ s)
    {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (θ : ℝ) :
    IsSumSq (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) (insert j D) -
      P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D) := by
  set β := a * (1 + ω⁻¹)
  have hβ : 0 ≤ β := by positivity
  rw [hyb, hyb, sum_powerset_insert hj, add_sub_right_comm, ← sum_sub_distrib, ← sum_add_distrib]
  refine IsSumSq.sum fun S hS ↦ ?_
  have hjS : j ∉ S := fun h ↦ hj (mem_powerset.1 hS h)
  have h1 : P.hk a θ (insert j D) S = Function.update (P.hk a θ D S) j (P.kEnc θ) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hk, hjS]
    · simp [hk, hij]
  have h2 : P.hk a θ (insert j D) (insert j S) =
      Function.update (P.hk a θ D S) j (fun c w ↦ θ * P.kL c.1 w) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hk]
    · simp [hk, hij]
  have h3 : P.hk a θ D S = Function.update (P.hk a θ D S) j (lift (P.kT (a * θ))) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [hk, hjS, hj]
    · simp [Function.update_of_ne hij]
  have h3' : avg P.hw (fun p ↦ op (P.hk a θ D S) p ^ (2 * s)) =
      avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j (lift (P.kT (a * θ)))) p ^ (2 * s)) :=
    by rw [← h3]
  rw [h1, h2, card_insert_of_notMem hjS, h3']
  have hst := P.isSumSq_step (P.hk a θ D S) j hs ha hω h θ
  have e : C (β ^ (2 * s * S.card)) *
        avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j (P.kEnc θ)) p ^ (2 * s)) -
      C (β ^ (2 * s * S.card)) * avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
        (lift (P.kT (a * θ)))) p ^ (2 * s)) +
      C (β ^ (2 * s * (S.card + 1))) * avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
        (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)) =
      C (β ^ (2 * s * S.card)) *
        (avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j (P.kEnc θ)) p ^ (2 * s)) +
          C (β ^ (2 * s)) * avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
            (fun c w ↦ θ * P.kL c.1 w)) p ^ (2 * s)) -
          avg P.hw (fun p ↦ op (Function.update (P.hk a θ D S) j
            (lift (P.kT (a * θ)))) p ^ (2 * s))) := by
    rw [mul_add, mul_one, pow_add, map_mul]
    ring
  rw [e]
  exact (isSumSq_C (by positivity)).mul hst

theorem isSumSq_hyb_sub (D : Finset ι) {s : ℕ} (hs : 2 ≤ s) {a ω : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (θ : ℝ) :
    IsSumSq (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D - P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) ∅) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [sub_self]
    simp
  | insert j D hj ih =>
    have e : P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) (insert j D) -
        P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) ∅ =
        (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) (insert j D) - P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D) +
          (P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) D - P.hyb a θ (a * (1 + ω⁻¹)) (2 * s) ∅) := by ring
    rw [e]
    exact (P.isSumSq_hyb_insert hj hs ha hω h θ).add ih

private theorem avg_hw_fst (F : (ι → Ω) → MvPolynomial σ ℝ) :
    avg P.hw (fun p ↦ F (fun i ↦ (p i).1)) = P.expect F := by
  have hc : (2 ^ Fintype.card Ω : ℝ)⁻¹ ^ Fintype.card ι *
      ((Fintype.card (ι → Ω → Bool) : ℝ)) = 1 := by
    rw [mul_comm, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  simp only [P.avg_hw, sum_const, card_univ, nsmul_eq_mul]
  refine congrArg P.expect (funext fun x ↦ ?_)
  rw [← map_natCast (C : ℝ →+* MvPolynomial σ ℝ), ← mul_assoc, ← map_mul, hc, C_1, one_mul]

theorem hyb_empty (a θ β : ℝ) (q : ℕ) :
    P.hyb a θ β q (∅ : Finset ι) = P.expect (fun x ↦ P.noise (a * θ) x ^ q) := by
  rw [hyb, powerset_empty, sum_singleton, card_empty, mul_zero, pow_zero, C_1, one_mul]
  exact P.avg_hw_fst (fun x ↦ P.noise (a * θ) x ^ q)

theorem hyb_univ (a θ β : ℝ) (q : ℕ) :
    P.hyb a θ β q (univ : Finset ι) = ∑ S : Finset ι, C ((β * θ) ^ (q * S.card)) *
      avg P.hw (fun p ↦ op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p ^ q) := by
  rw [hyb, powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  have e : ∀ p : ι → Ω × (Ω → Bool), op (P.hk a θ univ S) p =
      C (θ ^ S.card) * op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p := fun p ↦ by
    have h : P.hk a θ univ S = fun i c w ↦ (if i ∈ S then θ else 1) *
        (if i ∈ S then lift P.kL else P.kEnc θ) c w := by
      funext i c w
      by_cases hi : i ∈ S <;> simp [hk, hi, lift]
    rw [h, op_smul, prod_ite_mem, univ_inter, prod_const]
  simp only [e, mul_pow, ← map_pow, ← pow_mul, mul_comm S.card q]
  simp only [map_mul, mul_assoc, avg_mul_left]

end FinProb

end SoS

end
section
/- SumOfSquares.Toolkit.Product.Hypercontractivity -/
 

namespace SoS

open MvPolynomial Finset

namespace FinProb

open Product

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

theorem isSumSq_hypercontractive {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ) (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    IsSumSq (∑ S : Finset ι, C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) *
        P.expect (fun z ↦ P.derivSq S z ^ s) -
      P.expect (fun x : ι → Ω ↦ P.noise (a * θ) x ^ (2 * s))) := by
  have ht := P.isSumSq_hyb_sub (univ : Finset ι) hs ha hω h θ
  rw [hyb_univ, hyb_empty] at ht
  have hβ : 0 ≤ a * (1 + ω⁻¹) * θ := by positivity
  have hl : IsSumSq (∑ S : Finset ι, C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) *
      (P.expect (fun z ↦ P.derivSq S z ^ s) - avg P.hw (fun p : ι → Ω × (Ω → Bool) ↦
        op (fun i ↦ if i ∈ S then lift P.kL else P.kEnc θ) p ^ (2 * s)))) :=
    IsSumSq.sum fun S _ ↦ (isSumSq_C (by positivity)).mul (P.isSumSq_leaf S hθ)
  have e := hl.add ht
  convert e using 1 <;> try rfl
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem rate_bounds_of_hypercontractive {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ) (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    0 ≤ a * θ ∧ a * θ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (1 + ω) ^ (2 * s - 2) := one_le_pow₀ (by linarith)
  have ha1 : a ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg a)]
  have hs' : (3 : ℝ) ≤ 2 * s - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hθ1 : θ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg θ)]
  exact ⟨by positivity, by nlinarith⟩

private theorem pow_mul_four_pow (x : ℝ) (s k : ℕ) :
    x ^ (2 * s * k) * ((4 : ℝ) ^ k) ^ s = ((2 * x) ^ (2 * s)) ^ k := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow,
    show 2 * (k * s) = 2 * s * k by ring, mul_comm]

end FinProb

namespace Derives

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

theorem hypercontractive_derivSq (P : FinProb Ω) {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a)
    (hω : 0 < ω) (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    Derives (∅ : System (ι → Ω)) (2 * s) 0
      ((1 + (2 * (a * (1 + ω⁻¹) * θ)) ^ (2 * s)) ^ Fintype.card ι + 1)
      (∑ S : Finset ι, C ((a * (1 + ω⁻¹) * θ) ^ (2 * s * S.card)) *
          P.expect (fun z ↦ P.derivSq S z ^ s) -
        P.expect (fun x : ι → Ω ↦ P.noise (a * θ) x ^ (2 * s))) := by
  obtain ⟨h0, h1⟩ := FinProb.rate_bounds_of_hypercontractive hs ha hω h hθ0 hθ
  have hβ : 0 ≤ a * (1 + ω⁻¹) * θ := by positivity
  refine Derives.of_isSumSq _ (P.isSumSq_hypercontractive hs ha hω h hθ0 hθ) ?_ ?_
  · refine (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun S _ ↦
      (totalDegree_C_mul_le _ _).trans (P.totalDegree_expect_le fun z ↦ ?_))
      (P.totalDegree_expect_le fun x ↦ ?_)).trans_eq (max_self _)
    · exact (totalDegree_pow_le_of_le s (P.totalDegree_derivSq_le S z)).trans_eq (mul_comm _ _)
    · exact (totalDegree_pow_le_of_le (2 * s) (P.totalDegree_noise_le _ x)).trans_eq (mul_one _)
  · refine coeffNorm1_sub_le_of_le ?_ (P.coeffNorm1_expect_le fun x ↦
      (coeffNorm1_pow_le_of_le (P.coeffNorm1_noise_le h0 h1 x) _).trans_eq (one_pow _))
    rw [← Product.sum_pow_card (ι := ι) ((2 * (a * (1 + ω⁻¹) * θ)) ^ (2 * s))]
    refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun S _ ↦ ?_)
    rw [coeffNorm1_C_mul, abs_of_nonneg (pow_nonneg hβ _), ← FinProb.pow_mul_four_pow]
    exact mul_le_mul_of_nonneg_left (P.coeffNorm1_expect_le fun z ↦
      coeffNorm1_pow_le_of_le (P.coeffNorm1_derivSq_le S z) s) (pow_nonneg hβ _)

end Derives

end SoS

end
section
/- OneWay.ProductMoment -/


namespace OneWay.ProductMoment
open Finset SoS
noncomputable section
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

def avg (P : FinProb Ω) (f : (ι → Ω) → ℝ) : ℝ :=
  ∑ x, (∏ i, P.μ (x i)) * f x

def op (k : ι → Ω → Ω → ℝ) (f : (ι → Ω) → ℝ) (x : ι → Ω) : ℝ :=
  ∑ y, (∏ i, k i (x i) (y i)) * f y

lemma avg_nn (P : FinProb Ω) (f : (ι → Ω) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg P f :=
  sum_nonneg (fun x _ => mul_nonneg (prod_nonneg (fun i _ => P.nonneg (x i))) (hf x))

lemma avg_mono (P : FinProb Ω) {f g : (ι → Ω) → ℝ} (h : ∀ x, f x ≤ g x) :
    avg P f ≤ avg P g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg (fun i _ => P.nonneg (x i))))

lemma avg_scale (P : FinProb Ω) (a : ℝ) (f : (ι → Ω) → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  simp only [avg,mul_left_comm,mul_sum]

lemma eval_op (k : ι → Ω → Ω → ℝ) (f : (ι → Ω) → ℝ) (x : ι → Ω) :
    MvPolynomial.eval f (SoS.Product.op k x) = op k f x := by
  simp only [SoS.Product.op, op, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma eval_expect (P : FinProb Ω) (f : (ι → Ω) → ℝ)
    (F : (ι → Ω) → MvPolynomial (ι → Ω) ℝ) :
    MvPolynomial.eval f (P.expect F) = avg P (fun x => MvPolynomial.eval f (F x)) := by
  simp only [FinProb.expect, SoS.Product.avg, avg, map_sum, map_mul, MvPolynomial.eval_C]

variable [DecidableEq Ω]

def noise (P : FinProb Ω) (ρ : ℝ) (f : (ι → Ω) → ℝ) :=
  op (fun _ => P.kT ρ) f

def deriv (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) :=
  op (fun i => if i ∈ S then P.kL else FinProb.kId) f

def derivSq (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) (z : ι → Ω) :=
  avg P (fun y => deriv P S f (S.piecewise z y)^2)

lemma derivSq_nn (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) (z : ι → Ω) :
    0 ≤ derivSq P S f z := avg_nn _ _ (fun _ => sq_nonneg _)

lemma eval_derivSq (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) (z : ι → Ω) :
    MvPolynomial.eval f (P.derivSq S z) = derivSq P S f z := by
  simp only [FinProb.derivSq, eval_expect,map_pow, FinProb.deriv, eval_op,derivSq,deriv]

private lemma sound {α : Type} (x : α → ℝ) {p : MvPolynomial α ℝ} (h : IsSumSq p) :
    0 ≤ MvPolynomial.eval x p := by
  induction h with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add,map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

theorem hypercontractive (P : FinProb Ω) (f : (ι → Ω) → ℝ)
    {s : ℕ} (hs : 2 ≤ s) {a ω θ : ℝ} (ha : 0 < a) (hω : 0 < ω)
    (h : a ^ 2 * (1 + ω) ^ (2 * s - 2) ≤ 1) (hθ0 : 0 ≤ θ) (hθ : (2 * s - 1 : ℝ) * θ ^ 2 ≤ 1) :
    avg P (fun x => noise P (a*θ) f x ^ (2*s)) ≤
      ∑ S : Finset ι, (a*(1+ω⁻¹)*θ)^(2*s*S.card) * avg P (fun z => derivSq P S f z ^ s) := by
  have h₁ := sound f (P.isSumSq_hypercontractive (ι := ι) hs ha hω h hθ0 hθ)
  simp only [map_sub,map_sum,map_mul,MvPolynomial.eval_C,eval_expect,map_pow,
    eval_derivSq,FinProb.noise,eval_op] at h₁
  exact sub_nonneg.mp h₁

theorem pure (P : FinProb Ω) (s : ℕ) (hs : 2 ≤ s) (level : ℕ)
    (f : (ι → Ω) → ℝ) (Γ : ℝ)
    (eig : ∀ x, noise P (1/(8*(s:ℝ))) f x = (1/(8*(s:ℝ)))^level * f x)
    (cap : ∀ S z, derivSq P S f z ≤ Γ^2)
    (total : (∑ S : Finset ι, avg P (derivSq P S f)) ≤ 2^level * Γ^2) :
    avg P (fun x => f x ^ (2*s)) ≤ ((16*(s:ℝ))^level * Γ)^(2*s) := by
  let t : ℝ := 1/(4*s)
  have hs0 : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨ht,ha,hθ,hβ⟩ := FourierParams.bounds s hs
  have he : (1/2:ℝ)*t = 1/(8*(s:ℝ)) := by unfold t; ring
  have hy := hypercontractive P f hs (a := 1/2) (ω := t) (θ := t)
    (by norm_num) ht ha ht.le hθ
  have calcS (S : Finset ι) :
      (1/2*(1+t⁻¹)*t)^(2*s*S.card) * avg P (fun z => derivSq P S f z ^ s) ≤
      (Γ^2)^(s-1) * avg P (derivSq P S f) := by
    have hrate : (1/2*(1+t⁻¹)*t)^(2*s*S.card) ≤ (1:ℝ) :=
      pow_le_one₀ (by positivity) hβ
    have hh := mul_le_mul_of_nonneg_right hrate
      (avg_nn P _ (fun z => pow_nonneg (derivSq_nn P S f z) s))
    rw [one_mul] at hh
    refine hh.trans ?_
    rw [← avg_scale]
    apply avg_mono
    intro z
    have hz := derivSq_nn P S f z
    have hq : derivSq P S f z ^ s = derivSq P S f z ^ (s-1) * derivSq P S f z := by
      rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ s by omega)]
    rw [hq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz (cap S z) _) hz
  have e₁ := hy.trans (sum_le_sum (fun S _ => calcS S))
  rw [← mul_sum] at e₁
  have e₂ := e₁.trans (mul_le_mul_of_nonneg_left total (by positivity))
  simp only [he,eig,mul_pow,avg_scale] at e₂
  apply le_of_mul_le_mul_left _ (show 0 < ((1/(8*(s:ℝ)))^level)^(2*s) by positivity)
  refine e₂.trans ?_
  have hc : (Γ^2)^(s-1) * Γ^2 = Γ^(2*s) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ s by omega),pow_mul]
  have hpow : (2:ℝ)^level ≤ ((2:ℝ)^level)^(2*s) := by
    simpa using pow_le_pow_right₀ (one_le_pow₀ (n := level) (show (1:ℝ) ≤ 2 by norm_num))
      (show 1 ≤ 2*s by omega)
  rw [← mul_pow, ← mul_assoc ((1/(8*(s:ℝ)))^level), ← mul_pow,
    show 1/(8*(s:ℝ)) * (16*(s:ℝ)) = 2 by field_simp; ring, mul_pow,
    mul_left_comm ((Γ^2)^(s-1)),hc]
  exact mul_le_mul_of_nonneg_right hpow (by rw [pow_mul]; positivity)

lemma energy (P : FinProb Ω) (S : Finset ι) (f : (ι → Ω) → ℝ) :
    avg P (derivSq P S f) = avg P (fun x => deriv P S f x * f x) := by
  have h := SoS.Product.avg_avg_piecewise P.μ S (fun x => P.deriv S x ^ 2)
  rw [P.sum_eq_one,one_pow,map_one,one_mul] at h
  let k := fun i : ι => if i ∈ S then P.kL else FinProb.kId
  have kernel (i : ι) (a b : Ω) :
      (∑ y, P.μ y * k i y a * k i y b) = ∑ y, P.μ y * k i y a * FinProb.kId y b := by
    by_cases hi : i ∈ S
    · simp only [k, if_pos hi, P.kId_eq, mul_add, sum_add_distrib, P.sum_μ_kL_kAvg, zero_add]
    · simp only [k, if_neg hi]
  have hh : P.expect (fun z => P.derivSq S z) =
      P.expect (fun x => P.deriv S x * MvPolynomial.X x) := by
    refine h.trans ?_
    simp only [FinProb.expect, FinProb.deriv, ← FinProb.op_kId, pow_two]
    change SoS.Product.avg _ (fun p => SoS.Product.op k p * SoS.Product.op k p) =
      SoS.Product.avg _ (fun p => SoS.Product.op k p * SoS.Product.op (fun _ => FinProb.kId) p)
    simp only [SoS.Product.avg_op_mul_op,kernel]
  have e := congrArg (MvPolynomial.eval f) hh
  simpa only [eval_expect,eval_derivSq,map_mul,FinProb.deriv,eval_op,
    MvPolynomial.eval_X,deriv] using e

lemma sum_deriv (P : FinProb Ω) (f : (ι → Ω) → ℝ) (x : ι → Ω) :
    (∑ S : Finset ι, deriv P S f x) = noise P 2 f x := by
  have he : (fun (_ : ι) a w => P.kL a w + FinProb.kId a w) = (fun _ => P.kT 2) := by
    funext i a w
    rw [P.kId_eq,FinProb.kT]
    ring
  have h := SoS.Product.op_add (fun _ => P.kL) (fun _ => FinProb.kId) x
  rw [he] at h
  have e := congrArg (MvPolynomial.eval f) h.symm
  simpa only [map_sum,eval_op,deriv,noise] using e

theorem total_energy (P : FinProb Ω) (f : (ι → Ω) → ℝ) :
    (∑ S : Finset ι, avg P (derivSq P S f)) = avg P (fun x => noise P 2 f x * f x) := by
  simp only [energy]
  unfold avg
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul,sum_deriv]

lemma deriv_empty (P : FinProb Ω) (f : (ι → Ω) → ℝ) (x : ι → Ω) :
    deriv P ∅ f x = f x := by
  have h := congrArg (MvPolynomial.eval f) (FinProb.op_kId x)
  simpa [deriv,eval_op] using h

theorem pure_of_eigen (P : FinProb Ω) (s : ℕ) (hs : 2 ≤ s) (level : ℕ)
    (f : (ι → Ω) → ℝ) (Γ : ℝ)
    (eig : ∀ ρ x, noise P ρ f x = ρ^level * f x)
    (cap : ∀ S z, derivSq P S f z ≤ Γ^2) :
    avg P (fun x => f x ^ (2*s)) ≤ ((16*(s:ℝ))^level * Γ)^(2*s) := by
  refine pure P s hs level f Γ (eig _) cap ?_
  rw [total_energy]
  simp only [eig,mul_assoc,← pow_two,avg_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ne : Nonempty Ω := by
    by_contra! empty
    have := P.sum_eq_one
    simp at this
  simpa [derivSq,deriv_empty] using cap ∅ (fun _ => Classical.choice ne)

end
end OneWay.ProductMoment


end

open Finset
theorem solution
    {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (s : ℕ) (hs : 2 ≤ s) (level : ℕ) (f : (ι → Ω) → ℝ) (Γ : ℝ) :
    let avg (g : (ι → Ω) → ℝ) := ∑ x, (∏ i, μ (x i)) * g x
    let op (k : ι → Ω → Ω → ℝ) (x : ι → Ω) := ∑ y, (∏ i, k i (x i) (y i)) * f y
    let idK (u v : Ω) : ℝ := if u = v then 1 else 0
    let centered (u v : Ω) := idK u v - μ v
    let noise (ρ : ℝ) := op (fun _ u v => μ v + ρ * centered u v)
    let deriv (S : Finset ι) := op (fun i => if i ∈ S then centered else idK)
    (∀ ρ x, noise ρ x = ρ^level * f x) →
    (∀ (S : Finset ι) (z : ι → Ω), avg (fun y => (deriv S (S.piecewise z y))^2) ≤ Γ^2) →
    avg (fun x => f x ^ (2*s)) ≤ ((16*(s:ℝ))^level * Γ)^(2*s) := by
  exact OneWay.ProductMoment.pure_of_eigen (ι := ι) ⟨μ,hμ,hμ1⟩ s hs level f Γ
