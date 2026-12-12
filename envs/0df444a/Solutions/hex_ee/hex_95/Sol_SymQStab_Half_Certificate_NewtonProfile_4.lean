-- Prove2me | solution 1 for SymQStab.Half.Certificate.NewtonProfile_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:16.275957+00:00
-- url     : https://prove2.me/submissions/10232da0-bbf2-4016-a4a0-3b0d9aa0bfb0


/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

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
import Theorems.hex_29.hex_cc.Thm_SymQStab_Half_Certificate_NewtonProfile_1
import Theorems.hex_38.hex_f7.Thm_SymQStab_Half_Certificate_NewtonProfile_3
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases
import Definitions.hex_69.hex_8a.Def_YuHalf_Profile_NewtonFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

private theorem erfInt_47_100_bounds : 43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.1

private theorem erfQ60Loop_approx : ∀ {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10), erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60 := SymQStab.Half.Certificate.NewtonProfile_3.2.2

private theorem expNeg60Loop_approx : ∀ {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10), |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60 := SymQStab.Half.Certificate.NewtonProfile_3.2.1

private theorem exp_le_one_add_two_mul : ∀ {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2), Real.exp v ≤ 1 + 2 * v := SymQStab.Half.Certificate.NewtonProfile_1.2.1

private theorem sub_erfInt_mono : ∀ {a b : ℝ} (hab : a ≤ b), a - erfInt_real_aux a ≤ b - erfInt_real_aux b := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.1

private theorem div_bounds_nat : ∀ (x d : ℕ) (hd : 0 < d), ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem nat_div_eq : ∀ (x y : ℕ), Nat.div x y = x / y := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.1

private theorem nat_shl_eq : ∀ (x n : ℕ), Nat.shiftLeft x n = x * 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.1

private theorem pow_div_factorial_anti : ∀ {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b), w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ) := SymQStab.Half.Certificate.NewtonProfile_3.1

private theorem shr_bounds_nat : ∀ (x n : ℕ), ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem hasDerivAt_polyQPrim (a u : ℝ) :
    HasDerivAt (polyQPrim a) (1 - (1 - a * u - u ^ 2 / 4) ^ 4) u := by
  unfold polyQPrim
  have p2 := (hasDerivAt_pow 2 u).const_mul (2 * a)
  have p3 := (hasDerivAt_pow 3 u).const_mul ((1 / 3 : ℝ) - 2 * a ^ 2)
  have p4 := (hasDerivAt_pow 4 u).const_mul ((-3 / 4 : ℝ) * a + a ^ 3)
  have p5 := (hasDerivAt_pow 5 u).const_mul ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a ^ 4)
  have p6 := (hasDerivAt_pow 6 u).const_mul ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3)
  have p7 := (hasDerivAt_pow 7 u).const_mul ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2)
  have p8 := (hasDerivAt_pow 8 u).const_mul ((-1 / 128 : ℝ) * a)
  have p9 := (hasDerivAt_pow 9 u).const_mul (-1 / 2304 : ℝ)
  exact (((((((p2.add p3).add p4).add p5).add p6).add p7).add p8).add p9).congr_deriv (by ring)

theorem exactNewton_le {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x) :
    exactNewton eStar x ≤ eStar := by
  let F : ℝ → ℝ := fun s => s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2)
  have hFx : F x = 0 := by simp [F]
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
    intro s
    have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
    refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
    rw [← Real.exp_add]; congr 2; ring
  have hF_nn : 0 ≤ F eStar := by
    rcases le_total x eStar with hle | hle
    · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hF_deriv s, by
          have : x ^ 2 - s ^ 2 ≤ 0 := by nlinarith only [hs.1, hx0]
          linarith [Real.exp_le_one_iff.mpr this]⟩)
      linarith [hFx]
    · let nF : ℝ → ℝ := fun s => -F s
      have hnF : ∀ s : ℝ, HasDerivAt nF (Real.exp (x ^ 2 - s ^ 2) - 1) s :=
        fun s => (hF_deriv s).neg.congr_deriv (by ring)
      have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hnF s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hnF s, by
          have : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
          linarith [Real.one_le_exp this]⟩)
      dsimp only [nF] at h; linarith [hFx]
  dsimp only [F] at hF_nn
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_left {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2) :
    eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2 := by
  let G : ℝ → ℝ := fun s => 2 * (s - x) ^ 2 -
    (s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2))
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (4 * (s - x) - (1 - Real.exp (x ^ 2 - s ^ 2))) s := by
    intro s
    have hq : HasDerivAt (fun z => 2 * (z - x) ^ 2) (4 * (s - x)) s :=
      (((hasDerivAt_id s).sub_const x).pow 2 |>.const_mul 2).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfInt_real_aux z - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact hq.sub hf
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hxe
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hexp : 1 + (x ^ 2 - s ^ 2) ≤ Real.exp (x ^ 2 - s ^ 2) := by
        linarith [Real.add_one_le_exp (x ^ 2 - s ^ 2)]
      have hsx : s ^ 2 - x ^ 2 ≤ 4 * (s - x) := by nlinarith only [hs.1, hs.2, he2]
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_right {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10) :
    eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2 := by
  let G : ℝ → ℝ := fun s =>
    (s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2)) - 4 * (x - s) ^ 2
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G ((1 - Real.exp (x ^ 2 - s ^ 2)) + 8 * (x - s)) s := by
    intro s
    have hq : HasDerivAt (fun z => 4 * (x - z) ^ 2) (-8 * (x - s)) s :=
      (((hasDerivAt_const s x).sub (hasDerivAt_id s)).pow 2 |>.const_mul 4).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfInt_real_aux z - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact (hf.sub hq).congr_deriv (by ring)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hex
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hv0 : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
      have hv4 : x ^ 2 - s ^ 2 ≤ 4 * (x - s) := by nlinarith only [hs.1, hs.2, he0, hx2]
      have hv_half : x ^ 2 - s ^ 2 ≤ 1 / 2 := by linarith [hs.1]
      have hexp := exp_le_one_add_two_mul hv0 hv_half
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_poly_left {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1) :
    eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D := by
  have hW0 : 0 ≤ W := hx0.trans hxW
  have ha_nn : 0 ≤ W / 2 := by linarith
  have hd0 : 0 ≤ eStar - x := sub_nonneg.mpr hxe
  let G : ℝ → ℝ := fun u => polyQPrim (W / 2) u -
    (u - (erfInt_real_aux (x + u) - erfInt_real_aux x) * Real.exp (x ^ 2))
  have hG0 : G 0 = 0 := by simp [G, polyQPrim]
  have hG_deriv : ∀ u : ℝ, HasDerivAt G
      ((1 - (1 - (W / 2) * u - u ^ 2 / 4) ^ 4) - (1 - Real.exp (x ^ 2 - (x + u) ^ 2))) u := by
    intro u
    have h1 := ((erfInt_hasDerivAt (x + u)).comp u ((hasDerivAt_id u).const_add x) |>.sub_const
      (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
    have hf : HasDerivAt (fun z => z - (erfInt_real_aux (x + z) - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - (x + u) ^ 2)) u := by
      refine ((hasDerivAt_id u).sub h1).congr_deriv ?_
      rw [mul_one, ← Real.exp_add]; congr 2; ring
    exact (hasDerivAt_polyQPrim (W / 2) u).sub hf
  have hGd := le_of_hasDerivAt_nonneg_off_finset ∅ hd0
    (fun u _ => (hG_deriv u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hG_deriv u, by
      have hu0 : 0 ≤ u := hu.1.le
      have huD : u ≤ D := hu.2.le.trans hd
      have hv_le : (x + u) ^ 2 - x ^ 2 ≤ 4 * ((W / 2) * u + u ^ 2 / 4) := by nlinarith
      have hbase_nn : 0 ≤ 1 - (W / 2) * u - u ^ 2 / 4 := by nlinarith
      have hexp1 : 1 - ((x + u) ^ 2 - x ^ 2) / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-((x + u) ^ 2 - x ^ 2) / 4)]
      have hbase_le : 1 - (W / 2) * u - u ^ 2 / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by linarith
      have hpow := pow_le_pow_left₀ hbase_nn hbase_le 4
      have hexp4 : (Real.exp (-((x + u) ^ 2 - x ^ 2) / 4)) ^ 4 = Real.exp (x ^ 2 - (x + u) ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith [hpow.trans_eq hexp4]⟩)
  have hmono := le_of_hasDerivAt_nonneg_off_finset ∅ hd
    (fun u _ => (hasDerivAt_polyQPrim (W / 2) u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hasDerivAt_polyQPrim (W / 2) u, by
      have hu0 : 0 ≤ u := hd0.trans hu.1.le
      have huD : u ≤ D := hu.2.le
      have hp_nn : 0 ≤ (W / 2) * u + u ^ 2 / 4 := by nlinarith
      have hp_le1 : (W / 2) * u + u ^ 2 / 4 ≤ 1 := by nlinarith
      have hpow : (1 - (W / 2) * u - u ^ 2 / 4) ^ 4 ≤ 1 ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith⟩)
  dsimp only [G] at hG0 hGd
  have hxd : x + (eStar - x) = eStar := by ring
  rw [hxd] at hGd
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_ge_43_100 {eStar x U : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hU_bound : x ≤ eStar + U) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10) :
    43 / 100 ≤ exactNewton eStar x := by
  rcases le_total x (47 / 100) with hx47 | hx47
  · have herf_x_le : erfInt_real_aux x ≤ erfInt_real_aux eStar :=
      erfInt_strictMono.monotone (hx47.trans he_lo)
    have herf47_le : erfInt_real_aux (47 / 100) ≤ erfInt_real_aux eStar :=
      erfInt_strictMono.monotone he_lo
    have hsub0 : erfInt_real_aux x ≤ x := by
      have h := sub_erfInt_mono hx0
      rw [erfInt_zero, sub_zero] at h
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    have hdiv_ge : erfInt_real_aux eStar - erfInt_real_aux x ≤
        (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      exact le_mul_of_one_le_right (by linarith) hexp_ge1
    unfold exactNewton
    linarith [erfInt_47_100_bounds.1]
  · rcases le_total x eStar with hxe | hex
    · unfold exactNewton
      have : 0 ≤ (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) :=
        div_nonneg (sub_nonneg.mpr (erfInt_strictMono.monotone hxe)) (Real.exp_pos _).le
      linarith
    · have h1 := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith

set_option maxHeartbeats 400000 in
theorem newtonStep60_err {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50) :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  let tStar := erfInt_real_aux eStar
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hW_le : Wx ^ 2 ≤ 37 / 10 := by nlinarith only [hx_lo, hx_hi, hWx]
  unfold newtonStep60
  dsimp only []
  generalize hw60_def : Nat.shiftRight (Nat.mul x60 x60) 60 = w60
  let w := (w60 : ℝ) / 2 ^ 60
  have hw_bounds : 0 ≤ x ^ 2 - w ∧ x ^ 2 - w ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 x60) 60
    rw [hw60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hsq : x ^ 2 = ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) := by dsimp only [x]; ring
    dsimp only [w]
    constructor
    · rw [hsq, sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    · rw [hsq]
      have : ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) - (w60 : ℝ) / 2 ^ 60 =
          ((x60 : ℝ) * x60 - (w60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) := by ring
      rw [this, div_le_div_iff₀ (mul_pos hS60 hS60) hS60]; linarith
  clear hw60_def
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_Wx : w ≤ Wx ^ 2 := by
    have : x ^ 2 ≤ Wx ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
    linarith [hw_bounds.1]
  have hw_37 : w ≤ 37 / 10 := hw_Wx.trans hW_le
  -- Bound dfx60 / 2^60 vs exp(-x^2):
  have hexp_loop := expNeg60Loop_approx (w60 := w60) hn hw_37
  obtain ⟨hq_le, hq_loop⟩ := erfQ60Loop_approx (w60 := w60) hn hw_37
  generalize hdLoop_def : expNeg60Loop w60 n (Nat.shiftLeft 1 60) = dLoop at hexp_loop ⊢
  generalize hqLoop_def : erfQ60Loop w60 n (Nat.shiftLeft 1 60) = qLoop at hq_le hq_loop ⊢
  clear hdLoop_def hqLoop_def
  have hexp_trunc : |Real.exp (-w) - expPartSum (n + 1) w| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (abs_exp_neg_sub_expPartSum_le (n + 1) hw0).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw_Wx (n + 1)) (by positivity))
  have hexp_shift : |Real.exp (-w) - Real.exp (-(x ^ 2))| ≤ 1 / 2 ^ 60 := by
    have h1 : Real.exp (-(x ^ 2)) = Real.exp (-w) * Real.exp (-(x ^ 2 - w)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : 1 - (x ^ 2 - w) ≤ Real.exp (-(x ^ 2 - w)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 - w))]
    have h3 : Real.exp (-(x ^ 2 - w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw_bounds.1])
    have h4 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [h1]
    exact abs_le.mpr ⟨by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)],
      by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)]⟩
  have hrem_d_small : (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ 392 / 100000 := by
    have h1 := pow_div_factorial_anti (by positivity) (hW_le.trans (by norm_num))
      (a := 13) (b := n + 1) (by omega) (by omega)
    have h2 : (Wx ^ 2) ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hW_le 13) (by positivity)
    exact h1.trans (h2.trans (by norm_num [Nat.factorial]))
  have hexp_x_lb : (196 / 10000 : ℝ) ≤ Real.exp (-(x ^ 2)) := by
    have hx_sq : x ^ 2 ≤ 37 / 10 := (pow_le_pow_left₀ hx0 hx_hi 2).trans hW_le
    have h1 : 1 - x ^ 2 / 32 ≤ Real.exp (-(x ^ 2) / 32) := by
      linarith [Real.add_one_le_exp (-(x ^ 2) / 32)]
    have hpow := pow_le_pow_left₀ (by norm_num)
      ((by linarith : (283 / 320 : ℝ) ≤ 1 - x ^ 2 / 32).trans h1) 32
    have hexp : (Real.exp (-(x ^ 2) / 32)) ^ 32 = Real.exp (-(x ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact (by norm_num : (196 / 10000 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
  have hd_err_raw : |(dLoop : ℝ) / 2 ^ 60 - Real.exp (-(x ^ 2))| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
    have h1 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (expPartSum (n + 1) w) (Real.exp (-w))
    have h2 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (Real.exp (-w)) (Real.exp (-(x ^ 2)))
    rw [abs_sub_comm (Real.exp (-w))] at hexp_trunc
    have hexp_loop' : |(dLoop : ℝ) / 2 ^ 60 - expPartSum (n + 1) w| ≤ 150 / 2 ^ 60 := hexp_loop
    linarith
  have hd_lb : (1 / 64 : ℝ) ≤ (dLoop : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp hd_err_raw).1
    have hc : (152 : ℝ) / 2 ^ 60 ≤ 1 / 100000 := by norm_num
    linarith
  have hd_ge1 : 1 ≤ dLoop := by
    have hpos : (0 : ℝ) < (dLoop : ℝ) / 2 ^ 60 := lt_of_lt_of_le (by norm_num) hd_lb
    have hpos' : ((0 : ℕ) : ℝ) < dLoop := by
      rw [Nat.cast_zero]
      rcases le_or_gt (dLoop : ℝ) 0 with h | h
      · exfalso; linarith [div_nonpos_of_nonpos_of_nonneg h hS60.le]
      · exact h
    have : 0 < dLoop := (Nat.cast_lt (α := ℝ)).mp hpos'
    omega
  generalize hdfx60_def : B.natMax 1 dLoop = dfx60
  have hdfx_eq : dfx60 = dLoop := by
    rw [← hdfx60_def]
    unfold B.natMax
    cases hb : Nat.blt 1 dLoop
    · rw [bsel_false]
      have : dLoop ≤ 1 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  clear hdfx60_def
  -- Bound fx60 / 2^60 vs erfInt_real_aux x:
  generalize hfx60_def : Nat.shiftRight (Nat.mul x60 qLoop) 60 = fx60
  have hfx_shift : |(fx60 : ℝ) / 2 ^ 60 - x * ((qLoop : ℝ) / 2 ^ 60)| ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 qLoop) 60
    rw [hfx60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hp : x * ((qLoop : ℝ) / 2 ^ 60) = ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) := by
      dsimp only [x]; ring
    rw [hp]
    have hlo : 0 ≤ ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 := by
      rw [sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    have hhi : ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
      rw [show ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 =
        ((x60 : ℝ) * qLoop - (fx60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) by ring,
        div_le_div_iff₀ (mul_pos hS60 hS60) hS60]
      linarith
    exact abs_le.mpr ⟨by linarith only [hlo, hhi], by linarith only [hlo, hhi]⟩
  clear hfx60_def
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hew_le_x : ew ≤ x := by
    rw [← hew_def, ← Real.sqrt_sq hx0]; exact Real.sqrt_le_sqrt (by linarith [hw_bounds.1])
  clear hew_def
  have hx_sub_ew : x - ew ≤ 3 / 2 ^ 60 := by
    have hid : (x - ew) * (x + ew) = x ^ 2 - w := by rw [← hew_sq]; ring
    have hsum : 2 / 5 ≤ x + ew := by linarith
    have hprod_le : (x - ew) * (2 / 5) ≤ (x - ew) * (x + ew) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hew_le_x)
    linarith [hw_bounds.2, hid, hprod_le]
  have hq_loop' : |(qLoop : ℝ) / 2 ^ 60 - erfTail w 0 n| ≤ 20 / 2 ^ 60 := hq_loop
  have htail_abs : |erfTail w 0 n| ≤ 2 := by
    have hq_cast := (Nat.cast_le (α := ℝ)).mpr hq_le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hq_cast
    have hq1 : (qLoop : ℝ) / 2 ^ 60 ≤ 1 := (div_le_one hS60).mpr hq_cast
    have hq0 : 0 ≤ (qLoop : ℝ) / 2 ^ 60 := by positivity
    have h1 := (abs_le.mp hq_loop').1; have h2 := (abs_le.mp hq_loop').2
    have hc : (20 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    exact abs_le.mpr ⟨by linarith only [hq0, hq1, h1, h2, hc], by linarith only [hq0, hq1, h1, h2, hc]⟩
  have herf_ew_x : |erfInt_real_aux x - erfInt_real_aux ew| ≤ 3 / 2 ^ 60 := by
    let H : ℝ → ℝ := fun s => (s - ew) - (erfInt_real_aux s - erfInt_real_aux ew)
    have hHd : ∀ s : ℝ, HasDerivAt H (1 - Real.exp (-(s ^ 2))) s :=
      fun s => ((hasDerivAt_id s).sub_const ew).sub ((erfInt_hasDerivAt s).sub_const _)
    have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ hew_le_x
      (fun s _ => (hHd s).continuousAt.continuousWithinAt)
      (fun s _ _ => ⟨_, hHd s, by
        have hsq_np : -(s ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg s)
        linarith [Real.exp_le_one_iff.mpr hsq_np]⟩)
    dsimp only [H] at h1
    have h2 := erfInt_strictMono.monotone hew_le_x
    exact abs_le.mpr ⟨by linarith only [h1, h2, hx_sub_ew], by linarith only [h1, h2, hx_sub_ew]⟩
  have herf_trunc : |erfInt_real_aux ew - erfPartSum (n + 1) ew| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    let E : ℝ → ℝ := fun s => erfInt_real_aux s - erfPartSum (n + 1) s
    have hE0 : E 0 = 0 := by simp [E, erfInt_zero, erfPartSum]
    have hEd : ∀ s : ℝ, HasDerivAt E (Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)) s :=
      fun s => (erfInt_hasDerivAt s).sub (hasDerivAt_erfPartSum (n + 1) s)
    let C := (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hbnd : ∀ s ∈ Set.Ioo 0 ew, |Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)| ≤ C := by
      intro s hs
      have hs2 : s ^ 2 ≤ Wx ^ 2 := by
        have : s ^ 2 ≤ ew ^ 2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
        exact (hew_sq ▸ this).trans hw_Wx
      exact (abs_exp_neg_sub_expPartSum_le (n + 1) (sq_nonneg s)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hs2 (n + 1)) (by positivity))
    have hp := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).sub (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).sub (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).2]⟩)
    have hm := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).add (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).add (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).1]⟩)
    change C * 0 - E 0 ≤ C * ew - E ew at hp
    change C * 0 + E 0 ≤ C * ew + E ew at hm
    rw [hE0] at hp hm
    dsimp only [E] at hp hm
    have hCew : C * ew ≤ 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      dsimp only [C]
      calc (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * ew
          ≤ (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (hew_le_x.trans hx2) (by positivity)
        _ = 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
    exact abs_le.mpr ⟨by linarith only [hp, hm, hCew], by linarith only [hp, hm, hCew]⟩
  have hfx_err : |(fx60 : ℝ) / 2 ^ 60 - erfInt_real_aux x| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 178 / 2 ^ 60 := by
    have hew_tail : ew * erfTail w 0 n = erfPartSum (n + 1) ew := by
      rw [← hew_sq, erfTail_zero_left]
    have hx_q : |x * ((qLoop : ℝ) / 2 ^ 60) - x * erfTail w 0 n| ≤ 40 / 2 ^ 60 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul hx2 hq_loop' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hxe_tail : |x * erfTail w 0 n - ew * erfTail w 0 n| ≤ 6 / 2 ^ 60 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hew_le_x)]
      exact (mul_le_mul hx_sub_ew htail_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * ((qLoop : ℝ) / 2 ^ 60)) (x * erfTail w 0 n)
    have h2 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * erfTail w 0 n) (ew * erfTail w 0 n)
    have h3 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfPartSum (n + 1) ew) (erfInt_real_aux ew)
    have h4 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfInt_real_aux ew) (erfInt_real_aux x)
    rw [hew_tail] at h2 hxe_tail
    rw [abs_sub_comm (erfInt_real_aux ew)] at herf_trunc
    rw [abs_sub_comm (erfInt_real_aux x)] at herf_ew_x
    linarith only [hfx_shift, hx_q, hxe_tail, herf_trunc, herf_ew_x, h1, h2, h3, h4]
  -- Bound |exactNewton eStar x - x|:
  have hexact_le : exactNewton eStar x ≤ eStar := exactNewton_le (by linarith only [he_lo]) hx0
  have hexact_ge : eStar - max (2 * D ^ 2) (4 * U ^ 2) ≤ exactNewton eStar x := by
    rcases le_total x eStar with hxe | hex
    · have h1 := exactNewton_quad_left hx0 hxe (by linarith only [he_hi])
      have h2 : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith only [hxe]) (by linarith only [hD_bound]) 2
      linarith only [h1, h2, le_max_left (2 * D ^ 2) (4 * U ^ 2)]
    · have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only [hU_bound, hU_hi])
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith only [hU_bound]) 2
      linarith only [h1, h2, le_max_right (2 * D ^ 2) (4 * U ^ 2)]
  have hstep_abs : |(tStar - erfInt_real_aux x) / Real.exp (-(x ^ 2))| ≤ D + 2 * U := by
    have heq : (tStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) = exactNewton eStar x - x := by
      unfold exactNewton; ring
    rw [heq]
    rcases le_total x eStar with hxe | hex
    · have hge : x ≤ exactNewton eStar x := by
        unfold exactNewton
        have : 0 ≤ tStar - erfInt_real_aux x := sub_nonneg.mpr (erfInt_strictMono.monotone hxe)
        exact le_add_of_nonneg_right (div_nonneg this (Real.exp_pos _).le)
      exact abs_le.mpr ⟨by linarith only [hge, hD0, hU0], by linarith only [hexact_le, hD_bound, hU0]⟩
    · have h4U : 4 * U ^ 2 ≤ U := by nlinarith only [hU0, hU_hi]
      have hmax_le : eStar - x - U ≤ exactNewton eStar x - x := by
        have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only [hU_bound, hU_hi])
        have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith only [hU_bound]) 2
        linarith only [h1, h2, h4U]
      exact abs_le.mpr ⟨by linarith only [hmax_le, hU_bound, hD0], by linarith only [hexact_le, hex, hD0, hU0]⟩
  -- Perturbation of quotient ((t60 - fx60) / dfx60):
  let numApprox := ((t60 : ℝ) - fx60) / 2 ^ 60
  let numExact := tStar - erfInt_real_aux x
  let denApprox := (dfx60 : ℝ) / 2 ^ 60
  let denExact := Real.exp (-(x ^ 2))
  have hden_pos : 0 < denApprox := by dsimp only [denApprox]; rw [hdfx_eq]; linarith only [hd_lb]
  have hnum_err : |numApprox - numExact| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 := by
    have hid : numApprox - numExact =
        ((t60 : ℝ) / 2 ^ 60 - tStar) - ((fx60 : ℝ) / 2 ^ 60 - erfInt_real_aux x) := by
      dsimp only [numApprox, numExact]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by dsimp only [tStar]; linarith only [ht_err, hfx_err])
  have hquot_err : |numApprox / denApprox - numExact / denExact| ≤ P - 2 / 2 ^ 60 := by
    have hid : numApprox / denApprox - numExact / denExact =
        (numApprox - numExact) / denApprox +
        (numExact / denExact) * ((denExact - denApprox) / denApprox) := by
      have hd1 : denApprox ≠ 0 := hden_pos.ne'
      have hd2 : denExact ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hd1, hd2]; ring
    rw [hid]
    have htri := abs_add_le ((numApprox - numExact) / denApprox)
      ((numExact / denExact) * ((denExact - denApprox) / denApprox))
    rw [abs_div (numApprox - numExact) denApprox, abs_mul,
      abs_div (denExact - denApprox) denApprox, abs_of_pos hden_pos] at htri
    have hinv64 : (denApprox)⁻¹ ≤ 64 := by
      have h1 : (1 / 64 : ℝ) ≤ denApprox := by dsimp only [denApprox]; rwa [hdfx_eq]
      rw [inv_eq_one_div]; exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
    have ht1 : |numApprox - numExact| / denApprox ≤
        64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul hinv64 hnum_err (abs_nonneg _) (by norm_num)
    have hden_err : |denExact - denApprox| ≤
        (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
      dsimp only [denApprox, denExact]; rw [hdfx_eq, abs_sub_comm]; exact hd_err_raw
    have ht2 : |numExact / denExact| * (|denExact - denApprox| / denApprox) ≤
        64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by
      have hd_div : |denExact - denApprox| / denApprox ≤
          64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul hinv64 hden_err (abs_nonneg _) (by norm_num)
      calc |numExact / denExact| * (|denExact - denApprox| / denApprox)
          ≤ (D + 2 * U) * (64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) :=
            mul_le_mul hstep_abs hd_div (by positivity) (by linarith only [hD0, hU0])
        _ = 64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by ring
    linarith only [htri, ht1, ht2, hP]
  -- Relate raw / 2^60 to x + numApprox / denApprox:
  have hdfx_pos : 0 < dfx60 := by rw [hdfx_eq]; omega
  generalize htwo60_def : Nat.shiftLeft 2 60 = two60
  generalize hraw_def :
    bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60)) = raw
  have hraw_err : |(raw : ℝ) / 2 ^ 60 - (x + numApprox / denApprox)| ≤ 1 / 2 ^ 60 := by
    rw [← hraw_def]
    have hdr : (0 : ℝ) < dfx60 := by
      have := (Nat.cast_lt (α := ℝ)).mpr hdfx_pos
      rwa [Nat.cast_zero] at this
    cases hblt : Nat.blt t60 fx60
    · rw [bsel_false]
      have hle_tf : fx60 ≤ t60 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (t60 - fx60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (t60 - fx60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (t60 - fx60) 60 : ℕ) : ℝ) = ((t60 : ℝ) - fx60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hle_tf, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = ((t60 : ℝ) - fx60) / dfx60 := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']
      rw [Nat.cast_add, show ((x60 : ℝ) + q) / 2 ^ 60 - (x + numApprox / denApprox) =
        (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 by rw [hnd]; dsimp only [x]; ring]
      have hlo : -(1 / 2 ^ 60) ≤ (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 := by
        have h1 : ((t60 : ℝ) - fx60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      have hhi : (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      exact abs_le.mpr ⟨hlo, by linarith only [hhi]⟩
    · rw [bsel_true]
      have hlt_tf : t60 < fx60 := Eq.mp Nat.blt_eq hblt
      simp only [Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (fx60 - t60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (fx60 - t60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (fx60 - t60) 60 : ℕ) : ℝ) = ((fx60 : ℝ) - t60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hlt_tf.le, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = -(((fx60 : ℝ) - t60) / dfx60) := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']; ring
      have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((fx60 : ℝ) - t60) / dfx60 := by
        rw [div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
      have hne_eq : numExact / denExact = exactNewton eStar x - x := by
        dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
      have hq_le_x60 : q ≤ x60 := by
        have h1 := (abs_le.mp hquot_err).1
        rw [hnd, hne_eq] at h1
        have hlt_x : (q : ℝ) / 2 ^ 60 < (x60 : ℝ) / 2 ^ 60 := by
          have hx_def : x = (x60 : ℝ) / 2 ^ 60 := rfl
          have hc : (0 : ℝ) ≤ 2 / 2 ^ 60 := by positivity
          linarith only [hq_div_le, h1, hexact_ge43, hP_small, hx_def, hc]
        have hlt_nat : (q : ℝ) < x60 := (div_lt_div_iff_of_pos_right hS60).mp hlt_x
        exact ((Nat.cast_lt (α := ℝ)).mp hlt_nat).le
      rw [Nat.cast_sub hq_le_x60]
      rw [show ((x60 : ℝ) - q) / 2 ^ 60 - (x + numApprox / denApprox) =
        ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 by rw [hnd]; dsimp only [x]; ring]
      have hhi : ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
        have h1 : ((fx60 : ℝ) - t60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      exact abs_le.mpr ⟨by linarith only [hq_div_le], hhi⟩
  clear hraw_def
  have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
  have hne_eq : x + numExact / denExact = exactNewton eStar x := by
    dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
  have hraw_exact : |(raw : ℝ) / 2 ^ 60 - exactNewton eStar x| ≤ P - 1 / 2 ^ 60 := by
    have htri := abs_sub_le ((raw : ℝ) / 2 ^ 60) (x + numApprox / denApprox) (x + numExact / denExact)
    have hsub : (x + numApprox / denApprox) - (x + numExact / denExact) =
        numApprox / denApprox - numExact / denExact := by ring
    rw [hsub, hne_eq] at htri
    linarith only [htri, hraw_err, hquot_err]
  have hraw_le_two60 : raw ≤ two60 := by
    have hub : (raw : ℝ) / 2 ^ 60 < 2 := by
      have h1 := (abs_le.mp hraw_exact).2
      have hc : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
      linarith only [h1, hexact_le, he_hi, hP_small, hc]
    have ht : (two60 : ℝ) = 2 * 2 ^ 60 := by
      rw [← htwo60_def, nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlt_R : (raw : ℝ) < two60 := by rw [ht]; linarith [(div_lt_iff₀ hS60).mp hub]
    exact ((Nat.cast_lt (α := ℝ)).mp hlt_R).le
  clear htwo60_def
  have hmin_raw : B.natMin two60 raw = raw := by
    unfold B.natMin
    cases hb : Nat.blt two60 raw
    · rfl
    · have : two60 < raw := Eq.mp Nat.blt_eq hb; omega
  rw [hmin_raw]
  have hc_pos : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
  refine ⟨?_, hraw_exact.trans (by linarith only [hc_pos])⟩
  have hlo := (abs_le.mp hraw_exact).1
  linarith only [hlo, hexact_ge43, hP_small, hc_pos]

end
end YuHalf.Profile.NewtonOk

theorem solution :
    (∀ {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x), exactNewton eStar x ≤ eStar) ∧
    (∀ {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2), eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2) ∧
    (∀ {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10), eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2) ∧
    (∀ {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1), eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D) ∧
    (∀ {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P) := ⟨@YuHalf.Profile.NewtonOk.exactNewton_le, @YuHalf.Profile.NewtonOk.exactNewton_quad_left, @YuHalf.Profile.NewtonOk.exactNewton_quad_right, @YuHalf.Profile.NewtonOk.exactNewton_poly_left, @YuHalf.Profile.NewtonOk.newtonStep60_err⟩
