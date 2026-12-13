-- Prove2me | solution 1 for SymQStab.Half.Certificate.Check2_Reg4_4a_centered
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:04.232507+00:00
-- url     : https://prove2.me/submissions/9b866669-f66d-4713-a684-d439a0292e16


/-
Copyright 2026 Google LLC.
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
import Theorems.hex_6b.hex_99.Thm_SymQStab_Half_Certificate_Check2_Reg123_Analytic
import Theorems.hex_ab.hex_1e.Thm_SymQStab_Half_Certificate_Check2_Reg123_Ball
import Theorems.hex_77.hex_eb.Thm_SymQStab_Half_Certificate_Check2_Reg123_Reg3aSmooth
import Theorems.hex_7c.hex_07.Thm_SymQStab_Half_Certificate_Check2_Reg4_Common
import Theorems.hex_63.hex_1f.Thm_SymQStab_Half_Certificate_Kernel_Check0
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Definitions.hex_6e.hex_59.Def_YuHalf_Kernel_Defs
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_77.hex_43.Def_YuHalf_Cert_JetSound
import Definitions.hex_a6.hex_d3.Def_YuHalf_Cert_Check0Eval
import Definitions.hex_b7.hex_fd.Def_YuHalf_Cert_Check1Eval
import Definitions.hex_12.hex_ae.Def_YuHalf_Cert_Check2Eval
import Definitions.hex_4b.hex_46.Def_YuHalf_Cert_Check3Eval
import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_96.hex_f7.Def_QStab_Stage2_Induction
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
import Definitions.hex_be.hex_ab.Def_YuHalf_Interface_Kernel_Check0
import Definitions.hex_47.hex_f4.Def_YuHalf_Interface_Profile_IsoProfile
import Definitions.hex_46.hex_2d.Def_YuHalf_Interface_Profile_Check1
import Definitions.hex_98.hex_01.Def_YuHalf_Interface_Check2_Reg123_Ball
import Definitions.hex_8a.hex_58.Def_YuHalf_Interface_Check2_Regions123
import Definitions.hex_1d.hex_3d.Def_YuHalf_Interface_Check2_Reg4_Common
import Definitions.hex_3f.hex_e7.Def_YuHalf_Interface_Duality_CSReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
open YuHalf.Check2


namespace YuHalf.Check2
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel
private theorem B.absMax_ok : (∀ {a : B} (h : a.absMax.ok = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.add_ok : (∀ {a b : B} (h : (B.add a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.1
private theorem B.div_ok : (∀ {a b : B} (h : (B.div a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.hull_ok : (∀ {a b : B} (h : (B.hull a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.lowerBall_ok : (∀ {a : B} (h : a.lowerBall.ok = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.mul_ok : (∀ {a b : B} (h : (B.mul a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem B.pos_ok : (∀ {a : B} (h : B.pos a = true), a.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.1
private theorem B.sub_ok : (∀ {a b : B} (h : (B.sub a b).ok = true), a.ok = true ∧ b.ok = true) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.midPt : (∀ {a b : B} (ha : BExact a) (hb : BExact b), BExact (B.midPt a b)) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem BExact.midPt_bounds : (∀ {a b : B} (hle : a.mid ≤ b.mid), a.mid ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.mid) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GJet_d2 : (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 < p) (hp1 : p < 1), Bmem (GJet pB).2.2 (deriv (deriv G_kern) p)) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_fourL : (Bmem fourL (4 * cL_real)) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.1
private theorem Bmem_lbOf : (∀ (a : B), Bmem a a.lbOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.1
private theorem Bmem_mid : (∀ (a : B), Bmem a a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.1
private theorem Bmem_ubOf : (∀ (a : B), Bmem a a.ubOf) := SymQStab.Half.Certificate.Check2_Reg123_Ball.2.2.2.2.1
private theorem D_twoPt_div_d_anti_one : (∀ {p0 p1 d dh : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hddh : d ≤ dh) (hdh1 : dh ≤ 1), D_twoPt p0 p1 dh / dh ≤ D_twoPt p0 p1 d / d) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem D_twoPt_nonneg : (∀ {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1), 0 ≤ D_twoPt p0 p1 d) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.lbOf_eq_mid : (∀ {a : B} (h : ExactPt a), a.lbOf = a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.midPt_bounds : (∀ {a b : B} {u : ℝ} (ha : ExactPt a) (hb : ExactPt b)
    (hlo : a.lbOf ≤ u) (hhi : u ≤ b.ubOf), a.lbOf ≤ (B.midPt a b).mid ∧ (B.midPt a b).mid ≤ b.ubOf) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem ExactPt.ubOf_eq_mid : (∀ {a : B} (h : ExactPt a), a.ubOf = a.mid) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem G_deriv1_eq_deriv : (∀ {p : ℝ} (hp0 : 0 < p), G_deriv1 p = deriv G_kern p) := SymQStab.Half.Certificate.Check2_Reg123_Analytic.2.2.2.1
private theorem abs_sub_le_of_exists_hasDerivAt_Icc : (∀ {f : ℝ → ℝ} {lo hi x y M : ℝ}
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) (hM : 0 ≤ M)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ M), |f y - f x| ≤ M * |y - x|) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_d1 : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_d2 : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[2] G_kern) (deriv^[3] G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_d3 : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt (deriv^[3] G_kern) (deriv^[4] G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem hasDerivAt_G_kern : (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1), HasDerivAt G_kern (deriv G_kern p) p) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem symm_chord_rem_bound : (∀ {H H₁ H₂ H₃ : ℝ → ℝ} {a b m h M : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hlo : a ≤ m - h) (hhi : m + h ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x ∧ |H₃ x| ≤ M), |h * (H₁ (m + h) + H₁ (m - h)) - (H (m + h) - H (m - h))| ≤ (2 / 3) * M * h ^ 3) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem symm_diff_eq_deriv2 : (∀ {H H₁ H₂ : ℝ → ℝ} {a b m z dh : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x), ∃ ξ, a ≤ ξ ∧ ξ ≤ b ∧
      (H (m - (1 / 2 - dh) * z) + H (m + (1 / 2 - dh) * z) - H (m - z / 2) - H (m + z / 2)) /
        (2 * dh * z ^ 2) = (1 - dh) * (-H₂ ξ / 2)) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem symm_diff_z_deriv_bound : (∀ {H H₁ H₂ H₃ H₄ : ℝ → ℝ} {a b m z dh M : ℝ}
    (hz : 0 < z) (hdh0 : 0 < dh) (hdh1 : dh < 1 / 2) (hM : 0 ≤ M)
    (hlo : a ≤ m - z / 2) (hhi : m + z / 2 ≤ b)
    (hH₁ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H (H₁ x) x)
    (hH₂ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₁ (H₂ x) x)
    (hH₃ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₂ (H₃ x) x)
    (hH₄ : ∀ x, a ≤ x → x ≤ b → HasDerivAt H₃ (H₄ x) x ∧ |H₄ x| ≤ M), let c := 1 / 2 - dh
    let Fz := fun w =>
      (H (m - c * w) + H (m + c * w) - H (m - w / 2) - H (m + w / 2)) / (2 * dh * w ^ 2)
    ∃ dFz : ℝ, HasDerivAt Fz dFz z ∧ |dFz| ≤ (z / 24) * M) := SymQStab.Half.Certificate.Check2_Reg4_Common.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end YuHalf.Check2

namespace YuHalf.Kernel
open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check0Eval
private theorem Bmem_GDerivPt : (∀ {pB : B} {p : ℝ} (hp : Bmem pB p) (hp0 : 0 ≤ p) (hp1 : p < 1), Bmem (GDerivPt pB) (G_deriv1 p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GDerivSafe : (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi < 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GDerivSafe pLoB pHiB) (G_deriv1 p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem Bmem_GValEncl : (∀ {pLoB pHiB : B} {pLo pHi p : ℝ}
    (hlo : Bmem pLoB pLo) (hhi : Bmem pHiB pHi)
    (h0 : 0 ≤ pLo) (h1 : pHi ≤ 1) (hp : pLo ≤ p ∧ p ≤ pHi), Bmem (GValEncl pLoB pHiB) (G_kern p)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem G_deriv1_strictAntiOn : (StrictAntiOn G_deriv1 (Set.Ico 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.1
private theorem G_kern_nonneg : (∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1), 0 ≤ G_kern p) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.1
private theorem fSh_real_strictMonoOn : (StrictMonoOn fSh_real (Set.Icc 0 1)) := SymQStab.Half.Certificate.Kernel_Check0.2.2.2.2.2.2.2.2.1
end YuHalf.Kernel

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

private theorem sum_pos_of_midPt_pos {za zb : B} (hza : ExactPt za) (hzb : ExactPt zb)
    (hpos : 0 < (B.midPt za zb).mid) :
    0 < za.lbOf + zb.ubOf := by
  rw [hza.lbOf_eq_mid, hzb.ubOf_eq_mid]
  unfold B.midPt B.mid at hpos
  unfold B.mid
  dsimp only [] at hpos
  have hsh : Nat.shiftRight (Nat.add za.M zb.M) 1 = (za.M + zb.M) / 2 := by
    simp only [Nat.add_eq]
    exact Nat.shiftRight_eq_div_pow _ 1
  rw [hsh] at hpos
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have h1 : (2 : ℝ) ^ 192 < (((za.M + zb.M) / 2 : ℕ) : ℝ) := by
    have := mul_pos hpos hS
    have eq : ((((za.M + zb.M) / 2 : ℕ) : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 =
        (((za.M + zb.M) / 2 : ℕ) : ℝ) - 2 ^ 192 := by field_simp
    linarith
  have hle_div : (((za.M + zb.M) / 2 : ℕ) : ℝ) ≤ ((za.M : ℝ) + zb.M) / 2 := by
    have hnat : ((za.M + zb.M) / 2) * 2 ≤ za.M + zb.M := Nat.div_mul_le_self _ 2
    have hreal : (((za.M + zb.M) / 2 : ℕ) : ℝ) * 2 ≤ (za.M : ℝ) + zb.M := by exact_mod_cast hnat
    linarith
  have hsum : 2 * (2 : ℝ) ^ 192 < (za.M : ℝ) + zb.M := by linarith
  have eq_add : ((za.M : ℝ) - 2 ^ 192) / 2 ^ 96 + ((zb.M : ℝ) - 2 ^ 192) / 2 ^ 96 =
      ((za.M : ℝ) + zb.M - 2 * 2 ^ 192) / 2 ^ 96 := by ring
  rw [eq_add]
  exact div_pos (by linarith) hS

private theorem exists_absMax_bound {a : B} (hok : a.ok = true) :
    ∃ M : ℝ, Bmem a.absMax M ∧ (∀ x, Bmem a x → 0 ≤ M ∧ |x| ≤ M) :=
  ⟨a.absMax.mid, Bmem_mid a.absMax, fun _ hx =>
    ⟨(B.absMax_spec (hx hok)).2.2.1, (B.absMax_spec (hx hok)).2.2.2⟩⟩

private theorem exists_lbOf {a : B} (hok : a.ok = true) :
    ∃ lo : ℝ, Bmem a.lowerBall lo ∧ (∀ x, Bmem a x → lo ≤ x) :=
  ⟨a.lbOf, Bmem_lowerBall_lbOf a, fun x hx => (Bin_iff_Icc a x).mp (hx hok) |>.1⟩

private theorem exists_triple {α β γ : Type*} (p : α × β × γ) :
    ∃ a b c, p = (a, b, c) := by
  rcases p with ⟨a, b, c⟩
  exact ⟨a, b, c, rfl⟩

private def m20Corner (twS p1Hi : B) : B :=
  let (a, b, c) := psiJet twS
  let w0d := B.div (B.add (B.add (B.mul B.three a) (B.mul (B.mul B.five twS) b))
    (B.mul (B.sq twS) c)) B.four
  B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))

private theorem m20Corner_eq (twS p1Hi pj0 pj1 pj2 : B) (hPj : psiJet twS = (pj0, pj1, pj2)) :
    m20Corner twS p1Hi =
      (let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
         (B.mul (B.sq twS) pj2)) B.four
       B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))) := by
  unfold m20Corner
  rw [hPj]

theorem checkReg4aLeaf_centered {b : BandSpec} (hb : b.Valid)
    {ma mb za zb dlB dhB : B} {tag : Nat} {m z d : ℝ}
    (hd0 : 0 < d) (hz0 : 0 < z)
    (hExM : ExactPt ma ∧ ExactPt mb)
    (hExZ : ExactPt za ∧ ExactPt zb)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4aLeaf b.al.toB b.mu.toB ma mb za zb dlB dhB tag = true)
    (hTag0 : (tag == 0) = true)
    (hBox : Box3 ma mb za zb dlB dhB m z d) :
    TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d := by
  set alB := b.al.toB
  set muB := b.mu.toB
  have hal_mem : Bmem alB b.alR := Bmem_RatPair_toB b.al
  have hmu_mem : Bmem muB b.muR := Bmem_RatPair_toB b.mu
  have hal0 : 0 < b.alR := by linarith [hb.al_gt_half]
  have hal1 : 0 < 1 - b.alR := by linarith [hb.al_lt_one]
  have hmu0 : 0 < b.muR := hb.mu_pos
  have hlam0 : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have hcL_pos : 0 < cL_real := by unfold cL_real; norm_num
  have h4cL_pos : 0 < 4 * cL_real := by positivity
  have hs_pos : 0 < s_real d := s_real_pos hd0 (by linarith [hD.d_le_dh, hD.dh_le])

  set maR := ma.lbOf
  set mbR := mb.ubOf
  set zaR := za.lbOf
  set zbR := zb.ubOf
  set dhR := dhB.ubOf
  have hm_box : maR ≤ m ∧ m ≤ mbR := hBox.1
  have hz_box : zaR ≤ z ∧ z ≤ zbR := hBox.2.1
  have hma_mem : Bmem ma maR := Bmem_lbOf ma
  have hmb_mem : Bmem mb mbR := Bmem_ubOf mb
  have hza_mem : Bmem za zaR := Bmem_lbOf za
  have hzb_mem : Bmem zb zbR := Bmem_ubOf zb
  have hdh_mem : Bmem dhB dhR := Bmem_ubOf dhB

  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  set mmR := mm.mid
  set zmR := zm.mid
  have hmm_mem : Bmem mm mmR := Bmem_mid mm
  have hzm_mem : Bmem zm zmR := Bmem_mid zm
  have hmm_bds : maR ≤ mmR ∧ mmR ≤ mbR := hExM.1.midPt_bounds hExM.2 hm_box.1 hm_box.2
  have hzm_bds : zaR ≤ zmR ∧ zmR ≤ zbR := hExZ.1.midPt_bounds hExZ.2 hz_box.1 hz_box.2

  let hm := B.max (B.sub mb mm) (B.sub mm ma)
  let hz := B.max (B.sub zb zm) (B.sub zm za)
  set hmR := max (mbR - mmR) (mmR - maR)
  set hzR := max (zbR - zmR) (zmR - zaR)
  have hhm_mem : Bmem hm hmR :=
    Bmem_max (Bmem_sub hmb_mem hmm_mem) (Bmem_sub hmm_mem hma_mem)
  have hhz_mem : Bmem hz hzR :=
    Bmem_max (Bmem_sub hzb_mem hzm_mem) (Bmem_sub hzm_mem hza_mem)
  have hm_dist : |m - mmR| ≤ hmR := by
    rw [abs_le]
    exact ⟨by linarith [hm_box.1, le_max_right (mbR - mmR) (mmR - maR)],
           by linarith [hm_box.2, le_max_left (mbR - mmR) (mmR - maR)]⟩
  have hz_dist : |z - zmR| ≤ hzR := by
    rw [abs_le]
    exact ⟨by linarith [hz_box.1, le_max_right (zbR - zmR) (zmR - zaR)],
           by linarith [hz_box.2, le_max_left (zbR - zmR) (zmR - zaR)]⟩

  let p0Lo := B.sub ma (B.div zb B.two)
  let p0Hi := B.sub mb (B.div za B.two)
  let p1Lo := B.add ma (B.div za B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let wIv  := B.hull p0Lo p1Hi
  set p0LoR := maR - zbR / 2 with hp0LoR_def
  set p0HiR := mbR - zaR / 2 with hp0HiR_def
  set p1LoR := maR + zaR / 2 with hp1LoR_def
  set p1HiR := mbR + zbR / 2 with hp1HiR_def
  have hp0Lo_mem : Bmem p0Lo p0LoR := Bmem_sub hma_mem (Bmem_div hzb_mem Bmem_two)
  have hp0Hi_mem : Bmem p0Hi p0HiR := Bmem_sub hmb_mem (Bmem_div hza_mem Bmem_two)
  have hp1Lo_mem : Bmem p1Lo p1LoR := Bmem_add hma_mem (Bmem_div hza_mem Bmem_two)
  have hp1Hi_mem : Bmem p1Hi p1HiR := Bmem_add hmb_mem (Bmem_div hzb_mem Bmem_two)

  unfold checkReg4aLeaf at hEval
  change (if band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) then _ else false) = true at hEval
  cases hGuard : band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) with
  | false => rw [if_neg (by rw [hGuard]; decide)] at hEval; cases hEval
  | true =>
  rw [if_pos hGuard] at hEval
  obtain ⟨hp0Lo_posB, hG1⟩ := band_eq_true_iff.mp hGuard
  obtain ⟨hp1Hi_ltB, hG2⟩ := band_eq_true_iff.mp hG1
  obtain ⟨hzm_posB, hdh_posB⟩ := band_eq_true_iff.mp hG2

  have hp0Lo_pos : 0 < p0LoR := B.pos_sound hp0Lo_posB hp0Lo_mem
  have hp1Hi_lt  : p1HiR < 1 := B.lt_sound hp1Hi_ltB hp1Hi_mem Bmem_one
  have hzm_pos   : 0 < zmR   := B.pos_sound hzm_posB hzm_mem
  have hdh_pos   : 0 < dhR   := hD.dh_pos
  have hdh_half  : dhR < 1 / 2 := by linarith [hD.dh_le]
  have hzb_pos   : 0 < zbR   := lt_of_lt_of_le hz0 hz_box.2
  have hsum_z_pos : 0 < zaR + zbR := sum_pos_of_midPt_pos hExZ.1 hExZ.2 hzm_pos

  have hp0_order : p0LoR ≤ p0HiR ∧ p0HiR < p1HiR :=
    ⟨by linarith [hm_box.1, hm_box.2, hz_box.1, hz_box.2], by linarith⟩
  have hp1_order : p0LoR < p1LoR ∧ p1LoR ≤ p1HiR :=
    ⟨by linarith, by linarith [hm_box.1, hm_box.2, hz_box.1, hz_box.2]⟩
  have hw_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem wIv w := fun w hw1 hw2 =>
    Bmem_hull hp0Lo_mem hp1Hi_mem ⟨(min_le_left _ _).trans hw1, hw2.trans (le_max_right _ _)⟩

  set p0 := m - z / 2 with hp0_def
  set p1 := m + z / 2 with hp1_def
  have hp0_in : p0LoR ≤ p0 ∧ p0 ≤ p0HiR := ⟨by linarith, by linarith⟩
  have hp1_in : p1LoR ≤ p1 ∧ p1 ≤ p1HiR := ⟨by linarith, by linarith⟩
  have hp01_lt : p0 < p1 := by linarith
  have hD_nn : 0 ≤ D_twoPt p0 p1 d :=
    D_twoPt_nonneg (by linarith) hp01_lt.le (by linarith) hd0.le (by linarith [hD.d_le_dh, hD.dh_le])

  rw [if_pos hTag0] at hEval
  -- `tag == 0`: 1st-order centered form on `Q(m', z')`
  obtain ⟨ds2, hds2_mem, hds2_nn, hds2_le⟩ := hD.mem_dOverS2
  let ds2LoB := dOverS2Arb dlB
  let p0m := B.sub mm (B.div zm B.two)
  let p1m := B.add mm (B.div zm B.two)
  let g0m := GArb p0m
  let g1m := GArb p1m
  let fzm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
    (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul (B.mul B.two dhB) (B.sq zm))
  let spm := B.add (B.mul alB g1m) (B.mul (B.sub B.one alB) g0m)
  let shzm := B.div (B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))) zm
  let qm := B.sub (B.mul ds2LoB (B.mul fzm spm)) (B.mul muB (B.sq shzm))
  let tw := GTaylor4 wIv
  let gppIv := B.mul B.two tw.c2
  let g3Iv  := B.mul B.six tw.c3
  let b4Iv  := B.mul (B.ofInt 24) tw.c4
  let g4Abs := b4Iv.absMax
  let g3Abs := g3Iv.absMax
  let negGppHalf := B.div (B.neg gppIv) B.two
  let fzIv := B.hull (B.mul (B.sub B.one dhB) negGppHalf) negGppHalf
  let gpW  := GDerivSafe p0Lo p1Hi
  let shzIv := B.sub B.one (B.div gpW fourL)
  let spIv := B.add (B.mul alB (GValEncl p1Lo p1Hi))
    (B.mul (B.sub B.one alB) (GValEncl p0Lo p0Hi))
  let negG3Half := B.div (B.neg g3Iv) B.two
  let dFzDm := B.hull (B.mul (B.sub B.one dhB) negG3Half) negG3Half
  let dFzDzRad := B.mul (B.div zb (B.ofInt 24)) g4Abs
  let dFzDz := B.hull (B.neg dFzDzRad) dFzDzRad
  let dShzDm := B.div (B.neg gppIv) fourL
  let dShzDzRad := B.mul (B.div zb (B.mul (B.ofInt 48) cL)) g3Abs
  let dShzDz := B.hull (B.neg dShzDzRad) dShzDzRad
  let gp0 := GDerivSafe p0Lo p0Hi
  let gp1 := GDerivSafe p1Lo p1Hi
  let dSpDm := B.add (B.mul alB gp1) (B.mul (B.sub B.one alB) gp0)
  let dSpDz := B.div (B.sub (B.mul alB gp1) (B.mul (B.sub B.one alB) gp0)) B.two
  let dQDm := B.sub (B.mul ds2LoB (B.add (B.mul dFzDm spIv) (B.mul fzIv dSpDm)))
    (B.mul (B.mul B.two muB) (B.mul shzIv dShzDm))
  let dQDz := B.sub (B.mul ds2LoB (B.add (B.mul dFzDz spIv) (B.mul fzIv dSpDz)))
    (B.mul (B.mul B.two muB) (B.mul shzIv dShzDz))
  let rad := B.add (B.mul dQDm.absMax hm) (B.mul dQDz.absMax hz)

  change (if B.pos qm then B.pos (B.sub qm.lowerBall rad) else false) = true at hEval
  cases hQmPos : B.pos qm with
  | false => rw [if_neg (by rw [hQmPos]; decide)] at hEval; cases hEval
  | true =>
  rw [if_pos hQmPos] at hEval
  have hSubPos : B.pos (B.sub qm.lowerBall rad) = true := hEval
  clear hEval
  -- Extract `.ok = true` flags from `B.pos (B.sub qm.lowerBall rad) = true`
  have hSubOk : (B.sub qm.lowerBall rad).ok = true := B.pos_ok hSubPos
  obtain ⟨hqmLbOk, hradOk⟩ := B.sub_ok hSubOk
  have hqmOk : qm.ok = true := B.lowerBall_ok hqmLbOk
  obtain ⟨hcmOk, hczOk⟩ := B.add_ok hradOk
  have hdQDmOk : dQDm.ok = true := B.absMax_ok (B.mul_ok hcmOk).1
  have hdQDzOk : dQDz.ok = true := B.absMax_ok (B.mul_ok hczOk).1
  have hdFzDzOk : dFzDz.ok = true :=
    (B.mul_ok (B.add_ok (B.mul_ok (B.sub_ok hdQDzOk).1).2).1).1
  have hdFzDzRadOk : dFzDzRad.ok = true := (B.hull_ok hdFzDzOk).2
  have hb4Ok : b4Iv.ok = true := B.absMax_ok (B.mul_ok hdFzDzRadOk).2
  have hdShzDzOk : dShzDz.ok = true :=
    (B.mul_ok (B.mul_ok (B.sub_ok hdQDzOk).2).2).2
  have hdShzDzRadOk : dShzDzRad.ok = true := (B.hull_ok hdShzDzOk).2
  have hg3Ok : g3Iv.ok = true := B.absMax_ok (B.mul_ok hdShzDzRadOk).2

  -- Uniform bounds on `|G'''|` and `|G''''|` over `[p0LoR, p1HiR]`
  have hw_jet : ∀ w, p0LoR ≤ w → w ≤ p1HiR →
      HasJet4At G_kern (deriv G_kern) (deriv^[2] G_kern) (deriv^[3] G_kern) (deriv^[4] G_kern) w tw :=
    fun w hw1 hw2 => GTaylor4_sound (hw_mem w hw1 hw2) (by linarith) (by linarith)
  have hgpp_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem gppIv (deriv (deriv G_kern) w) := by
    intro w hw1 hw2
    have eq : 2 * (deriv^[2] G_kern w / 2) = deriv (deriv G_kern) w := by
      simp [Function.iterate_succ_apply']; ring
    exact eq ▸ Bmem_mul Bmem_two (hw_jet w hw1 hw2).mem2
  have hg3_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem g3Iv (deriv^[3] G_kern w) := by
    intro w hw1 hw2
    have eq : 6 * (deriv^[3] G_kern w / 6) = deriv^[3] G_kern w := by ring
    exact eq ▸ Bmem_mul Bmem_six (hw_jet w hw1 hw2).mem3
  have hb4_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem b4Iv (deriv^[4] G_kern w) := by
    intro w hw1 hw2
    have eq : (24 : ℝ) * (deriv^[4] G_kern w / 24) = deriv^[4] G_kern w := by ring
    exact eq ▸ Bmem_mul (by simpa using Bmem_ofInt 24) (hw_jet w hw1 hw2).mem4

  obtain ⟨g3M, hg3M_mem, hg3M_spec⟩ := exists_absMax_bound hg3Ok
  obtain ⟨g4M, hg4M_mem, hg4M_spec⟩ := exists_absMax_bound hb4Ok
  have hg3Abs_nn : 0 ≤ g3M := (hg3M_spec _ (hg3_mem p0LoR le_rfl (by linarith))).1
  have hg4Abs_nn : 0 ≤ g4M := (hg4M_spec _ (hb4_mem p0LoR le_rfl (by linarith))).1
  have hg3_abs : ∀ w, p0LoR ≤ w → w ≤ p1HiR → |deriv^[3] G_kern w| ≤ g3M :=
    fun w hw1 hw2 => (hg3M_spec _ (hg3_mem w hw1 hw2)).2
  have hg4_abs : ∀ w, p0LoR ≤ w → w ≤ p1HiR → |deriv^[4] G_kern w| ≤ g4M :=
    fun w hw1 hw2 => (hg4M_spec _ (hb4_mem w hw1 hw2)).2

  -- Define the real centered-form functions `FzR, SpR, ShzR, QR` on `(m', z')`
  let FzR : ℝ → ℝ → ℝ := fun m' z' =>
    (G_kern ((m' - z' / 2) + dhR * z') + G_kern ((m' + z' / 2) - dhR * z') -
      G_kern (m' - z' / 2) - G_kern (m' + z' / 2)) / (2 * dhR * z' ^ 2)
  let SpR : ℝ → ℝ → ℝ := fun m' z' =>
    b.alR * G_kern (m' + z' / 2) + (1 - b.alR) * G_kern (m' - z' / 2)
  let ShzR : ℝ → ℝ → ℝ := fun m' z' =>
    (fSh_real (m' + z' / 2) - fSh_real (m' - z' / 2)) / z'
  let QR : ℝ → ℝ → ℝ := fun m' z' =>
    ds2 * (FzR m' z' * SpR m' z') - b.muR * (ShzR m' z') ^ 2

  -- Midpoint evaluation `Bmem qm (QR mmR zmR)`
  have hp0m_in : p0LoR ≤ mmR - zmR / 2 ∧ mmR - zmR / 2 ≤ p0HiR :=
    ⟨by linarith [hmm_bds.1, hzm_bds.2], by linarith [hmm_bds.2, hzm_bds.1]⟩
  have hp1m_in : p1LoR ≤ mmR + zmR / 2 ∧ mmR + zmR / 2 ≤ p1HiR :=
    ⟨by linarith [hmm_bds.1, hzm_bds.1], by linarith [hmm_bds.2, hzm_bds.2]⟩
  have hdhz_pos : 0 < dhR * zmR := mul_pos hdh_pos hzm_pos
  have hdhz_lt  : dhR * zmR < zmR := by
    have := mul_lt_mul_of_pos_right hdh_half hzm_pos
    linarith
  have hqm_mem : Bmem qm (QR mmR zmR) := by
    have hp0m_mem : Bmem p0m (mmR - zmR / 2) := Bmem_sub hmm_mem (Bmem_div hzm_mem Bmem_two)
    have hp1m_mem : Bmem p1m (mmR + zmR / 2) := Bmem_add hmm_mem (Bmem_div hzm_mem Bmem_two)
    have hg0m_mem : Bmem g0m (G_kern (mmR - zmR / 2)) :=
      Bmem_GArb hp0m_mem (by linarith) (by linarith)
    have hg1m_mem : Bmem g1m (G_kern (mmR + zmR / 2)) :=
      Bmem_GArb hp1m_mem (by linarith) (by linarith)
    have hq0d_mem : Bmem (GArb (B.add p0m (B.mul dhB zm)))
        (G_kern ((mmR - zmR / 2) + dhR * zmR)) :=
      Bmem_GArb (Bmem_add hp0m_mem (Bmem_mul hdh_mem hzm_mem))
        (by linarith) (by linarith)
    have hq1d_mem : Bmem (GArb (B.sub p1m (B.mul dhB zm)))
        (G_kern ((mmR + zmR / 2) - dhR * zmR)) :=
      Bmem_GArb (Bmem_sub hp1m_mem (Bmem_mul hdh_mem hzm_mem))
        (by linarith) (by linarith)
    have hfzm_mem : Bmem fzm (FzR mmR zmR) :=
      Bmem_div (Bmem_sub (Bmem_sub (Bmem_add hq0d_mem hq1d_mem) hg0m_mem) hg1m_mem)
        (Bmem_mul (Bmem_mul Bmem_two hdh_mem) (Bmem_sq hzm_mem))
    have hspm_mem : Bmem spm (SpR mmR zmR) :=
      Bmem_add (Bmem_mul hal_mem hg1m_mem) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hg0m_mem)
    have hshzm_mem : Bmem shzm (ShzR mmR zmR) :=
      Bmem_div (Bmem_sub (Bmem_sub hp1m_mem (Bmem_div hg1m_mem Bmem_fourL))
        (Bmem_sub hp0m_mem (Bmem_div hg0m_mem Bmem_fourL))) hzm_mem
    exact Bmem_sub (Bmem_mul hds2_mem (Bmem_mul hfzm_mem hspm_mem))
      (Bmem_mul hmu_mem (Bmem_sq hshzm_mem))

  -- Common value enclosures of `FzR m' z'`, `SpR m' z'`, `ShzR m' z'` on the box (`z' > 0`)
  have hValEncl : ∀ m' z', maR ≤ m' → m' ≤ mbR → zaR ≤ z' → z' ≤ zbR → 0 < z' →
      Bmem fzIv (FzR m' z') ∧ Bmem spIv (SpR m' z') ∧ Bmem shzIv (ShzR m' z') := by
    intro m' z' hm1 hm2 hz1 hz2 hz_pos
    have hq0 : p0LoR ≤ m' - z' / 2 ∧ m' - z' / 2 ≤ p0HiR := ⟨by linarith, by linarith⟩
    have hq1 : p1LoR ≤ m' + z' / 2 ∧ m' + z' / 2 ≤ p1HiR := ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨ξ, hξ1, hξ2, hFz_eq⟩ := symm_diff_eq_deriv2 hz_pos hdh_pos hdh_half
        hq0.1 (hq1.2)
        (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
        (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
      have harg1 : m' - (1 / 2 - dhR) * z' = (m' - z' / 2) + dhR * z' := by ring
      have harg2 : m' + (1 / 2 - dhR) * z' = (m' + z' / 2) - dhR * z' := by ring
      rw [harg1, harg2] at hFz_eq
      have hneg_mem : Bmem negGppHalf (-deriv (deriv G_kern) ξ / 2) :=
        Bmem_div (Bmem_neg (hgpp_mem ξ hξ1 hξ2)) Bmem_two
      have hlhs_mem : Bmem (B.mul (B.sub B.one dhB) negGppHalf) (FzR m' z') := by
        unfold FzR; rw [hFz_eq]
        exact Bmem_mul (Bmem_sub Bmem_one hdh_mem) hneg_mem
      exact Bmem_hull_left hlhs_mem fun hok => ⟨_, hneg_mem hok⟩
    · exact Bmem_add
        (Bmem_mul hal_mem (Bmem_GValEncl hp1Lo_mem hp1Hi_mem (by linarith) (by linarith) hq1))
        (Bmem_mul (Bmem_sub Bmem_one hal_mem)
          (Bmem_GValEncl hp0Lo_mem hp0Hi_mem (by linarith) (by linarith) hq0))
    · have hq_lt : m' - z' / 2 < m' + z' / 2 := by linarith
      have hG_cont : ContinuousOn G_kern (Set.Icc (m' - z' / 2) (m' + z' / 2)) := fun x hx =>
        (hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G_kern (deriv G_kern) hq_lt hG_cont
        (fun x hx => hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2]))
      have hξ_in : p0LoR ≤ ξ ∧ ξ ≤ p1HiR := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hgp_mem : Bmem gpW (deriv G_kern ξ) := by
        rw [← G_deriv1_eq_deriv (by linarith)]
        exact Bmem_GDerivSafe hp0Lo_mem hp1Hi_mem (by linarith) hp1Hi_lt hξ_in
      have hlen : (m' + z' / 2) - (m' - z' / 2) = z' := by ring
      rw [hlen] at hslope
      have hShz_eq : ShzR m' z' = 1 - deriv G_kern ξ / (4 * cL_real) := by
        have hG_diff : G_kern (m' + z' / 2) - G_kern (m' - z' / 2) = deriv G_kern ξ * z' := by
          rw [hslope, div_mul_cancel₀ _ hz_pos.ne']
        have hnum : fSh_real (m' + z' / 2) - fSh_real (m' - z' / 2) =
            z' - (G_kern (m' + z' / 2) - G_kern (m' - z' / 2)) / (4 * cL_real) := by
          unfold fSh_real; ring
        dsimp only [ShzR]
        rw [hnum, hG_diff, div_eq_iff hz_pos.ne']
        ring
      rw [hShz_eq]
      exact Bmem_sub Bmem_one (Bmem_div hgp_mem Bmem_fourL)

  obtain ⟨dQDmM, hdQDmM_mem, hdQDmM_spec⟩ := exists_absMax_bound hdQDmOk
  obtain ⟨dQDzM, hdQDzM_mem, hdQDzM_spec⟩ := exists_absMax_bound hdQDzOk
  obtain ⟨qmLo, hqmLo_mem, hqmLo_le⟩ := exists_lbOf hqmOk

  -- Step 1: 1D MVT in `m'` from `mmR` to `m` at fixed `zmR`
  have hm_partial : ∀ m', maR ≤ m' → m' ≤ mbR →
      ∃ dQm : ℝ, HasDerivAt (fun x => QR x zmR) dQm m' ∧ |dQm| ≤ dQDmM := by
    intro m' hm1 hm2
    obtain ⟨hFz_v, hSp_v, hShz_v⟩ := hValEncl m' zmR hm1 hm2 hzm_bds.1 hzm_bds.2 hzm_pos
    have hq0 : p0LoR ≤ m' - zmR / 2 ∧ m' - zmR / 2 ≤ p0HiR :=
      ⟨by linarith [hzm_bds.2], by linarith [hzm_bds.1]⟩
    have hq1 : p1LoR ≤ m' + zmR / 2 ∧ m' + zmR / 2 ≤ p1HiR :=
      ⟨by linarith [hzm_bds.1], by linarith [hzm_bds.2]⟩
    -- `∂_m FzR`
    set dFz_m := (deriv G_kern ((m' - zmR / 2) + dhR * zmR) +
      deriv G_kern ((m' + zmR / 2) - dhR * zmR) -
      deriv G_kern (m' - zmR / 2) - deriv G_kern (m' + zmR / 2)) / (2 * dhR * zmR ^ 2)
    have hdFz_deriv : HasDerivAt (fun x => FzR x zmR) dFz_m m' := by
      have h1 : HasDerivAt (fun x => G_kern ((x - zmR / 2) + dhR * zmR))
          (deriv G_kern ((m' - zmR / 2) + dhR * zmR) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
          (((hasDerivAt_id m').sub_const (zmR / 2)).add_const (dhR * zmR))
      have h2 : HasDerivAt (fun x => G_kern ((x + zmR / 2) - dhR * zmR))
          (deriv G_kern ((m' + zmR / 2) - dhR * zmR) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
          (((hasDerivAt_id m').add_const (zmR / 2)).sub_const (dhR * zmR))
      have h3 : HasDerivAt (fun x => G_kern (x - zmR / 2)) (deriv G_kern (m' - zmR / 2) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
          ((hasDerivAt_id m').sub_const (zmR / 2))
      have h4 : HasDerivAt (fun x => G_kern (x + zmR / 2)) (deriv G_kern (m' + zmR / 2) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
          ((hasDerivAt_id m').add_const (zmR / 2))
      exact ((((h1.add h2).sub h3).sub h4).div_const (2 * dhR * zmR ^ 2)).congr_deriv
        (by unfold dFz_m; ring)
    have hdFz_mem : Bmem dFzDm dFz_m := by
      obtain ⟨ξ, hξ1, hξ2, heq⟩ := symm_diff_eq_deriv2
        (H := deriv G_kern) (H₁ := deriv (deriv G_kern)) (H₂ := deriv^[3] G_kern)
        hzm_pos hdh_pos hdh_half hq0.1 hq1.2
        (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
        (fun x hx1 hx2 => hasDerivAt_G_d2 (by linarith) (by linarith))
      have ha1 : m' - (1 / 2 - dhR) * zmR = (m' - zmR / 2) + dhR * zmR := by ring
      have ha2 : m' + (1 / 2 - dhR) * zmR = (m' + zmR / 2) - dhR * zmR := by ring
      rw [ha1, ha2] at heq
      have hneg_mem : Bmem negG3Half (-deriv^[3] G_kern ξ / 2) :=
        Bmem_div (Bmem_neg (hg3_mem ξ hξ1 hξ2)) Bmem_two
      have hlhs : Bmem (B.mul (B.sub B.one dhB) negG3Half) dFz_m := by
        unfold dFz_m; rw [heq]
        exact Bmem_mul (Bmem_sub Bmem_one hdh_mem) hneg_mem
      exact Bmem_hull_left hlhs fun hok => ⟨_, hneg_mem hok⟩
    -- `∂_m SpR`
    set dSp_m := b.alR * deriv G_kern (m' + zmR / 2) + (1 - b.alR) * deriv G_kern (m' - zmR / 2)
    have hdSp_deriv : HasDerivAt (fun x => SpR x zmR) dSp_m m' := by
      have h1 : HasDerivAt (fun x => G_kern (x + zmR / 2)) (deriv G_kern (m' + zmR / 2) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').add_const _)
      have h0 : HasDerivAt (fun x => G_kern (x - zmR / 2)) (deriv G_kern (m' - zmR / 2) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').sub_const _)
      exact ((h1.const_mul b.alR).add (h0.const_mul (1 - b.alR))).congr_deriv
        (by unfold dSp_m; ring)
    have hgp0_v : Bmem gp0 (deriv G_kern (m' - zmR / 2)) := by
      rw [← G_deriv1_eq_deriv (by linarith)]
      exact Bmem_GDerivSafe hp0Lo_mem hp0Hi_mem (by linarith) (by linarith) hq0
    have hgp1_v : Bmem gp1 (deriv G_kern (m' + zmR / 2)) := by
      rw [← G_deriv1_eq_deriv (by linarith)]
      exact Bmem_GDerivSafe hp1Lo_mem hp1Hi_mem (by linarith) hp1Hi_lt hq1
    have hdSp_mem : Bmem dSpDm dSp_m :=
      Bmem_add (Bmem_mul hal_mem hgp1_v) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hgp0_v)
    -- `∂_m ShzR`
    set dShz_m := -(deriv G_kern (m' + zmR / 2) - deriv G_kern (m' - zmR / 2)) / (4 * cL_real * zmR)
    have hdShz_deriv : HasDerivAt (fun x => ShzR x zmR) dShz_m m' := by
      have h1 : HasDerivAt (fun x => G_kern (x + zmR / 2)) (deriv G_kern (m' + zmR / 2) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').add_const _)
      have h0 : HasDerivAt (fun x => G_kern (x - zmR / 2)) (deriv G_kern (m' - zmR / 2) * 1) m' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').sub_const _)
      have hf1 : HasDerivAt (fun x => fSh_real (x + zmR / 2))
          (1 - deriv G_kern (m' + zmR / 2) * 1 / (4 * cL_real)) m' :=
        ((hasDerivAt_id m').add_const (zmR / 2)).sub (h1.div_const (4 * cL_real))
      have hf0 : HasDerivAt (fun x => fSh_real (x - zmR / 2))
          (1 - deriv G_kern (m' - zmR / 2) * 1 / (4 * cL_real)) m' :=
        ((hasDerivAt_id m').sub_const (zmR / 2)).sub (h0.div_const (4 * cL_real))
      exact ((hf1.sub hf0).div_const zmR).congr_deriv
        (by unfold dShz_m; field_simp [hzm_pos.ne', h4cL_pos.ne']; ring)
    have hdShz_mem : Bmem dShzDm dShz_m := by
      have hq_lt : m' - zmR / 2 < m' + zmR / 2 := by linarith
      have hGp_cont : ContinuousOn (deriv G_kern) (Set.Icc (m' - zmR / 2) (m' + zmR / 2)) :=
        fun x hx => (hasDerivAt_G_d1 (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv G_kern) (deriv (deriv G_kern))
        hq_lt hGp_cont (fun x hx => hasDerivAt_G_d1 (by linarith [hx.1]) (by linarith [hx.2]))
      have hlen : (m' + zmR / 2) - (m' - zmR / 2) = zmR := by ring
      rw [hlen] at hslope
      have heq : dShz_m = -deriv (deriv G_kern) ξ / (4 * cL_real) := by
        unfold dShz_m
        have hdiff : deriv G_kern (m' + zmR / 2) - deriv G_kern (m' - zmR / 2) =
            deriv (deriv G_kern) ξ * zmR := by rw [hslope, div_mul_cancel₀ _ hzm_pos.ne']
        rw [hdiff]; field_simp [hzm_pos.ne', h4cL_pos.ne']
      rw [heq]
      exact Bmem_div (Bmem_neg (hgpp_mem ξ (by linarith [hξ.1]) (by linarith [hξ.2]))) Bmem_fourL
    -- Assemble `∂_m QR`
    set dQm := ds2 * (dFz_m * SpR m' zmR + FzR m' zmR * dSp_m) -
      2 * b.muR * (ShzR m' zmR * dShz_m)
    refine ⟨dQm, ?_, ?_⟩
    · have hprod := (hdFz_deriv.mul hdSp_deriv).const_mul ds2
      have hsq : HasDerivAt (fun x => (ShzR x zmR) ^ 2) (2 * ShzR m' zmR ^ (2 - 1) * dShz_m) m' :=
        hdShz_deriv.pow 2
      exact (hprod.sub (hsq.const_mul b.muR)).congr_deriv
        (by simp only [Nat.reduceSub, pow_one]; unfold dQm; ring)
    · have hdQm_mem : Bmem dQDm dQm :=
        Bmem_sub (Bmem_mul hds2_mem (Bmem_add (Bmem_mul hdFz_mem hSp_v) (Bmem_mul hFz_v hdSp_mem)))
          (Bmem_mul (Bmem_mul Bmem_two hmu_mem) (Bmem_mul hShz_v hdShz_mem))
      exact (hdQDmM_spec _ hdQm_mem).2

  -- Step 2: 1D MVT in `z'` from `zmR` to `z` at fixed `m`
  set zMin := min z zmR
  have hzMin_pos : 0 < zMin := lt_min hz0 hzm_pos
  have hz_partial : ∀ z', zMin ≤ z' → z' ≤ zbR →
      ∃ dQz : ℝ, HasDerivAt (fun w => QR m w) dQz z' ∧ |dQz| ≤ dQDzM := by
    intro z' hz1 hz2
    have hz'_pos : 0 < z' := lt_of_lt_of_le hzMin_pos hz1
    have hza_le : zaR ≤ z' := (le_min hz_box.1 hzm_bds.1).trans hz1
    obtain ⟨hFz_v, hSp_v, hShz_v⟩ := hValEncl m z' hm_box.1 hm_box.2 hza_le hz2 hz'_pos
    have hq0 : p0LoR ≤ m - z' / 2 ∧ m - z' / 2 ≤ p0HiR :=
      ⟨by linarith [hm_box.1], by linarith [hm_box.2]⟩
    have hq1 : p1LoR ≤ m + z' / 2 ∧ m + z' / 2 ≤ p1HiR :=
      ⟨by linarith [hm_box.1], by linarith [hm_box.2]⟩
    -- `∂_z FzR`
    obtain ⟨dFz_z, hdFz_deriv', hdFz_abs⟩ := symm_diff_z_deriv_bound
      (H := G_kern) (H₁ := deriv G_kern) (H₂ := deriv (deriv G_kern))
      (H₃ := deriv^[3] G_kern) (H₄ := deriv^[4] G_kern)
      (a := p0LoR) (b := p1HiR) (m := m) (z := z') (dh := dhR) (M := g4M)
      hz'_pos hdh_pos hdh_half hg4Abs_nn hq0.1 hq1.2
      (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
      (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
      (fun x hx1 hx2 => hasDerivAt_G_d2 (by linarith) (by linarith))
      (fun x hx1 hx2 => ⟨hasDerivAt_G_d3 (by linarith) (by linarith), hg4_abs x hx1 hx2⟩)
    have hdFz_deriv : HasDerivAt (fun w => FzR m w) dFz_z z' := by
      refine hdFz_deriv'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
      dsimp only [FzR]
      have h1 : (m - w / 2) + dhR * w = m - (1 / 2 - dhR) * w := by ring
      have h2 : (m + w / 2) - dhR * w = m + (1 / 2 - dhR) * w := by ring
      rw [h1, h2]
    have hdFz_rad_mem : Bmem dFzDzRad ((zbR / 24) * g4M) :=
      Bmem_mul (Bmem_div hzb_mem (by simpa using Bmem_ofInt 24)) hg4M_mem
    have hdFz_le : |dFz_z| ≤ (zbR / 24) * g4M :=
      hdFz_abs.trans (mul_le_mul_of_nonneg_right (by linarith) hg4Abs_nn)
    have hdFz_mem : Bmem dFzDz dFz_z := by
      have hrad_nn : 0 ≤ (zbR / 24) * g4M := by positivity
      exact Bmem_hull (Bmem_neg hdFz_rad_mem) hdFz_rad_mem
        ⟨by rw [min_eq_left (by linarith)]; exact (abs_le.mp hdFz_le).1,
         by rw [max_eq_right (by linarith)]; exact (abs_le.mp hdFz_le).2⟩
    have hi_add : HasDerivAt (fun w => m + w / 2) (1 / 2) z' :=
      ((hasDerivAt_const z' m).add ((hasDerivAt_id z').div_const 2)).congr_deriv (by ring)
    have hi_sub : HasDerivAt (fun w => m - w / 2) (-1 / 2) z' :=
      ((hasDerivAt_const z' m).sub ((hasDerivAt_id z').div_const 2)).congr_deriv (by ring)
    have hG_add : HasDerivAt (fun w => G_kern (m + w / 2)) (deriv G_kern (m + z' / 2) * (1 / 2)) z' :=
      (hasDerivAt_G_kern (by linarith) (by linarith)).comp z' hi_add
    have hG_sub : HasDerivAt (fun w => G_kern (m - w / 2)) (deriv G_kern (m - z' / 2) * (-1 / 2)) z' :=
      (hasDerivAt_G_kern (by linarith) (by linarith)).comp z' hi_sub
    -- `∂_z SpR`
    set dSp_z := (b.alR * deriv G_kern (m + z' / 2) - (1 - b.alR) * deriv G_kern (m - z' / 2)) / 2
    have hdSp_deriv : HasDerivAt (fun w => SpR m w) dSp_z z' :=
      ((hG_add.const_mul b.alR).add (hG_sub.const_mul (1 - b.alR))).congr_deriv
        (by unfold dSp_z; ring)
    have hgp0_v : Bmem gp0 (deriv G_kern (m - z' / 2)) := by
      rw [← G_deriv1_eq_deriv (by linarith)]
      exact Bmem_GDerivSafe hp0Lo_mem hp0Hi_mem (by linarith) (by linarith) hq0
    have hgp1_v : Bmem gp1 (deriv G_kern (m + z' / 2)) := by
      rw [← G_deriv1_eq_deriv (by linarith)]
      exact Bmem_GDerivSafe hp1Lo_mem hp1Hi_mem (by linarith) hp1Hi_lt hq1
    have hdSp_mem : Bmem dSpDz dSp_z :=
      Bmem_div (Bmem_sub (Bmem_mul hal_mem hgp1_v) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hgp0_v)) Bmem_two
    -- `∂_z ShzR`
    set rem := (z' / 2) * (deriv G_kern (m + z' / 2) + deriv G_kern (m - z' / 2)) -
      (G_kern (m + z' / 2) - G_kern (m - z' / 2))
    set dShz_z := -rem / (4 * cL_real * z' ^ 2)
    have hdShz_deriv : HasDerivAt (fun w => ShzR m w) dShz_z z' := by
      have hf1 : HasDerivAt (fun w => fSh_real (m + w / 2))
          (1 / 2 - deriv G_kern (m + z' / 2) * (1 / 2) / (4 * cL_real)) z' :=
        hi_add.sub (hG_add.div_const (4 * cL_real))
      have hf0 : HasDerivAt (fun w => fSh_real (m - w / 2))
          (-1 / 2 - deriv G_kern (m - z' / 2) * (-1 / 2) / (4 * cL_real)) z' :=
        hi_sub.sub (hG_sub.div_const (4 * cL_real))
      exact ((hf1.sub hf0).div (hasDerivAt_id z') hz'_pos.ne').congr_deriv (by
        simp only [Pi.sub_apply, id_eq]
        unfold dShz_z rem fSh_real
        field_simp [hz'_pos.ne', h4cL_pos.ne']
        ring)
    have hrem_bnd := symm_chord_rem_bound
      (H := G_kern) (H₁ := deriv G_kern) (H₂ := deriv (deriv G_kern)) (H₃ := deriv^[3] G_kern)
      (a := p0LoR) (b := p1HiR) (m := m) (h := z' / 2) (M := g3M)
      (by positivity) hg3Abs_nn hq0.1 hq1.2
      (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
      (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
      (fun x hx1 hx2 => ⟨hasDerivAt_G_d2 (by linarith) (by linarith), hg3_abs x hx1 hx2⟩)
    have hdShz_le : |dShz_z| ≤ (zbR / (48 * cL_real)) * g3M := by
      unfold dShz_z
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 4 * cL_real * z' ^ 2)]
      rw [div_le_iff₀ (by positivity : 0 < 4 * cL_real * z' ^ 2)]
      have h1 : (2 / 3) * g3M * (z' / 2) ^ 3 ≤
          (zbR / (48 * cL_real)) * g3M * (4 * cL_real * z' ^ 2) := by
        have eq : (zbR / (48 * cL_real)) * g3M * (4 * cL_real * z' ^ 2) -
            (2 / 3) * g3M * (z' / 2) ^ 3 =
            (zbR - z') * g3M * z' ^ 2 / 12 := by
          field_simp [hcL_pos.ne']; ring
        linarith [show 0 ≤ (zbR - z') * g3M * z' ^ 2 / 12 by
          exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hg3Abs_nn) (sq_nonneg z')) (by norm_num)]
      exact hrem_bnd.trans h1
    have hdShz_rad_mem : Bmem dShzDzRad ((zbR / (48 * cL_real)) * g3M) :=
      Bmem_mul (Bmem_div hzb_mem (Bmem_mul (by simpa using Bmem_ofInt 48) Bmem_cL))
        hg3M_mem
    have hdShz_mem : Bmem dShzDz dShz_z := by
      have hrad_nn : 0 ≤ (zbR / (48 * cL_real)) * g3M := by positivity
      exact Bmem_hull (Bmem_neg hdShz_rad_mem) hdShz_rad_mem
        ⟨by rw [min_eq_left (by linarith)]; exact (abs_le.mp hdShz_le).1,
         by rw [max_eq_right (by linarith)]; exact (abs_le.mp hdShz_le).2⟩
    -- Assemble `∂_z QR`
    set dQz := ds2 * (dFz_z * SpR m z' + FzR m z' * dSp_z) -
      2 * b.muR * (ShzR m z' * dShz_z)
    refine ⟨dQz, ?_, ?_⟩
    · have hprod := (hdFz_deriv.mul hdSp_deriv).const_mul ds2
      have hsq : HasDerivAt (fun w => (ShzR m w) ^ 2) (2 * ShzR m z' ^ (2 - 1) * dShz_z) z' :=
        hdShz_deriv.pow 2
      exact (hprod.sub (hsq.const_mul b.muR)).congr_deriv
        (by simp only [Nat.reduceSub, pow_one]; unfold dQz; ring)
    · have hdQz_mem : Bmem dQDz dQz :=
        Bmem_sub (Bmem_mul hds2_mem (Bmem_add (Bmem_mul hdFz_mem hSp_v) (Bmem_mul hFz_v hdSp_mem)))
          (Bmem_mul (Bmem_mul Bmem_two hmu_mem) (Bmem_mul hShz_v hdShz_mem))
      exact (hdQDzM_spec _ hdQz_mem).2

  -- Combine both 1D MVT steps with `B.pos (B.sub qm.lowerBall rad) = true`
  have hdQDm_nn : 0 ≤ dQDmM := by
    obtain ⟨_, _, hbnd⟩ := hm_partial mmR hmm_bds.1 hmm_bds.2
    exact (abs_nonneg _).trans hbnd
  have hdQDz_nn : 0 ≤ dQDzM := by
    obtain ⟨_, _, hbnd⟩ := hz_partial zmR (min_le_right _ _) hzm_bds.2
    exact (abs_nonneg _).trans hbnd
  have hstep_m : |QR m zmR - QR mmR zmR| ≤ dQDmM * hmR :=
    (abs_sub_le_of_exists_hasDerivAt_Icc hmm_bds hm_box hdQDm_nn hm_partial).trans
      (mul_le_mul_of_nonneg_left hm_dist hdQDm_nn)
  have hstep_z : |QR m z - QR m zmR| ≤ dQDzM * hzR :=
    (abs_sub_le_of_exists_hasDerivAt_Icc
      ⟨min_le_right _ _, hzm_bds.2⟩ ⟨min_le_left _ _, hz_box.2⟩
      hdQDz_nn hz_partial).trans (mul_le_mul_of_nonneg_left hz_dist hdQDz_nn)

  have hqm_lb : qmLo ≤ QR mmR zmR := hqmLo_le _ hqm_mem
  have hrad_mem : Bmem rad (dQDmM * hmR + dQDzM * hzR) :=
    Bmem_add (Bmem_mul hdQDmM_mem hhm_mem)
      (Bmem_mul hdQDzM_mem hhz_mem)
  have hQ_pos : 0 < QR m z := by
    have hpos := B.pos_sound hSubPos (Bmem_sub hqmLo_mem hrad_mem)
    have htri : QR mmR zmR - QR m z ≤ |QR m zmR - QR mmR zmR| + |QR m z - QR m zmR| := by
      linarith [neg_abs_le (QR m zmR - QR mmR zmR), neg_abs_le (QR m z - QR m zmR)]
    linarith

  -- Deduce `TwoPtIneq` from `0 < QR m z`
  refine ⟨hD_nn, ?_⟩
  have hFz_eq_D : FzR m z = D_twoPt p0 p1 dhR / (dhR * z ^ 2) := by
    dsimp only [FzR, p0, p1]
    unfold D_twoPt
    have e1 : (m + z / 2) - (m - z / 2) = z := by ring
    rw [e1, div_div, mul_assoc]
  have hFz_nn : 0 ≤ FzR m z := by
    rw [hFz_eq_D]
    exact div_nonneg (D_twoPt_nonneg (by linarith) hp01_lt.le (by linarith) hdh_pos.le (by linarith))
      (by positivity)
  have hFz_le : FzR m z ≤ D_twoPt p0 p1 d / (d * z ^ 2) := by
    rw [hFz_eq_D]
    have hanti := D_twoPt_div_d_anti_one (by linarith) hp01_lt.le (by linarith)
      hd0 hD.d_le_dh (by linarith)
    have hdiv := div_le_div_of_nonneg_right hanti (sq_nonneg z)
    simpa [div_div] using hdiv
  have hSp_eq : SpR m z = Spair_twoPt b.alR p0 p1 := rfl
  have hSp_nn : 0 ≤ Spair_twoPt b.alR p0 p1 := by
    unfold Spair_twoPt
    have hg0 := G_kern_nonneg (p := p0) (by linarith) (by linarith)
    have hg1 := G_kern_nonneg (p := p1) (by linarith) (by linarith)
    positivity
  have hShz_eq : ShzR m z = sh_twoPt p0 p1 / z := rfl
  have hprod_le : ds2 * (FzR m z * SpR m z) ≤
      (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / (d * z ^ 2)) * Spair_twoPt b.alR p0 p1) := by
    rw [hSp_eq]
    exact mul_le_mul hds2_le (mul_le_mul_of_nonneg_right hFz_le hSp_nn)
      (mul_nonneg hFz_nn hSp_nn) (by positivity)
  have hlt_main : b.muR * (sh_twoPt p0 p1 / z) ^ 2 <
      (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / (d * z ^ 2)) * Spair_twoPt b.alR p0 p1) := by
    unfold QR at hQ_pos
    rw [hShz_eq] at hQ_pos
    linarith
  have hsz_pos : 0 < (s_real d) ^ 2 * z ^ 2 := by positivity
  have hmul := (mul_lt_mul_of_pos_right hlt_main hsz_pos).le
  have hlhs : b.muR * (sh_twoPt p0 p1 / z) ^ 2 * ((s_real d) ^ 2 * z ^ 2) =
      b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by
    field_simp [hz0.ne']
  have hrhs : (d / (s_real d) ^ 2) *
      ((D_twoPt p0 p1 d / (d * z ^ 2)) * Spair_twoPt b.alR p0 p1) * ((s_real d) ^ 2 * z ^ 2) =
      D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 := by
    field_simp [hs_pos.ne', hd0.ne', hz0.ne']
  rw [hlhs, hrhs] at hmul
  have hextra : 0 ≤ D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) := by positivity
  linarith [show D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) =
    D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 + D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) by ring]

end YuHalf.Check2

theorem solution {b : BandSpec} (hb : b.Valid)
    {ma mb za zb dlB dhB : B} {tag : Nat} {m z d : ℝ}
    (hd0 : 0 < d) (hz0 : 0 < z)
    (hExM : ExactPt ma ∧ ExactPt mb)
    (hExZ : ExactPt za ∧ ExactPt zb)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4aLeaf b.al.toB b.mu.toB ma mb za zb dlB dhB tag = true)
    (hTag0 : (tag == 0) = true)
    (hBox : Box3 ma mb za zb dlB dhB m z d) :
    TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d := YuHalf.Check2.checkReg4aLeaf_centered hb hd0 hz0 hExM hExZ hD hEval hTag0 hBox
