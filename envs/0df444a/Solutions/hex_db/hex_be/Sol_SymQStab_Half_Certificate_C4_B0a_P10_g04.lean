-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P10_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:07:59.095155+00:00
-- url     : https://prove2.me/submissions/301e12c0-aa6f-47a6-842f-c8e96a041ae3

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0a_sub_157_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190801437 190801437) (.lf 230140747 230140747)) (.spT (.lf 190409179 190409179) (.lf 229725261 229725261))) (.spC (.spT (.lf 269480057 269480057) (.lf 283663332 294304949)) (.spT (.lf 269041343 269041343) (.lf 283247607 293750648)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190096467 190096467) (.lf 229403401 229403401)) (.spT (.lf 189857036 189857036) (.lf 229167800 229167800))) (.spC (.spT (.lf 268710335 268710335) (.lf 283118253 293221751)) (.spT (.lf 268478564 268478564) (.lf 282842578 293083913)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189685314 189685314) (.lf 229011908 229011908)) (.spT (.lf 189576329 189576329) (.lf 228929882 228929882))) (.spC (.spT (.lf 268338502 268338502) (.lf 282557972 293031998)) (.spT (.lf 268283436 268283436) (.lf 282419936 293031998)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189525637 189525637) (.lf 228916500 228916500)) (.spT (.lf 189529251 189529251) (.lf 228967077 228967077))) (.spC (.spT (.lf 268307363 268307363) (.lf 282420004 293142783)) (.spT (.lf 268404903 268404903) (.lf 282420004 293280751)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189583588 189583588) (.lf 229077403 229077403)) (.spT (.lf 189685417 189685417) (.lf 229243687 229243687))) (.spC (.spT (.lf 268571219 268571219) (.lf 282551180 293542529)) (.spT (.lf 268801958 268801958) (.lf 282965478 293680628)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 189831823 189831823) (.lf 229462505 229462505)) (.spT (.lf 190020168 190020168) (.lf 229730759 229730759))) (.spC (.spT (.lf 269093187 269093187) (.lf 283380316 293980706)) (.spT (.lf 269441351 269441351) (.lf 283657055 294257445)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190248059 190248059) (.lf 230045644 230045644)) (.spT (.lf 190513326 190513326) (.lf 230404610 230404610))) (.spC (.spT (.lf 269843228 269843228) (.lf 284212163 294601368)) (.spT (.lf 270295895 270295895) (.lf 284767808 295018102)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_157_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190813992 190813992) (.lf 230805342 230805342)) (.spT (.lf 191148258 191148258) (.lf 231245731 231245731))) (.spC (.spT (.lf 270796693 270796693) (.lf 285324539 295603568)) (.spT (.lf 271343204 271343204) (.lf 286021813 296021933)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_157 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 190801437 190801437) (.lf 230140747 230140747)) (.spT (.lf 190409179 190409179) (.lf 229725261 229725261))) (.spC (.spT (.lf 269480057 269480057) (.lf 283663332 294304949)) (.spT (.lf 269041343 269041343) (.lf 283247607 293750648)))) (.spT (.spC (.spT (.lf 190096467 190096467) (.lf 229403401 229403401)) (.spT (.lf 189857036 189857036) (.lf 229167800 229167800))) (.spC (.spT (.lf 268710335 268710335) (.lf 283118253 293221751)) (.spT (.lf 268478564 268478564) (.lf 282842578 293083913))))) (.spC (.spT (.spC (.spT (.lf 189685314 189685314) (.lf 229011908 229011908)) (.spT (.lf 189576329 189576329) (.lf 228929882 228929882))) (.spC (.spT (.lf 268338502 268338502) (.lf 282557972 293031998)) (.spT (.lf 268283436 268283436) (.lf 282419936 293031998)))) (.spT (.spC (.spT (.lf 189525637 189525637) (.lf 228916500 228916500)) (.spT (.lf 189529251 189529251) (.lf 228967077 228967077))) (.spC (.spT (.lf 268307363 268307363) (.lf 282420004 293142783)) (.spT (.lf 268404903 268404903) (.lf 282420004 293280751)))))) (.spC (.spC (.spT (.spC (.spT (.lf 189583588 189583588) (.lf 229077403 229077403)) (.spT (.lf 189685417 189685417) (.lf 229243687 229243687))) (.spC (.spT (.lf 268571219 268571219) (.lf 282551180 293542529)) (.spT (.lf 268801958 268801958) (.lf 282965478 293680628)))) (.spT (.spC (.spT (.lf 189831823 189831823) (.lf 229462505 229462505)) (.spT (.lf 190020168 190020168) (.lf 229730759 229730759))) (.spC (.spT (.lf 269093187 269093187) (.lf 283380316 293980706)) (.spT (.lf 269441351 269441351) (.lf 283657055 294257445))))) (.spC (.spT (.spC (.spT (.lf 190248059 190248059) (.lf 230045644 230045644)) (.spT (.lf 190513326 190513326) (.lf 230404610 230404610))) (.spC (.spT (.lf 269843228 269843228) (.lf 284212163 294601368)) (.spT (.lf 270295895 270295895) (.lf 284767808 295018102)))) (.spT (.spC (.spT (.lf 190813992 190813992) (.lf 230805342 230805342)) (.spT (.lf 191148258 191148258) (.lf 231245731 231245731))) (.spC (.spT (.lf 270796693 270796693) (.lf 285324539 295603568)) (.spT (.lf 271343204 271343204) (.lf 286021813 296021933))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B0a_sub_157_p0 c4_B0a_sub_157_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B0a_sub_157_p2 c4_B0a_sub_157_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B0a_sub_157_p4 c4_B0a_sub_157_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B0a_sub_157_p6 c4_B0a_sub_157_p7)))

private theorem c4_B0a_sub_158_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩
      (.spC (.spT (.spC (.lf 358773443 375080963) (.lf 358773443 375080963)) (.lf 433002431 458588575)) (.spT (.lf 358598089 374713250) (.lf 432790798 457407206))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_158_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 506981938 541573653) (.lf 543043415 582938288)) (.spT (.lf 506734388 540002903) (.lf 542778257 581347341))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_158_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 357561975 374369837) (.lf 432472367 457002950)) (.spT (.lf 357736141 374155045) (.lf 432683021 457601056))) (.spC (.spT (.lf 506168338 538019887) (.lf 543308573 580465870)) (.spT (.lf 506415370 539059804) (.lf 543573731 581526501)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_158_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 358935042 374919452) (.lf 433197465 458464678)) (.spT (.lf 359990734 376154884) (.lf 434471575 459169989))) (.spC (.spT (.lf 506894248 541095232) (.lf 544087746 582539416)) (.spT (.lf 509944037 541997333) (.lf 546216207 583603646)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_158_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 361392112 377255943) (.lf 436162894 459815348)) (.spT (.lf 363167122 378228373) (.lf 438305148 461975964))) (.spC (.spT (.lf 512188311 543200937) (.lf 548620115 584990360)) (.spT (.lf 514694125 545143729) (.lf 551304167 587137601)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_158 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 358773443 375080963) (.lf 358773443 375080963)) (.lf 433002431 458588575)) (.spT (.lf 358598089 374713250) (.lf 432790798 457407206))) (.spC (.spT (.lf 506981938 541573653) (.lf 543043415 582938288)) (.spT (.lf 506734388 540002903) (.lf 542778257 581347341)))) (.spT (.spC (.spT (.lf 357561975 374369837) (.lf 432472367 457002950)) (.spT (.lf 357736141 374155045) (.lf 432683021 457601056))) (.spC (.spT (.lf 506168338 538019887) (.lf 543308573 580465870)) (.spT (.lf 506415370 539059804) (.lf 543573731 581526501))))) (.spC (.spT (.spC (.spT (.lf 358935042 374919452) (.lf 433197465 458464678)) (.spT (.lf 359990734 376154884) (.lf 434471575 459169989))) (.spC (.spT (.lf 506894248 541095232) (.lf 544087746 582539416)) (.spT (.lf 509944037 541997333) (.lf 546216207 583603646)))) (.spT (.spC (.spT (.lf 361392112 377255943) (.lf 436162894 459815348)) (.spT (.lf 363167122 378228373) (.lf 438305148 461975964))) (.spC (.spT (.lf 512188311 543200937) (.lf 548620115 584990360)) (.spT (.lf 514694125 545143729) (.lf 551304167 587137601)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩) (by decide +kernel) c4_B0a_sub_158_p0 c4_B0a_sub_158_p1) c4_B0a_sub_158_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B0a_sub_158_p3 c4_B0a_sub_158_p4))

private theorem c4_B0a_sub_159_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 685509285 749378043) (.lf 685509285 749378043)) (.lf 827338792 920755364)) (.spT (.spC (.lf 687515654 747657063) (.lf 687515654 747657063)) (.lf 828278557 916572547))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_159_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 960269042 1091601732) (.lf 1092858492 1264369803)) (.spT (.lf 964020093 1089263211) (.lf 1097127470 1258672600))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_159_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 689425051 750331525) (.lf 689425051 750331525)) (.lf 832064717 919716128)) (.spT (.spC (.lf 696947612 753989177) (.lf 696947612 753989177)) (.lf 840238240 923537251))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_159_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 967745346 1091282349) (.lf 1103391660 1261346385)) (.spT (.lf 978202319 1094436544) (.lf 1115314359 1266338207))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_159 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 685509285 749378043) (.lf 685509285 749378043)) (.lf 827338792 920755364)) (.spT (.spC (.lf 687515654 747657063) (.lf 687515654 747657063)) (.lf 828278557 916572547))) (.spC (.spT (.lf 960269042 1091601732) (.lf 1092858492 1264369803)) (.spT (.lf 964020093 1089263211) (.lf 1097127470 1258672600)))) (.spT (.spC (.spT (.spC (.lf 689425051 750331525) (.lf 689425051 750331525)) (.lf 832064717 919716128)) (.spT (.spC (.lf 696947612 753989177) (.lf 696947612 753989177)) (.lf 840238240 923537251))) (.spC (.spT (.lf 967745346 1091282349) (.lf 1103391660 1261346385)) (.spT (.lf 978202319 1094436544) (.lf 1115314359 1266338207))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_159_p0 c4_B0a_sub_159_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0a_sub_159_p2 c4_B0a_sub_159_p3))

private theorem c4_B0a_sub_160_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1219720098 1440754451) (.lf 1284972613 1531104088)) (.spT (.lf 1226866895 1432710628) (.lf 1292501750 1521065240))) (.spC (.lf 1527628386 1876528803) (.lf 1527628386 1876528803))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_160_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1235959360 1434155016) (.lf 1296744247 1520266939)) (.spT (.lf 1244207457 1436411289) (.lf 1310769996 1523454609))) (.spC (.lf 1551180270 1867488686) (.lf 1551180270 1867488686))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_160_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1756719835 2234491642) (.lf 1756719835 2234491642)) (.spC (.lf 1967458588 2613815714) (.lf 1971308801 2594564652))) (.spT (.spC (.lf 1784141287 2209447194) (.lf 1784141287 2209447194)) (.spC (.lf 1998830487 2549988684) (.lf 2008590402 2549988684)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_160 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1219720098 1440754451) (.lf 1284972613 1531104088)) (.spT (.lf 1226866895 1432710628) (.lf 1292501750 1521065240))) (.spC (.lf 1527628386 1876528803) (.lf 1527628386 1876528803))) (.spT (.spC (.spT (.lf 1235959360 1434155016) (.lf 1296744247 1520266939)) (.spT (.lf 1244207457 1436411289) (.lf 1310769996 1523454609))) (.spC (.lf 1551180270 1867488686) (.lf 1551180270 1867488686)))) (.spC (.spT (.spC (.lf 1756719835 2234491642) (.lf 1756719835 2234491642)) (.spC (.lf 1967458588 2613815714) (.lf 1971308801 2594564652))) (.spT (.spC (.lf 1784141287 2209447194) (.lf 1784141287 2209447194)) (.spC (.lf 1998830487 2549988684) (.lf 2008590402 2549988684))))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B0a_sub_160_p0 c4_B0a_sub_160_p1) c4_B0a_sub_160_p2)

theorem c4_B0a_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 190801437 190801437) (.lf 230140747 230140747)) (.spT (.lf 190409179 190409179) (.lf 229725261 229725261))) (.spC (.spT (.lf 269480057 269480057) (.lf 283663332 294304949)) (.spT (.lf 269041343 269041343) (.lf 283247607 293750648)))) (.spT (.spC (.spT (.lf 190096467 190096467) (.lf 229403401 229403401)) (.spT (.lf 189857036 189857036) (.lf 229167800 229167800))) (.spC (.spT (.lf 268710335 268710335) (.lf 283118253 293221751)) (.spT (.lf 268478564 268478564) (.lf 282842578 293083913))))) (.spC (.spT (.spC (.spT (.lf 189685314 189685314) (.lf 229011908 229011908)) (.spT (.lf 189576329 189576329) (.lf 228929882 228929882))) (.spC (.spT (.lf 268338502 268338502) (.lf 282557972 293031998)) (.spT (.lf 268283436 268283436) (.lf 282419936 293031998)))) (.spT (.spC (.spT (.lf 189525637 189525637) (.lf 228916500 228916500)) (.spT (.lf 189529251 189529251) (.lf 228967077 228967077))) (.spC (.spT (.lf 268307363 268307363) (.lf 282420004 293142783)) (.spT (.lf 268404903 268404903) (.lf 282420004 293280751)))))) (.spC (.spC (.spT (.spC (.spT (.lf 189583588 189583588) (.lf 229077403 229077403)) (.spT (.lf 189685417 189685417) (.lf 229243687 229243687))) (.spC (.spT (.lf 268571219 268571219) (.lf 282551180 293542529)) (.spT (.lf 268801958 268801958) (.lf 282965478 293680628)))) (.spT (.spC (.spT (.lf 189831823 189831823) (.lf 229462505 229462505)) (.spT (.lf 190020168 190020168) (.lf 229730759 229730759))) (.spC (.spT (.lf 269093187 269093187) (.lf 283380316 293980706)) (.spT (.lf 269441351 269441351) (.lf 283657055 294257445))))) (.spC (.spT (.spC (.spT (.lf 190248059 190248059) (.lf 230045644 230045644)) (.spT (.lf 190513326 190513326) (.lf 230404610 230404610))) (.spC (.spT (.lf 269843228 269843228) (.lf 284212163 294601368)) (.spT (.lf 270295895 270295895) (.lf 284767808 295018102)))) (.spT (.spC (.spT (.lf 190813992 190813992) (.lf 230805342 230805342)) (.spT (.lf 191148258 191148258) (.lf 231245731 231245731))) (.spC (.spT (.lf 270796693 270796693) (.lf 285324539 295603568)) (.spT (.lf 271343204 271343204) (.lf 286021813 296021933))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 358773443 375080963) (.lf 358773443 375080963)) (.lf 433002431 458588575)) (.spT (.lf 358598089 374713250) (.lf 432790798 457407206))) (.spC (.spT (.lf 506981938 541573653) (.lf 543043415 582938288)) (.spT (.lf 506734388 540002903) (.lf 542778257 581347341)))) (.spT (.spC (.spT (.lf 357561975 374369837) (.lf 432472367 457002950)) (.spT (.lf 357736141 374155045) (.lf 432683021 457601056))) (.spC (.spT (.lf 506168338 538019887) (.lf 543308573 580465870)) (.spT (.lf 506415370 539059804) (.lf 543573731 581526501))))) (.spC (.spT (.spC (.spT (.lf 358935042 374919452) (.lf 433197465 458464678)) (.spT (.lf 359990734 376154884) (.lf 434471575 459169989))) (.spC (.spT (.lf 506894248 541095232) (.lf 544087746 582539416)) (.spT (.lf 509944037 541997333) (.lf 546216207 583603646)))) (.spT (.spC (.spT (.lf 361392112 377255943) (.lf 436162894 459815348)) (.spT (.lf 363167122 378228373) (.lf 438305148 461975964))) (.spC (.spT (.lf 512188311 543200937) (.lf 548620115 584990360)) (.spT (.lf 514694125 545143729) (.lf 551304167 587137601)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 685509285 749378043) (.lf 685509285 749378043)) (.lf 827338792 920755364)) (.spT (.spC (.lf 687515654 747657063) (.lf 687515654 747657063)) (.lf 828278557 916572547))) (.spC (.spT (.lf 960269042 1091601732) (.lf 1092858492 1264369803)) (.spT (.lf 964020093 1089263211) (.lf 1097127470 1258672600)))) (.spT (.spC (.spT (.spC (.lf 689425051 750331525) (.lf 689425051 750331525)) (.lf 832064717 919716128)) (.spT (.spC (.lf 696947612 753989177) (.lf 696947612 753989177)) (.lf 840238240 923537251))) (.spC (.spT (.lf 967745346 1091282349) (.lf 1103391660 1261346385)) (.spT (.lf 978202319 1094436544) (.lf 1115314359 1266338207))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1219720098 1440754451) (.lf 1284972613 1531104088)) (.spT (.lf 1226866895 1432710628) (.lf 1292501750 1521065240))) (.spC (.lf 1527628386 1876528803) (.lf 1527628386 1876528803))) (.spT (.spC (.spT (.lf 1235959360 1434155016) (.lf 1296744247 1520266939)) (.spT (.lf 1244207457 1436411289) (.lf 1310769996 1523454609))) (.spC (.lf 1551180270 1867488686) (.lf 1551180270 1867488686)))) (.spC (.spT (.spC (.lf 1756719835 2234491642) (.lf 1756719835 2234491642)) (.spC (.lf 1967458588 2613815714) (.lf 1971308801 2594564652))) (.spT (.spC (.lf 1784141287 2209447194) (.lf 1784141287 2209447194)) (.spC (.lf 1998830487 2549988684) (.lf 2008590402 2549988684))))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0a_sub_157, c4_B0a_sub_158, c4_B0a_sub_159, c4_B0a_sub_160, c4_B0a_bot_s1_2⟩
