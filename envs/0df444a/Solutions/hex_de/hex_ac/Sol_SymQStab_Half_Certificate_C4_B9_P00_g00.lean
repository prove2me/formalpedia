-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:19.236611+00:00
-- url     : https://prove2.me/submissions/e0095c82-1286-451d-aa2e-d063392dbb2e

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

theorem c4_B9_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B9_sub_1_p0 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 12285260 28268222) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p1 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 11767875 27126226) (.spC (.lf 11561018 26597591) (.spC (.lf 11448118 26349210) (.spC (.spT (.lf 14429759 14429759) (.lf 11425671 26293093)) (.spT (.lf 14343692 14343692) (.lf 11381126 26181731)))))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p2 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14259156 14259156) (.lf 11328677 26057481)) (.spT (.lf 14176110 14176110) (.lf 11273522 25936142))) (.spC (.spT (.lf 14094514 14094514) (.lf 11229399 25825919)) (.spT (.lf 14014330 14014330) (.lf 11185620 25727416)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p3 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13935524 13935524) (.lf 11142430 25630089)) (.spT (.lf 13858059 13858059) (.lf 11088130 25510628))) (.spC (.spT (.lf 13781901 13781901) (.lf 11055760 25413520)) (.spT (.lf 13707018 13707018) (.lf 11001987 25305974)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p4 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13633378 13633378) (.lf 10959219 25210218)) (.spT (.lf 13560950 13560950) (.lf 10916493 25103403))) (.spC (.spT (.lf 13489704 13489704) (.lf 10873934 25012984)) (.spT (.lf 13419612 13419612) (.lf 10831540 24922898)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p5 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13350646 13350646) (.lf 10789309 24817321)) (.spT (.lf 13282780 13282780) (.lf 10747245 24722677))) (.spC (.spT (.lf 13215986 13215986) (.lf 10705345 24638878)) (.spT (.lf 7838751 18040476) (.lf 10674043 24544971)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p6 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 23693666 54661191) (.spC (.lf 22768133 52532463) (.spC (.lf 22412381 51643083) (.spC (.lf 22237284 51271002) (.lf 22237284 51271002))))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p7 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 40787833 94410058) (.spC (.lf 39831868 92259137) (.spC (.lf 39520681 91403374) (.spC (.lf 39366304 91017430) (.lf 39366304 91017430))))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p8 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 74829792 174376279) (.spC (.lf 73952881 172330151) (.spC (.lf 73591782 171463516) (.lf 73591782 171463516)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p9 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 142524401 336575036) (.spC (.lf 141550113 334348093) (.lf 141550113 334348093))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p10 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 275298168 667228530) (.lf 275298168 667228530)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p11 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 530003052 1344409120) (.lf 530003052 1344409120)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_1_p12 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 989291905 2661104464) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_1 :
    evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 12285260 28268222) (.spC (.spC (.lf 11767875 27126226) (.spC (.lf 11561018 26597591) (.spC (.lf 11448118 26349210) (.spC (.spT (.lf 14429759 14429759) (.lf 11425671 26293093)) (.spT (.lf 14343692 14343692) (.lf 11381126 26181731)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14259156 14259156) (.lf 11328677 26057481)) (.spT (.lf 14176110 14176110) (.lf 11273522 25936142))) (.spC (.spT (.lf 14094514 14094514) (.lf 11229399 25825919)) (.spT (.lf 14014330 14014330) (.lf 11185620 25727416)))) (.spC (.spC (.spT (.lf 13935524 13935524) (.lf 11142430 25630089)) (.spT (.lf 13858059 13858059) (.lf 11088130 25510628))) (.spC (.spT (.lf 13781901 13781901) (.lf 11055760 25413520)) (.spT (.lf 13707018 13707018) (.lf 11001987 25305974))))) (.spC (.spC (.spC (.spT (.lf 13633378 13633378) (.lf 10959219 25210218)) (.spT (.lf 13560950 13560950) (.lf 10916493 25103403))) (.spC (.spT (.lf 13489704 13489704) (.lf 10873934 25012984)) (.spT (.lf 13419612 13419612) (.lf 10831540 24922898)))) (.spC (.spC (.spT (.lf 13350646 13350646) (.lf 10789309 24817321)) (.spT (.lf 13282780 13282780) (.lf 10747245 24722677))) (.spC (.spT (.lf 13215986 13215986) (.lf 10705345 24638878)) (.spT (.lf 7838751 18040476) (.lf 10674043 24544971)))))))) (.spC (.lf 23693666 54661191) (.spC (.lf 22768133 52532463) (.spC (.lf 22412381 51643083) (.spC (.lf 22237284 51271002) (.lf 22237284 51271002)))))) (.spC (.lf 40787833 94410058) (.spC (.lf 39831868 92259137) (.spC (.lf 39520681 91403374) (.spC (.lf 39366304 91017430) (.lf 39366304 91017430)))))) (.spC (.lf 74829792 174376279) (.spC (.lf 73952881 172330151) (.spC (.lf 73591782 171463516) (.lf 73591782 171463516))))) (.spC (.lf 142524401 336575036) (.spC (.lf 141550113 334348093) (.lf 141550113 334348093)))) (.spC (.lf 275298168 667228530) (.lf 275298168 667228530))) (.spC (.lf 530003052 1344409120) (.lf 530003052 1344409120))) (.lf 989291905 2661104464)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B9_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B9_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B9_sub_1_p2 c4_B9_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B9_sub_1_p4 c4_B9_sub_1_p5)))) c4_B9_sub_1_p6) c4_B9_sub_1_p7) c4_B9_sub_1_p8) c4_B9_sub_1_p9) c4_B9_sub_1_p10) c4_B9_sub_1_p11) c4_B9_sub_1_p12)

theorem c4_B9_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B9_sub_3_p0 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.lf 15412818 35429971) (.spT (.lf 12473997 28667578) (.lf 15352611 35264403))) (.spC (.spT (.lf 12376588 28374831) (.lf 15232724 34920142)) (.spT (.lf 12256427 28024516) (.lf 15084833 34565205)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p1 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12103149 27666015) (.lf 14968146 34214579)) (.spT (.lf 11950947 27353193) (.lf 14851662 33908809))) (.spC (.spT (.lf 11857941 27014466) (.lf 14736082 33576628)) (.spT (.lf 11765661 26778840) (.lf 14621404 33289934)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p2 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11687186 26416381) (.lf 14523882 32997515)) (.spT (.lf 11540118 26185479) (.lf 14411075 32715497))) (.spC (.spT (.lf 11393932 25843147) (.lf 14298268 32433755)) (.spT (.lf 11327431 25714490) (.lf 14214815 32155578)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p3 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11240250 25282114) (.lf 14105412 31894026)) (.spT (.lf 11152777 25072866) (.lf 13995642 31633323))) (.spC (.spT (.lf 11098234 24858609) (.lf 13927196 31386982)) (.spT (.lf 11022589 24659007) (.lf 13832269 31142883)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p4 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10956589 24463005) (.lf 13749445 30908058)) (.spT (.lf 10785788 24179661) (.lf 13669118 30693850))) (.spC (.spT (.lf 10606270 23891615) (.lf 13576026 30467502)) (.spT (.lf 10549414 23708538) (.lf 13503250 30249174)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p5 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10492911 23526833) (.lf 13430925 30032437)) (.spT (.lf 10431608 23264357) (.lf 13352459 29836270))) (.spC (.spT (.lf 10370663 23094726) (.lf 13274449 29628244)) (.spT (.lf 10320173 22932653) (.lf 13209821 29434362)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p6 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10260791 22780533) (.lf 13133813 29244832)) (.spT (.lf 10108728 22518069) (.lf 13069870 29053004))) (.spC (.spT (.lf 10049478 22377507) (.lf 12993264 28874139)) (.spT (.lf 10010298 22225539) (.lf 12942608 28696843)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_3_p7 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9951845 21986478) (.lf 12867032 28520518)) (.spT (.lf 9903394 21855416) (.lf 12804388 28357644))) (.spC (.spT (.lf 9864934 21719107) (.lf 12754662 28196084)) (.spT (.lf 9717699 21489902) (.lf 12692505 28034475)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_3 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 15412818 35429971) (.spT (.lf 12473997 28667578) (.lf 15352611 35264403))) (.spC (.spT (.lf 12376588 28374831) (.lf 15232724 34920142)) (.spT (.lf 12256427 28024516) (.lf 15084833 34565205)))) (.spC (.spC (.spT (.lf 12103149 27666015) (.lf 14968146 34214579)) (.spT (.lf 11950947 27353193) (.lf 14851662 33908809))) (.spC (.spT (.lf 11857941 27014466) (.lf 14736082 33576628)) (.spT (.lf 11765661 26778840) (.lf 14621404 33289934))))) (.spC (.spC (.spC (.spT (.lf 11687186 26416381) (.lf 14523882 32997515)) (.spT (.lf 11540118 26185479) (.lf 14411075 32715497))) (.spC (.spT (.lf 11393932 25843147) (.lf 14298268 32433755)) (.spT (.lf 11327431 25714490) (.lf 14214815 32155578)))) (.spC (.spC (.spT (.lf 11240250 25282114) (.lf 14105412 31894026)) (.spT (.lf 11152777 25072866) (.lf 13995642 31633323))) (.spC (.spT (.lf 11098234 24858609) (.lf 13927196 31386982)) (.spT (.lf 11022589 24659007) (.lf 13832269 31142883)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10956589 24463005) (.lf 13749445 30908058)) (.spT (.lf 10785788 24179661) (.lf 13669118 30693850))) (.spC (.spT (.lf 10606270 23891615) (.lf 13576026 30467502)) (.spT (.lf 10549414 23708538) (.lf 13503250 30249174)))) (.spC (.spC (.spT (.lf 10492911 23526833) (.lf 13430925 30032437)) (.spT (.lf 10431608 23264357) (.lf 13352459 29836270))) (.spC (.spT (.lf 10370663 23094726) (.lf 13274449 29628244)) (.spT (.lf 10320173 22932653) (.lf 13209821 29434362))))) (.spC (.spC (.spC (.spT (.lf 10260791 22780533) (.lf 13133813 29244832)) (.spT (.lf 10108728 22518069) (.lf 13069870 29053004))) (.spC (.spT (.lf 10049478 22377507) (.lf 12993264 28874139)) (.spT (.lf 10010298 22225539) (.lf 12942608 28696843)))) (.spC (.spC (.spT (.lf 9951845 21986478) (.lf 12867032 28520518)) (.spT (.lf 9903394 21855416) (.lf 12804388 28357644))) (.spC (.spT (.lf 9864934 21719107) (.lf 12754662 28196084)) (.spT (.lf 9717699 21489902) (.lf 12692505 28034475))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B9_sub_3_p0 c4_B9_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B9_sub_3_p2 c4_B9_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B9_sub_3_p4 c4_B9_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B9_sub_3_p6 c4_B9_sub_3_p7)))

private theorem c4_B9_sub_4_p0 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9670996 21362208) (.lf 12631506 27875328)) (.spT (.lf 9633293 21227552) (.lf 12582260 27715280))) (.spC (.spT (.lf 9586255 21111853) (.lf 12520823 27567902)) (.spT (.lf 9548918 20893260) (.lf 12472056 27421602)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p1 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9502643 20876735) (.lf 12411615 27276474)) (.spT (.lf 9465595 20551248) (.lf 12363226 27119212))) (.spC (.spT (.lf 9428692 20444351) (.lf 12315026 26986709)) (.spT (.lf 9391933 20337825) (.lf 12267015 26854676)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p2 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9259835 20243608) (.lf 12219163 26735039)) (.spT (.lf 9223734 20126002) (.lf 12171525 26592124))) (.spC (.spT (.lf 9187774 20020762) (.lf 12124073 26461676)) (.spT (.lf 9057604 19739005) (.lf 12076805 26343508)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p3 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9022289 19635222) (.lf 12029719 26213974)) (.spT (.lf 8995908 19537209) (.lf 11994544 26096726))) (.spC (.spT (.lf 8960888 19446021) (.lf 11947850 25980001)) (.spT (.lf 8934661 19348580) (.lf 11912881 25863437)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p4 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8902096 19264276) (.lf 11869462 25755387)) (.spT (.lf 8867390 19162327) (.lf 11823187 25628132))) (.spC (.spT (.lf 8749313 18996712) (.lf 11788549 25535673)) (.spT (.lf 8723706 18900841) (.lf 11754045 25420663)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p5 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8689859 18823337) (.lf 11708442 25317864)) (.spT (.lf 8664450 18739622) (.lf 11674207 25215158))) (.spC (.spT (.lf 8634852 18568255) (.lf 11634327 25112564)) (.spT (.lf 8609579 18485254) (.lf 11600275 25010409)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p6 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8588611 18399436) (.lf 11572023 24908699)) (.spT (.spC (.lf 8473356 18328239) (.lf 8473356 18328239)) (.lf 11538187 24818469))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p7 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 8444390 18170427) (.lf 8444390 18170427)) (.lf 11498744 24728305)) (.spT (.spC (.lf 8423804 18091105) (.spT (.lf 6916900 14871445) (.lf 8432031 18099331))) (.lf 11470712 24632996))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p8 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6903423 14829256) (.lf 8415601 18050854)) (.spT (.lf 6886602 14726407) (.lf 8395095 18005741))) (.lf 11437204 24549027)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p9 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6873174 14688410) (.lf 8378727 17961350)) (.spT (.lf 6863111 14652310) (.lf 8366459 17920458))) (.lf 11403762 24448701)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p10 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6846362 14614846) (.lf 8346041 17875018)) (.spT (.lf 6836328 14570698) (.lf 8333809 17826092))) (.lf 11370374 24359685)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_4_p11 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6822989 14537428) (.lf 8317548 17786470)) (.spT (.lf 6802961 14498134) (.lf 8293133 17737639))) (.lf 11348188 24282033)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_4 :
    evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9670996 21362208) (.lf 12631506 27875328)) (.spT (.lf 9633293 21227552) (.lf 12582260 27715280))) (.spC (.spT (.lf 9586255 21111853) (.lf 12520823 27567902)) (.spT (.lf 9548918 20893260) (.lf 12472056 27421602)))) (.spC (.spC (.spT (.lf 9502643 20876735) (.lf 12411615 27276474)) (.spT (.lf 9465595 20551248) (.lf 12363226 27119212))) (.spC (.spT (.lf 9428692 20444351) (.lf 12315026 26986709)) (.spT (.lf 9391933 20337825) (.lf 12267015 26854676))))) (.spC (.spC (.spC (.spT (.lf 9259835 20243608) (.lf 12219163 26735039)) (.spT (.lf 9223734 20126002) (.lf 12171525 26592124))) (.spC (.spT (.lf 9187774 20020762) (.lf 12124073 26461676)) (.spT (.lf 9057604 19739005) (.lf 12076805 26343508)))) (.spC (.spC (.spT (.lf 9022289 19635222) (.lf 12029719 26213974)) (.spT (.lf 8995908 19537209) (.lf 11994544 26096726))) (.spC (.spT (.lf 8960888 19446021) (.lf 11947850 25980001)) (.spT (.lf 8934661 19348580) (.lf 11912881 25863437)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8902096 19264276) (.lf 11869462 25755387)) (.spT (.lf 8867390 19162327) (.lf 11823187 25628132))) (.spC (.spT (.lf 8749313 18996712) (.lf 11788549 25535673)) (.spT (.lf 8723706 18900841) (.lf 11754045 25420663)))) (.spC (.spC (.spT (.lf 8689859 18823337) (.lf 11708442 25317864)) (.spT (.lf 8664450 18739622) (.lf 11674207 25215158))) (.spC (.spT (.lf 8634852 18568255) (.lf 11634327 25112564)) (.spT (.lf 8609579 18485254) (.lf 11600275 25010409))))) (.spC (.spC (.spC (.spT (.lf 8588611 18399436) (.lf 11572023 24908699)) (.spT (.spC (.lf 8473356 18328239) (.lf 8473356 18328239)) (.lf 11538187 24818469))) (.spC (.spT (.spC (.lf 8444390 18170427) (.lf 8444390 18170427)) (.lf 11498744 24728305)) (.spT (.spC (.lf 8423804 18091105) (.spT (.lf 6916900 14871445) (.lf 8432031 18099331))) (.lf 11470712 24632996)))) (.spC (.spC (.spT (.spC (.spT (.lf 6903423 14829256) (.lf 8415601 18050854)) (.spT (.lf 6886602 14726407) (.lf 8395095 18005741))) (.lf 11437204 24549027)) (.spT (.spC (.spT (.lf 6873174 14688410) (.lf 8378727 17961350)) (.spT (.lf 6863111 14652310) (.lf 8366459 17920458))) (.lf 11403762 24448701))) (.spC (.spT (.spC (.spT (.lf 6846362 14614846) (.lf 8346041 17875018)) (.spT (.lf 6836328 14570698) (.lf 8333809 17826092))) (.lf 11370374 24359685)) (.spT (.spC (.spT (.lf 6822989 14537428) (.lf 8317548 17786470)) (.spT (.lf 6802961 14498134) (.lf 8293133 17737639))) (.lf 11348188 24282033))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B9_sub_4_p0 c4_B9_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B9_sub_4_p2 c4_B9_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B9_sub_4_p4 c4_B9_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) c4_B9_sub_4_p6 c4_B9_sub_4_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B9_sub_4_p8 c4_B9_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B9_sub_4_p10 c4_B9_sub_4_p11)))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B9_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 12285260 28268222) (.spC (.spC (.lf 11767875 27126226) (.spC (.lf 11561018 26597591) (.spC (.lf 11448118 26349210) (.spC (.spT (.lf 14429759 14429759) (.lf 11425671 26293093)) (.spT (.lf 14343692 14343692) (.lf 11381126 26181731)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14259156 14259156) (.lf 11328677 26057481)) (.spT (.lf 14176110 14176110) (.lf 11273522 25936142))) (.spC (.spT (.lf 14094514 14094514) (.lf 11229399 25825919)) (.spT (.lf 14014330 14014330) (.lf 11185620 25727416)))) (.spC (.spC (.spT (.lf 13935524 13935524) (.lf 11142430 25630089)) (.spT (.lf 13858059 13858059) (.lf 11088130 25510628))) (.spC (.spT (.lf 13781901 13781901) (.lf 11055760 25413520)) (.spT (.lf 13707018 13707018) (.lf 11001987 25305974))))) (.spC (.spC (.spC (.spT (.lf 13633378 13633378) (.lf 10959219 25210218)) (.spT (.lf 13560950 13560950) (.lf 10916493 25103403))) (.spC (.spT (.lf 13489704 13489704) (.lf 10873934 25012984)) (.spT (.lf 13419612 13419612) (.lf 10831540 24922898)))) (.spC (.spC (.spT (.lf 13350646 13350646) (.lf 10789309 24817321)) (.spT (.lf 13282780 13282780) (.lf 10747245 24722677))) (.spC (.spT (.lf 13215986 13215986) (.lf 10705345 24638878)) (.spT (.lf 7838751 18040476) (.lf 10674043 24544971)))))))) (.spC (.lf 23693666 54661191) (.spC (.lf 22768133 52532463) (.spC (.lf 22412381 51643083) (.spC (.lf 22237284 51271002) (.lf 22237284 51271002)))))) (.spC (.lf 40787833 94410058) (.spC (.lf 39831868 92259137) (.spC (.lf 39520681 91403374) (.spC (.lf 39366304 91017430) (.lf 39366304 91017430)))))) (.spC (.lf 74829792 174376279) (.spC (.lf 73952881 172330151) (.spC (.lf 73591782 171463516) (.lf 73591782 171463516))))) (.spC (.lf 142524401 336575036) (.spC (.lf 141550113 334348093) (.lf 141550113 334348093)))) (.spC (.lf 275298168 667228530) (.lf 275298168 667228530))) (.spC (.lf 530003052 1344409120) (.lf 530003052 1344409120))) (.lf 989291905 2661104464)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 15412818 35429971) (.spT (.lf 12473997 28667578) (.lf 15352611 35264403))) (.spC (.spT (.lf 12376588 28374831) (.lf 15232724 34920142)) (.spT (.lf 12256427 28024516) (.lf 15084833 34565205)))) (.spC (.spC (.spT (.lf 12103149 27666015) (.lf 14968146 34214579)) (.spT (.lf 11950947 27353193) (.lf 14851662 33908809))) (.spC (.spT (.lf 11857941 27014466) (.lf 14736082 33576628)) (.spT (.lf 11765661 26778840) (.lf 14621404 33289934))))) (.spC (.spC (.spC (.spT (.lf 11687186 26416381) (.lf 14523882 32997515)) (.spT (.lf 11540118 26185479) (.lf 14411075 32715497))) (.spC (.spT (.lf 11393932 25843147) (.lf 14298268 32433755)) (.spT (.lf 11327431 25714490) (.lf 14214815 32155578)))) (.spC (.spC (.spT (.lf 11240250 25282114) (.lf 14105412 31894026)) (.spT (.lf 11152777 25072866) (.lf 13995642 31633323))) (.spC (.spT (.lf 11098234 24858609) (.lf 13927196 31386982)) (.spT (.lf 11022589 24659007) (.lf 13832269 31142883)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10956589 24463005) (.lf 13749445 30908058)) (.spT (.lf 10785788 24179661) (.lf 13669118 30693850))) (.spC (.spT (.lf 10606270 23891615) (.lf 13576026 30467502)) (.spT (.lf 10549414 23708538) (.lf 13503250 30249174)))) (.spC (.spC (.spT (.lf 10492911 23526833) (.lf 13430925 30032437)) (.spT (.lf 10431608 23264357) (.lf 13352459 29836270))) (.spC (.spT (.lf 10370663 23094726) (.lf 13274449 29628244)) (.spT (.lf 10320173 22932653) (.lf 13209821 29434362))))) (.spC (.spC (.spC (.spT (.lf 10260791 22780533) (.lf 13133813 29244832)) (.spT (.lf 10108728 22518069) (.lf 13069870 29053004))) (.spC (.spT (.lf 10049478 22377507) (.lf 12993264 28874139)) (.spT (.lf 10010298 22225539) (.lf 12942608 28696843)))) (.spC (.spC (.spT (.lf 9951845 21986478) (.lf 12867032 28520518)) (.spT (.lf 9903394 21855416) (.lf 12804388 28357644))) (.spC (.spT (.lf 9864934 21719107) (.lf 12754662 28196084)) (.spT (.lf 9717699 21489902) (.lf 12692505 28034475))))))) = true) ∧
    (evalC4Tree fn4_B9_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9670996 21362208) (.lf 12631506 27875328)) (.spT (.lf 9633293 21227552) (.lf 12582260 27715280))) (.spC (.spT (.lf 9586255 21111853) (.lf 12520823 27567902)) (.spT (.lf 9548918 20893260) (.lf 12472056 27421602)))) (.spC (.spC (.spT (.lf 9502643 20876735) (.lf 12411615 27276474)) (.spT (.lf 9465595 20551248) (.lf 12363226 27119212))) (.spC (.spT (.lf 9428692 20444351) (.lf 12315026 26986709)) (.spT (.lf 9391933 20337825) (.lf 12267015 26854676))))) (.spC (.spC (.spC (.spT (.lf 9259835 20243608) (.lf 12219163 26735039)) (.spT (.lf 9223734 20126002) (.lf 12171525 26592124))) (.spC (.spT (.lf 9187774 20020762) (.lf 12124073 26461676)) (.spT (.lf 9057604 19739005) (.lf 12076805 26343508)))) (.spC (.spC (.spT (.lf 9022289 19635222) (.lf 12029719 26213974)) (.spT (.lf 8995908 19537209) (.lf 11994544 26096726))) (.spC (.spT (.lf 8960888 19446021) (.lf 11947850 25980001)) (.spT (.lf 8934661 19348580) (.lf 11912881 25863437)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8902096 19264276) (.lf 11869462 25755387)) (.spT (.lf 8867390 19162327) (.lf 11823187 25628132))) (.spC (.spT (.lf 8749313 18996712) (.lf 11788549 25535673)) (.spT (.lf 8723706 18900841) (.lf 11754045 25420663)))) (.spC (.spC (.spT (.lf 8689859 18823337) (.lf 11708442 25317864)) (.spT (.lf 8664450 18739622) (.lf 11674207 25215158))) (.spC (.spT (.lf 8634852 18568255) (.lf 11634327 25112564)) (.spT (.lf 8609579 18485254) (.lf 11600275 25010409))))) (.spC (.spC (.spC (.spT (.lf 8588611 18399436) (.lf 11572023 24908699)) (.spT (.spC (.lf 8473356 18328239) (.lf 8473356 18328239)) (.lf 11538187 24818469))) (.spC (.spT (.spC (.lf 8444390 18170427) (.lf 8444390 18170427)) (.lf 11498744 24728305)) (.spT (.spC (.lf 8423804 18091105) (.spT (.lf 6916900 14871445) (.lf 8432031 18099331))) (.lf 11470712 24632996)))) (.spC (.spC (.spT (.spC (.spT (.lf 6903423 14829256) (.lf 8415601 18050854)) (.spT (.lf 6886602 14726407) (.lf 8395095 18005741))) (.lf 11437204 24549027)) (.spT (.spC (.spT (.lf 6873174 14688410) (.lf 8378727 17961350)) (.spT (.lf 6863111 14652310) (.lf 8366459 17920458))) (.lf 11403762 24448701))) (.spC (.spT (.spC (.spT (.lf 6846362 14614846) (.lf 8346041 17875018)) (.spT (.lf 6836328 14570698) (.lf 8333809 17826092))) (.lf 11370374 24359685)) (.spT (.spC (.spT (.lf 6822989 14537428) (.lf 8317548 17786470)) (.spT (.lf 6802961 14498134) (.lf 8293133 17737639))) (.lf 11348188 24282033))))))) = true) :=
  ⟨c4_B9_bot_s0_0, c4_B9_sub_1, c4_B9_bot_s0_1, c4_B9_sub_3, c4_B9_sub_4⟩
