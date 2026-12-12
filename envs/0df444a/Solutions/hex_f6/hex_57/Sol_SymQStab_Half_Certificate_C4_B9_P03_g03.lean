-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:39:01.671891+00:00
-- url     : https://prove2.me/submissions/d83063dc-934a-4e9b-b885-74beedb28668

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

private theorem c4_B9_sub_102_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16508077 17915419) (.lf 19122478 20753911)) (.spT (.lf 16508077 17877960) (.lf 19122478 20716453))) (.lf 29674453 32203861)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16508101 17870524) (.lf 19122506 20709021)) (.spT (.lf 16500020 17853193) (.lf 19113146 20690301))) (.lf 29659971 32153382)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16508116 17832408) (.lf 19122524 20670908)) (.spT (.lf 16508116 17804342) (.lf 19122524 20642841))) (.lf 29693150 32090970)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16499277 17786220) (.lf 19112284 20623200)) (.spT (.lf 16499277 17767556) (.lf 19112284 20604535))) (.lf 29693150 32043309)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16499277 17748069) (.lf 19112284 20585049)) (.spT (.lf 16491224 17721471) (.lf 19102957 20557066))) (.lf 29678658 31980929)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16491224 17702815) (.lf 19102957 20538410)) (.spT (.lf 16491224 17684160) (.lf 19102957 20519755))) (.lf 29678658 31885652)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16491224 17664505) (.lf 19102957 20500100)) (.spT (.lf 16491224 17645849) (.lf 19102957 20481445))) (.lf 29678658 31838014)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16483935 17631118) (.lf 19094512 20465459)) (.spT (.lf 16417379 17611038) (.lf 19103859 20446767))) (.lf 29664167 31787608)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p8 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16417390 17600941) (.lf 19103872 20436672)) (.spT (.lf 16401326 17566331) (.lf 19085180 20399287))) (.lf 29616573 31692521)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p9 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16475878 17556101) (.lf 19085180 20389057)) (.spT (.lf 16475878 17537408) (.lf 19085180 20370365))) (.lf 29616573 31644906)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p10 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16475878 17527178) (.lf 19085180 20360135)) (.spT (.lf 16475878 17508486) (.lf 19085180 20341442))) (.lf 29616573 31597291)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p11 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16407640 17487773) (.lf 19092527 20321820)) (.spT (.lf 16399648 17461254) (.lf 19083227 20293920))) (.lf 29616573 31549676)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p12 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16399648 17450838) (.lf 19083227 20283504)) (.spT (.lf 16407640 17430858) (.lf 19092527 20264905))) (.lf 29616573 31502061)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p13 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16399648 17415127) (.lf 19083227 20247793)) (.spT (.lf 16407640 17395146) (.lf 19092527 20229193))) (.lf 29616573 31466350)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p14 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16401326 17386007) (.lf 19085180 20218964)) (.spT (.lf 16401326 17367315) (.lf 19085180 20200271))) (.lf 29616573 31418735)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_102_p15 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16482220 17420996) (.lf 19092527 20180462)) (.spT (.lf 16474192 17394440) (.lf 19083227 20152563))) (.lf 29616573 31371119)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_102 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16508077 17915419) (.lf 19122478 20753911)) (.spT (.lf 16508077 17877960) (.lf 19122478 20716453))) (.lf 29674453 32203861)) (.spT (.spC (.spT (.lf 16508101 17870524) (.lf 19122506 20709021)) (.spT (.lf 16500020 17853193) (.lf 19113146 20690301))) (.lf 29659971 32153382))) (.spC (.spT (.spC (.spT (.lf 16508116 17832408) (.lf 19122524 20670908)) (.spT (.lf 16508116 17804342) (.lf 19122524 20642841))) (.lf 29693150 32090970)) (.spT (.spC (.spT (.lf 16499277 17786220) (.lf 19112284 20623200)) (.spT (.lf 16499277 17767556) (.lf 19112284 20604535))) (.lf 29693150 32043309)))) (.spC (.spC (.spT (.spC (.spT (.lf 16499277 17748069) (.lf 19112284 20585049)) (.spT (.lf 16491224 17721471) (.lf 19102957 20557066))) (.lf 29678658 31980929)) (.spT (.spC (.spT (.lf 16491224 17702815) (.lf 19102957 20538410)) (.spT (.lf 16491224 17684160) (.lf 19102957 20519755))) (.lf 29678658 31885652))) (.spC (.spT (.spC (.spT (.lf 16491224 17664505) (.lf 19102957 20500100)) (.spT (.lf 16491224 17645849) (.lf 19102957 20481445))) (.lf 29678658 31838014)) (.spT (.spC (.spT (.lf 16483935 17631118) (.lf 19094512 20465459)) (.spT (.lf 16417379 17611038) (.lf 19103859 20446767))) (.lf 29664167 31787608))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16417390 17600941) (.lf 19103872 20436672)) (.spT (.lf 16401326 17566331) (.lf 19085180 20399287))) (.lf 29616573 31692521)) (.spT (.spC (.spT (.lf 16475878 17556101) (.lf 19085180 20389057)) (.spT (.lf 16475878 17537408) (.lf 19085180 20370365))) (.lf 29616573 31644906))) (.spC (.spT (.spC (.spT (.lf 16475878 17527178) (.lf 19085180 20360135)) (.spT (.lf 16475878 17508486) (.lf 19085180 20341442))) (.lf 29616573 31597291)) (.spT (.spC (.spT (.lf 16407640 17487773) (.lf 19092527 20321820)) (.spT (.lf 16399648 17461254) (.lf 19083227 20293920))) (.lf 29616573 31549676)))) (.spC (.spC (.spT (.spC (.spT (.lf 16399648 17450838) (.lf 19083227 20283504)) (.spT (.lf 16407640 17430858) (.lf 19092527 20264905))) (.lf 29616573 31502061)) (.spT (.spC (.spT (.lf 16399648 17415127) (.lf 19083227 20247793)) (.spT (.lf 16407640 17395146) (.lf 19092527 20229193))) (.lf 29616573 31466350))) (.spC (.spT (.spC (.spT (.lf 16401326 17386007) (.lf 19085180 20218964)) (.spT (.lf 16401326 17367315) (.lf 19085180 20200271))) (.lf 29616573 31418735)) (.spT (.spC (.spT (.lf 16482220 17420996) (.lf 19092527 20180462)) (.spT (.lf 16474192 17394440) (.lf 19083227 20152563))) (.lf 29616573 31371119)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p0 c4_B9_sub_102_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p2 c4_B9_sub_102_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p4 c4_B9_sub_102_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p6 c4_B9_sub_102_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p8 c4_B9_sub_102_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p10 c4_B9_sub_102_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p12 c4_B9_sub_102_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B9_sub_102_p14 c4_B9_sub_102_p15))))

private theorem c4_B9_sub_103_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16482095 17387529) (.lf 19092381 20146975)) (.spT (.lf 16415507 17302269) (.lf 19101681 20137675))) (.lf 29711577 31337547)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16475752 17352322) (.lf 19085034 20110706)) (.spT (.lf 16401201 17333629) (.lf 19085034 20092013))) (.lf 29711577 31289932)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16409210 17312560) (.lf 19094353 20072291)) (.spT (.lf 16483797 17312560) (.lf 19094353 20072291))) (.lf 29630808 31161700)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16409210 17283624) (.lf 19094353 20043355)) (.spT (.lf 16409210 17264923) (.lf 19094353 20024653))) (.lf 29630808 31114062)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16417238 17255974) (.lf 19103695 20017055)) (.spT (.lf 16425274 17245272) (.lf 19113046 20007705))) (.lf 29630794 31078407)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16415534 17227185) (.lf 19101713 19987980)) (.spT (.lf 16490150 17208567) (.lf 19101713 19969362))) (.lf 29645262 31045376)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16498191 17199395) (.lf 19111026 19961535)) (.spT (.lf 16431538 17188741) (.lf 19120335 19952226))) (.lf 29740592 31009626)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16498206 17170265) (.lf 19111044 19932408)) (.spT (.lf 16431557 17150292) (.lf 19120358 19913781))) (.lf 29659745 30976580)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p8 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16498230 17134344) (.lf 19111072 19896491)) (.spT (.lf 16439585 17131651) (.lf 19129698 19896491))) (.lf 29755156 30940678)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p9 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16469884 17104771) (.lf 19121498 19868425)) (.spT (.lf 16440565 17094080) (.lf 19130839 19859084))) (.lf 29769685 30907616)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p10 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16468941 17077401) (.lf 19120403 19840896)) (.spT (.lf 16447612 17074707) (.lf 19139039 19840896))) (.lf 29721977 30824133)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p11 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16448597 17055845) (.lf 19140185 19822200)) (.spT (.lf 16448597 17037153) (.lf 19140185 19803508))) (.lf 29688766 30743284)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p12 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16486731 17055477) (.lf 19141057 19784573)) (.spT (.lf 16486731 17055477) (.lf 19141057 19784573))) (.lf 29703284 30710088)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p13 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16502878 17035735) (.lf 19159804 19767504)) (.spT (.lf 16502878 17026362) (.lf 19159804 19758131))) (.lf 29703284 30674272)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p14 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16502851 17006649) (.lf 19159772 19738414)) (.spT (.lf 16510929 16995934) (.lf 19169151 19729035))) (.lf 29717773 30641123)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_103_p15 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16540252 16989469) (.lf 19159749 19721230)) (.spT (.lf 16518994 16968028) (.lf 19178515 19702465))) (.lf 29827893 30619884)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_103 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16482095 17387529) (.lf 19092381 20146975)) (.spT (.lf 16415507 17302269) (.lf 19101681 20137675))) (.lf 29711577 31337547)) (.spT (.spC (.spT (.lf 16475752 17352322) (.lf 19085034 20110706)) (.spT (.lf 16401201 17333629) (.lf 19085034 20092013))) (.lf 29711577 31289932))) (.spC (.spT (.spC (.spT (.lf 16409210 17312560) (.lf 19094353 20072291)) (.spT (.lf 16483797 17312560) (.lf 19094353 20072291))) (.lf 29630808 31161700)) (.spT (.spC (.spT (.lf 16409210 17283624) (.lf 19094353 20043355)) (.spT (.lf 16409210 17264923) (.lf 19094353 20024653))) (.lf 29630808 31114062)))) (.spC (.spC (.spT (.spC (.spT (.lf 16417238 17255974) (.lf 19103695 20017055)) (.spT (.lf 16425274 17245272) (.lf 19113046 20007705))) (.lf 29630794 31078407)) (.spT (.spC (.spT (.lf 16415534 17227185) (.lf 19101713 19987980)) (.spT (.lf 16490150 17208567) (.lf 19101713 19969362))) (.lf 29645262 31045376))) (.spC (.spT (.spC (.spT (.lf 16498191 17199395) (.lf 19111026 19961535)) (.spT (.lf 16431538 17188741) (.lf 19120335 19952226))) (.lf 29740592 31009626)) (.spT (.spC (.spT (.lf 16498206 17170265) (.lf 19111044 19932408)) (.spT (.lf 16431557 17150292) (.lf 19120358 19913781))) (.lf 29659745 30976580))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16498230 17134344) (.lf 19111072 19896491)) (.spT (.lf 16439585 17131651) (.lf 19129698 19896491))) (.lf 29755156 30940678)) (.spT (.spC (.spT (.lf 16469884 17104771) (.lf 19121498 19868425)) (.spT (.lf 16440565 17094080) (.lf 19130839 19859084))) (.lf 29769685 30907616))) (.spC (.spT (.spC (.spT (.lf 16468941 17077401) (.lf 19120403 19840896)) (.spT (.lf 16447612 17074707) (.lf 19139039 19840896))) (.lf 29721977 30824133)) (.spT (.spC (.spT (.lf 16448597 17055845) (.lf 19140185 19822200)) (.spT (.lf 16448597 17037153) (.lf 19140185 19803508))) (.lf 29688766 30743284)))) (.spC (.spC (.spT (.spC (.spT (.lf 16486731 17055477) (.lf 19141057 19784573)) (.spT (.lf 16486731 17055477) (.lf 19141057 19784573))) (.lf 29703284 30710088)) (.spT (.spC (.spT (.lf 16502878 17035735) (.lf 19159804 19767504)) (.spT (.lf 16502878 17026362) (.lf 19159804 19758131))) (.lf 29703284 30674272))) (.spC (.spT (.spC (.spT (.lf 16502851 17006649) (.lf 19159772 19738414)) (.spT (.lf 16510929 16995934) (.lf 19169151 19729035))) (.lf 29717773 30641123)) (.spT (.spC (.spT (.lf 16540252 16989469) (.lf 19159749 19721230)) (.spT (.lf 16518994 16968028) (.lf 19178515 19702465))) (.lf 29827893 30619884)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p0 c4_B9_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p2 c4_B9_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p4 c4_B9_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p6 c4_B9_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p8 c4_B9_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p10 c4_B9_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p12 c4_B9_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B9_sub_103_p14 c4_B9_sub_103_p15))))

private theorem c4_B9_sub_104_p0 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16510559 16950281) (.lf 19168722 19683322)) (.spT (.lf 16518645 16948943) (.lf 19178109 19683322))) (.lf 29841862 30587079)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p1 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16533029 16938678) (.lf 19194809 19675438)) (.spT (.lf 16533029 16919988) (.lf 19194809 19656748))) (.lf 29856433 30565829)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p2 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16525004 16938913) (.lf 19185492 19636873)) (.spT (.lf 16541110 16898775) (.lf 19204191 19636873))) (.lf 29871025 30532586)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p3 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16549191 16889542) (.lf 19213573 19628977)) (.spT (.lf 16549191 16908360) (.lf 19213573 19610269))) (.lf 29885618 30511306)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p4 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16550182 16898732) (.lf 19214723 19600802)) (.spT (.lf 16558263 16888030) (.lf 19224105 19591420))) (.lf 29852301 30430048)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p5 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16558263 16877543) (.lf 19224105 19580933)) (.spT (.lf 16566352 16866831) (.lf 19233497 19571542))) (.lf 29881468 30411368)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p6 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16566356 16849578) (.lf 19233501 19554289)) (.spT (.lf 16574449 16838861) (.lf 19242897 19544893))) (.lf 29896072 30390017)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p7 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16582546 16829685) (.lf 19252298 19537040)) (.spT (.lf 16582546 16820285) (.lf 19252298 19527639))) (.lf 29910677 30368661)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p8 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16590666 16808321) (.lf 19261726 19517001)) (.spT (.lf 16598771 16797588) (.lf 19271136 19507591))) (.lf 29939944 30301753)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p9 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16606876 16805660) (.lf 19280546 19498158)) (.spT (.lf 16606876 16777417) (.lf 19280546 19488744))) (.lf 29954563 30268338)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p10 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16614981 16787073) (.lf 19289955 19480885)) (.spT (.lf 16623094 16776339) (.lf 19299374 19471466))) (.lf 29969182 30246902)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p11 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16623102 16747004) (.lf 19299383 19460980)) (.spT (.lf 16631222 16755106) (.lf 19308812 19451552))) (.lf 29998478 30228093)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p12 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16639359 16745914) (.lf 19318258 19443678)) (.spT (.lf 16647484 16735164) (.lf 19327691 19434245))) (.lf 30013154 30206626)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p13 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16647484 16736735) (.lf 19327691 19416942)) (.spT (.lf 16655616 16725984) (.lf 19337133 19407500))) (.lf 30042478 30151626)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p14 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16663745 16724677) (.lf 19346570 19407502)) (.spT (.lf 16671886 16713915) (.lf 19356021 19398051))) (.lf 30071824 30132755)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_104_p15 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16680026 16704756) (.lf 19365473 19390202)) (.spT (.lf 16688171 16693989) (.lf 19374928 19380746))) (.lf 30086507 30111237)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_104 :
    evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16510559 16950281) (.lf 19168722 19683322)) (.spT (.lf 16518645 16948943) (.lf 19178109 19683322))) (.lf 29841862 30587079)) (.spT (.spC (.spT (.lf 16533029 16938678) (.lf 19194809 19675438)) (.spT (.lf 16533029 16919988) (.lf 19194809 19656748))) (.lf 29856433 30565829))) (.spC (.spT (.spC (.spT (.lf 16525004 16938913) (.lf 19185492 19636873)) (.spT (.lf 16541110 16898775) (.lf 19204191 19636873))) (.lf 29871025 30532586)) (.spT (.spC (.spT (.lf 16549191 16889542) (.lf 19213573 19628977)) (.spT (.lf 16549191 16908360) (.lf 19213573 19610269))) (.lf 29885618 30511306)))) (.spC (.spC (.spT (.spC (.spT (.lf 16550182 16898732) (.lf 19214723 19600802)) (.spT (.lf 16558263 16888030) (.lf 19224105 19591420))) (.lf 29852301 30430048)) (.spT (.spC (.spT (.lf 16558263 16877543) (.lf 19224105 19580933)) (.spT (.lf 16566352 16866831) (.lf 19233497 19571542))) (.lf 29881468 30411368))) (.spC (.spT (.spC (.spT (.lf 16566356 16849578) (.lf 19233501 19554289)) (.spT (.lf 16574449 16838861) (.lf 19242897 19544893))) (.lf 29896072 30390017)) (.spT (.spC (.spT (.lf 16582546 16829685) (.lf 19252298 19537040)) (.spT (.lf 16582546 16820285) (.lf 19252298 19527639))) (.lf 29910677 30368661))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16590666 16808321) (.lf 19261726 19517001)) (.spT (.lf 16598771 16797588) (.lf 19271136 19507591))) (.lf 29939944 30301753)) (.spT (.spC (.spT (.lf 16606876 16805660) (.lf 19280546 19498158)) (.spT (.lf 16606876 16777417) (.lf 19280546 19488744))) (.lf 29954563 30268338))) (.spC (.spT (.spC (.spT (.lf 16614981 16787073) (.lf 19289955 19480885)) (.spT (.lf 16623094 16776339) (.lf 19299374 19471466))) (.lf 29969182 30246902)) (.spT (.spC (.spT (.lf 16623102 16747004) (.lf 19299383 19460980)) (.spT (.lf 16631222 16755106) (.lf 19308812 19451552))) (.lf 29998478 30228093)))) (.spC (.spC (.spT (.spC (.spT (.lf 16639359 16745914) (.lf 19318258 19443678)) (.spT (.lf 16647484 16735164) (.lf 19327691 19434245))) (.lf 30013154 30206626)) (.spT (.spC (.spT (.lf 16647484 16736735) (.lf 19327691 19416942)) (.spT (.lf 16655616 16725984) (.lf 19337133 19407500))) (.lf 30042478 30151626))) (.spC (.spT (.spC (.spT (.lf 16663745 16724677) (.lf 19346570 19407502)) (.spT (.lf 16671886 16713915) (.lf 19356021 19398051))) (.lf 30071824 30132755)) (.spT (.spC (.spT (.lf 16680026 16704756) (.lf 19365473 19390202)) (.spT (.lf 16688171 16693989) (.lf 19374928 19380746))) (.lf 30086507 30111237)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p0 c4_B9_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p2 c4_B9_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p4 c4_B9_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p6 c4_B9_sub_104_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p8 c4_B9_sub_104_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p10 c4_B9_sub_104_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p12 c4_B9_sub_104_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B9_sub_104_p14 c4_B9_sub_104_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16508077 17915419) (.lf 19122478 20753911)) (.spT (.lf 16508077 17877960) (.lf 19122478 20716453))) (.lf 29674453 32203861)) (.spT (.spC (.spT (.lf 16508101 17870524) (.lf 19122506 20709021)) (.spT (.lf 16500020 17853193) (.lf 19113146 20690301))) (.lf 29659971 32153382))) (.spC (.spT (.spC (.spT (.lf 16508116 17832408) (.lf 19122524 20670908)) (.spT (.lf 16508116 17804342) (.lf 19122524 20642841))) (.lf 29693150 32090970)) (.spT (.spC (.spT (.lf 16499277 17786220) (.lf 19112284 20623200)) (.spT (.lf 16499277 17767556) (.lf 19112284 20604535))) (.lf 29693150 32043309)))) (.spC (.spC (.spT (.spC (.spT (.lf 16499277 17748069) (.lf 19112284 20585049)) (.spT (.lf 16491224 17721471) (.lf 19102957 20557066))) (.lf 29678658 31980929)) (.spT (.spC (.spT (.lf 16491224 17702815) (.lf 19102957 20538410)) (.spT (.lf 16491224 17684160) (.lf 19102957 20519755))) (.lf 29678658 31885652))) (.spC (.spT (.spC (.spT (.lf 16491224 17664505) (.lf 19102957 20500100)) (.spT (.lf 16491224 17645849) (.lf 19102957 20481445))) (.lf 29678658 31838014)) (.spT (.spC (.spT (.lf 16483935 17631118) (.lf 19094512 20465459)) (.spT (.lf 16417379 17611038) (.lf 19103859 20446767))) (.lf 29664167 31787608))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16417390 17600941) (.lf 19103872 20436672)) (.spT (.lf 16401326 17566331) (.lf 19085180 20399287))) (.lf 29616573 31692521)) (.spT (.spC (.spT (.lf 16475878 17556101) (.lf 19085180 20389057)) (.spT (.lf 16475878 17537408) (.lf 19085180 20370365))) (.lf 29616573 31644906))) (.spC (.spT (.spC (.spT (.lf 16475878 17527178) (.lf 19085180 20360135)) (.spT (.lf 16475878 17508486) (.lf 19085180 20341442))) (.lf 29616573 31597291)) (.spT (.spC (.spT (.lf 16407640 17487773) (.lf 19092527 20321820)) (.spT (.lf 16399648 17461254) (.lf 19083227 20293920))) (.lf 29616573 31549676)))) (.spC (.spC (.spT (.spC (.spT (.lf 16399648 17450838) (.lf 19083227 20283504)) (.spT (.lf 16407640 17430858) (.lf 19092527 20264905))) (.lf 29616573 31502061)) (.spT (.spC (.spT (.lf 16399648 17415127) (.lf 19083227 20247793)) (.spT (.lf 16407640 17395146) (.lf 19092527 20229193))) (.lf 29616573 31466350))) (.spC (.spT (.spC (.spT (.lf 16401326 17386007) (.lf 19085180 20218964)) (.spT (.lf 16401326 17367315) (.lf 19085180 20200271))) (.lf 29616573 31418735)) (.spT (.spC (.spT (.lf 16482220 17420996) (.lf 19092527 20180462)) (.spT (.lf 16474192 17394440) (.lf 19083227 20152563))) (.lf 29616573 31371119)))))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16482095 17387529) (.lf 19092381 20146975)) (.spT (.lf 16415507 17302269) (.lf 19101681 20137675))) (.lf 29711577 31337547)) (.spT (.spC (.spT (.lf 16475752 17352322) (.lf 19085034 20110706)) (.spT (.lf 16401201 17333629) (.lf 19085034 20092013))) (.lf 29711577 31289932))) (.spC (.spT (.spC (.spT (.lf 16409210 17312560) (.lf 19094353 20072291)) (.spT (.lf 16483797 17312560) (.lf 19094353 20072291))) (.lf 29630808 31161700)) (.spT (.spC (.spT (.lf 16409210 17283624) (.lf 19094353 20043355)) (.spT (.lf 16409210 17264923) (.lf 19094353 20024653))) (.lf 29630808 31114062)))) (.spC (.spC (.spT (.spC (.spT (.lf 16417238 17255974) (.lf 19103695 20017055)) (.spT (.lf 16425274 17245272) (.lf 19113046 20007705))) (.lf 29630794 31078407)) (.spT (.spC (.spT (.lf 16415534 17227185) (.lf 19101713 19987980)) (.spT (.lf 16490150 17208567) (.lf 19101713 19969362))) (.lf 29645262 31045376))) (.spC (.spT (.spC (.spT (.lf 16498191 17199395) (.lf 19111026 19961535)) (.spT (.lf 16431538 17188741) (.lf 19120335 19952226))) (.lf 29740592 31009626)) (.spT (.spC (.spT (.lf 16498206 17170265) (.lf 19111044 19932408)) (.spT (.lf 16431557 17150292) (.lf 19120358 19913781))) (.lf 29659745 30976580))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16498230 17134344) (.lf 19111072 19896491)) (.spT (.lf 16439585 17131651) (.lf 19129698 19896491))) (.lf 29755156 30940678)) (.spT (.spC (.spT (.lf 16469884 17104771) (.lf 19121498 19868425)) (.spT (.lf 16440565 17094080) (.lf 19130839 19859084))) (.lf 29769685 30907616))) (.spC (.spT (.spC (.spT (.lf 16468941 17077401) (.lf 19120403 19840896)) (.spT (.lf 16447612 17074707) (.lf 19139039 19840896))) (.lf 29721977 30824133)) (.spT (.spC (.spT (.lf 16448597 17055845) (.lf 19140185 19822200)) (.spT (.lf 16448597 17037153) (.lf 19140185 19803508))) (.lf 29688766 30743284)))) (.spC (.spC (.spT (.spC (.spT (.lf 16486731 17055477) (.lf 19141057 19784573)) (.spT (.lf 16486731 17055477) (.lf 19141057 19784573))) (.lf 29703284 30710088)) (.spT (.spC (.spT (.lf 16502878 17035735) (.lf 19159804 19767504)) (.spT (.lf 16502878 17026362) (.lf 19159804 19758131))) (.lf 29703284 30674272))) (.spC (.spT (.spC (.spT (.lf 16502851 17006649) (.lf 19159772 19738414)) (.spT (.lf 16510929 16995934) (.lf 19169151 19729035))) (.lf 29717773 30641123)) (.spT (.spC (.spT (.lf 16540252 16989469) (.lf 19159749 19721230)) (.spT (.lf 16518994 16968028) (.lf 19178515 19702465))) (.lf 29827893 30619884)))))) = true) ∧
    (evalC4Tree fn4_B9_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16510559 16950281) (.lf 19168722 19683322)) (.spT (.lf 16518645 16948943) (.lf 19178109 19683322))) (.lf 29841862 30587079)) (.spT (.spC (.spT (.lf 16533029 16938678) (.lf 19194809 19675438)) (.spT (.lf 16533029 16919988) (.lf 19194809 19656748))) (.lf 29856433 30565829))) (.spC (.spT (.spC (.spT (.lf 16525004 16938913) (.lf 19185492 19636873)) (.spT (.lf 16541110 16898775) (.lf 19204191 19636873))) (.lf 29871025 30532586)) (.spT (.spC (.spT (.lf 16549191 16889542) (.lf 19213573 19628977)) (.spT (.lf 16549191 16908360) (.lf 19213573 19610269))) (.lf 29885618 30511306)))) (.spC (.spC (.spT (.spC (.spT (.lf 16550182 16898732) (.lf 19214723 19600802)) (.spT (.lf 16558263 16888030) (.lf 19224105 19591420))) (.lf 29852301 30430048)) (.spT (.spC (.spT (.lf 16558263 16877543) (.lf 19224105 19580933)) (.spT (.lf 16566352 16866831) (.lf 19233497 19571542))) (.lf 29881468 30411368))) (.spC (.spT (.spC (.spT (.lf 16566356 16849578) (.lf 19233501 19554289)) (.spT (.lf 16574449 16838861) (.lf 19242897 19544893))) (.lf 29896072 30390017)) (.spT (.spC (.spT (.lf 16582546 16829685) (.lf 19252298 19537040)) (.spT (.lf 16582546 16820285) (.lf 19252298 19527639))) (.lf 29910677 30368661))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16590666 16808321) (.lf 19261726 19517001)) (.spT (.lf 16598771 16797588) (.lf 19271136 19507591))) (.lf 29939944 30301753)) (.spT (.spC (.spT (.lf 16606876 16805660) (.lf 19280546 19498158)) (.spT (.lf 16606876 16777417) (.lf 19280546 19488744))) (.lf 29954563 30268338))) (.spC (.spT (.spC (.spT (.lf 16614981 16787073) (.lf 19289955 19480885)) (.spT (.lf 16623094 16776339) (.lf 19299374 19471466))) (.lf 29969182 30246902)) (.spT (.spC (.spT (.lf 16623102 16747004) (.lf 19299383 19460980)) (.spT (.lf 16631222 16755106) (.lf 19308812 19451552))) (.lf 29998478 30228093)))) (.spC (.spC (.spT (.spC (.spT (.lf 16639359 16745914) (.lf 19318258 19443678)) (.spT (.lf 16647484 16735164) (.lf 19327691 19434245))) (.lf 30013154 30206626)) (.spT (.spC (.spT (.lf 16647484 16736735) (.lf 19327691 19416942)) (.spT (.lf 16655616 16725984) (.lf 19337133 19407500))) (.lf 30042478 30151626))) (.spC (.spT (.spC (.spT (.lf 16663745 16724677) (.lf 19346570 19407502)) (.spT (.lf 16671886 16713915) (.lf 19356021 19398051))) (.lf 30071824 30132755)) (.spT (.spC (.spT (.lf 16680026 16704756) (.lf 19365473 19390202)) (.spT (.lf 16688171 16693989) (.lf 19374928 19380746))) (.lf 30086507 30111237)))))) = true) :=
  ⟨c4_B9_sub_102, c4_B9_sub_103, c4_B9_sub_104⟩
