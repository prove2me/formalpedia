-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:30:30.779005+00:00
-- url     : https://prove2.me/submissions/4f7f4d09-f659-4bff-a5d5-1563d763c97b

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_149_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16523279 16523279) (.lf 18961629 19092338)) (.spT (.lf 16520198 16520198) (.lf 18961629 19083075))) (.lf 29473481 29680281)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16517218 16517218) (.lf 18961634 19080535)) (.spT (.lf 16514338 16514338) (.lf 18961634 19080535))) (.lf 29459097 29654052)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16511559 16511559) (.lf 18961634 19068713)) (.spT (.lf 16508880 16508880) (.lf 18961634 19068713))) (.lf 29459097 29642231)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16506301 16506301) (.lf 18952375 19056892)) (.spT (.lf 16503823 16503823) (.lf 18952375 19056892))) (.lf 29459097 29630410)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16501444 16501444) (.lf 18952375 19047647)) (.spT (.lf 16499165 16499165) (.lf 18952375 19047647))) (.lf 29444713 29616002)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16496986 16496986) (.lf 18952375 19045080)) (.spT (.lf 16494907 16494907) (.lf 18952375 19035826))) (.lf 29444713 29604181)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16492927 16492927) (.lf 18952375 19034251)) (.spT (.lf 16491046 16491046) (.lf 18952375 19024997))) (.lf 29444713 29592359)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16489265 16489265) (.lf 18952375 19022435)) (.spT (.lf 16487584 16487584) (.lf 18952375 19022435))) (.lf 29444713 29580543)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p8 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16486002 16486002) (.lf 18961629 19019893)) (.spT (.lf 16484519 16484519) (.lf 18952371 19010635))) (.lf 29459090 29535871)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p9 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16483135 16483135) (.lf 18952371 19008078)) (.spT (.lf 16481850 16481850) (.lf 18952371 19008078))) (.lf 29459090 29524055)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p10 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16480664 16480664) (.lf 18952375 19005513)) (.spT (.lf 16479577 16479577) (.lf 18952375 18996255))) (.lf 29459097 29512235)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p11 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16478589 16478589) (.lf 18952375 18993692)) (.spT (.lf 16477701 16477701) (.lf 18961634 18993692))) (.lf 29459097 29500414)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p12 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16476910 16476910) (.lf 18961629 18993693)) (.spT (.lf 16476219 16476219) (.lf 18961629 18984435))) (.lf 29459090 29500413)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p13 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16475627 16475627) (.lf 18961629 18981872)) (.spT (.lf 16475133 16475133) (.lf 18961629 18981872))) (.lf 29459090 29488591)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p14 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16474738 16474738) (.lf 18961629 18979303)) (.spT (.lf 16474442 16474442) (.lf 18970893 18979303))) (.lf 29473481 29491155)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_149_p15 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16474245 16474245) (.lf 18970893 18976739)) (.spT (.lf 16474146 16474146) (.lf 18970893 18976739))) (.lf 29473481 29479328)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_149 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16523279 16523279) (.lf 18961629 19092338)) (.spT (.lf 16520198 16520198) (.lf 18961629 19083075))) (.lf 29473481 29680281)) (.spT (.spC (.spT (.lf 16517218 16517218) (.lf 18961634 19080535)) (.spT (.lf 16514338 16514338) (.lf 18961634 19080535))) (.lf 29459097 29654052))) (.spC (.spT (.spC (.spT (.lf 16511559 16511559) (.lf 18961634 19068713)) (.spT (.lf 16508880 16508880) (.lf 18961634 19068713))) (.lf 29459097 29642231)) (.spT (.spC (.spT (.lf 16506301 16506301) (.lf 18952375 19056892)) (.spT (.lf 16503823 16503823) (.lf 18952375 19056892))) (.lf 29459097 29630410)))) (.spC (.spC (.spT (.spC (.spT (.lf 16501444 16501444) (.lf 18952375 19047647)) (.spT (.lf 16499165 16499165) (.lf 18952375 19047647))) (.lf 29444713 29616002)) (.spT (.spC (.spT (.lf 16496986 16496986) (.lf 18952375 19045080)) (.spT (.lf 16494907 16494907) (.lf 18952375 19035826))) (.lf 29444713 29604181))) (.spC (.spT (.spC (.spT (.lf 16492927 16492927) (.lf 18952375 19034251)) (.spT (.lf 16491046 16491046) (.lf 18952375 19024997))) (.lf 29444713 29592359)) (.spT (.spC (.spT (.lf 16489265 16489265) (.lf 18952375 19022435)) (.spT (.lf 16487584 16487584) (.lf 18952375 19022435))) (.lf 29444713 29580543))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16486002 16486002) (.lf 18961629 19019893)) (.spT (.lf 16484519 16484519) (.lf 18952371 19010635))) (.lf 29459090 29535871)) (.spT (.spC (.spT (.lf 16483135 16483135) (.lf 18952371 19008078)) (.spT (.lf 16481850 16481850) (.lf 18952371 19008078))) (.lf 29459090 29524055))) (.spC (.spT (.spC (.spT (.lf 16480664 16480664) (.lf 18952375 19005513)) (.spT (.lf 16479577 16479577) (.lf 18952375 18996255))) (.lf 29459097 29512235)) (.spT (.spC (.spT (.lf 16478589 16478589) (.lf 18952375 18993692)) (.spT (.lf 16477701 16477701) (.lf 18961634 18993692))) (.lf 29459097 29500414)))) (.spC (.spC (.spT (.spC (.spT (.lf 16476910 16476910) (.lf 18961629 18993693)) (.spT (.lf 16476219 16476219) (.lf 18961629 18984435))) (.lf 29459090 29500413)) (.spT (.spC (.spT (.lf 16475627 16475627) (.lf 18961629 18981872)) (.spT (.lf 16475133 16475133) (.lf 18961629 18981872))) (.lf 29459090 29488591))) (.spC (.spT (.spC (.spT (.lf 16474738 16474738) (.lf 18961629 18979303)) (.spT (.lf 16474442 16474442) (.lf 18970893 18979303))) (.lf 29473481 29491155)) (.spT (.spC (.spT (.lf 16474245 16474245) (.lf 18970893 18976739)) (.spT (.lf 16474146 16474146) (.lf 18970893 18976739))) (.lf 29473481 29479328)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p0 c4_B2a_sub_149_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p2 c4_B2a_sub_149_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p4 c4_B2a_sub_149_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p6 c4_B2a_sub_149_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p8 c4_B2a_sub_149_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p10 c4_B2a_sub_149_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p12 c4_B2a_sub_149_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B2a_sub_149_p14 c4_B2a_sub_149_p15))))

private theorem c4_B2a_sub_150_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42386188 42386188) (.lf 46880992 48251848)) (.spT (.lf 42317912 42317912) (.lf 46812385 48160373))) (.spC (.spT (.lf 42250970 42250970) (.lf 46743890 48069076)) (.spT (.lf 42185348 42185348) (.lf 46675451 47977824)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42121032 42121032) (.lf 46630003 47886816)) (.spT (.lf 42058011 42058011) (.lf 46584510 47818577))) (.spC (.spT (.lf 41996272 41996272) (.lf 46516316 47727680)) (.spT (.lf 41935803 41935803) (.lf 46448210 47659574)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41876591 41876591) (.lf 46402316 47568209)) (.spT (.lf 41818626 41818626) (.lf 46357045 47500303))) (.spC (.spT (.lf 41761897 41761897) (.lf 46289183 47409850)) (.spT (.lf 41706392 41706392) (.lf 46244001 47342077)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41652101 41652101) (.lf 46199039 47274678)) (.spT (.lf 41599014 41599014) (.lf 46153945 47207037))) (.spC (.spT (.lf 41547121 41547121) (.lf 46108894 47139461)) (.spT (.lf 41496412 41496412) (.lf 46063888 47071952)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41446877 41446877) (.lf 46020843 47006944)) (.spT (.lf 41398508 41398508) (.lf 45975945 46939597))) (.spC (.spT (.lf 41351295 41351295) (.lf 45931047 46872249)) (.spT (.lf 41305230 41305230) (.lf 45886214 46805000)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41260303 41260303) (.lf 45841512 46737926)) (.spT (.lf 41216508 41216508) (.lf 45819140 46693181))) (.spC (.spT (.lf 41173836 41173836) (.lf 45774394 46626041)) (.spT (.lf 41132279 41132279) (.lf 45729693 46558989)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41091829 41091829) (.lf 45707167 46514198)) (.spT (.lf 41052481 41052481) (.lf 45662553 46447277))) (.spC (.spT (.lf 41014225 41014225) (.lf 45640278 46402718)) (.spT (.lf 40977056 40977056) (.lf 45595729 46358169)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_150_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40940967 40940967) (.lf 45573553 46291541)) (.spT (.lf 40905951 40905951) (.lf 45551311 46247057))) (.spC (.spT (.lf 40872003 40872003) (.lf 45506849 46202595)) (.spT (.lf 40839115 40839115) (.lf 45484629 46158155)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_150 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42386188 42386188) (.lf 46880992 48251848)) (.spT (.lf 42317912 42317912) (.lf 46812385 48160373))) (.spC (.spT (.lf 42250970 42250970) (.lf 46743890 48069076)) (.spT (.lf 42185348 42185348) (.lf 46675451 47977824)))) (.spC (.spC (.spT (.lf 42121032 42121032) (.lf 46630003 47886816)) (.spT (.lf 42058011 42058011) (.lf 46584510 47818577))) (.spC (.spT (.lf 41996272 41996272) (.lf 46516316 47727680)) (.spT (.lf 41935803 41935803) (.lf 46448210 47659574))))) (.spC (.spC (.spC (.spT (.lf 41876591 41876591) (.lf 46402316 47568209)) (.spT (.lf 41818626 41818626) (.lf 46357045 47500303))) (.spC (.spT (.lf 41761897 41761897) (.lf 46289183 47409850)) (.spT (.lf 41706392 41706392) (.lf 46244001 47342077)))) (.spC (.spC (.spT (.lf 41652101 41652101) (.lf 46199039 47274678)) (.spT (.lf 41599014 41599014) (.lf 46153945 47207037))) (.spC (.spT (.lf 41547121 41547121) (.lf 46108894 47139461)) (.spT (.lf 41496412 41496412) (.lf 46063888 47071952)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41446877 41446877) (.lf 46020843 47006944)) (.spT (.lf 41398508 41398508) (.lf 45975945 46939597))) (.spC (.spT (.lf 41351295 41351295) (.lf 45931047 46872249)) (.spT (.lf 41305230 41305230) (.lf 45886214 46805000)))) (.spC (.spC (.spT (.lf 41260303 41260303) (.lf 45841512 46737926)) (.spT (.lf 41216508 41216508) (.lf 45819140 46693181))) (.spC (.spT (.lf 41173836 41173836) (.lf 45774394 46626041)) (.spT (.lf 41132279 41132279) (.lf 45729693 46558989))))) (.spC (.spC (.spC (.spT (.lf 41091829 41091829) (.lf 45707167 46514198)) (.spT (.lf 41052481 41052481) (.lf 45662553 46447277))) (.spC (.spT (.lf 41014225 41014225) (.lf 45640278 46402718)) (.spT (.lf 40977056 40977056) (.lf 45595729 46358169)))) (.spC (.spC (.spT (.lf 40940967 40940967) (.lf 45573553 46291541)) (.spT (.lf 40905951 40905951) (.lf 45551311 46247057))) (.spC (.spT (.lf 40872003 40872003) (.lf 45506849 46202595)) (.spT (.lf 40839115 40839115) (.lf 45484629 46158155))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B2a_sub_150_p0 c4_B2a_sub_150_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B2a_sub_150_p2 c4_B2a_sub_150_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B2a_sub_150_p4 c4_B2a_sub_150_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B2a_sub_150_p6 c4_B2a_sub_150_p7)))

private theorem c4_B2a_sub_151_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40807284 40807284) (.lf 45465681 46118119)) (.spT (.lf 40776502 40776502) (.lf 45443491 46073741))) (.spC (.spT (.lf 40746764 40746764) (.lf 45421302 46029362)) (.spT (.lf 40718066 40718066) (.lf 45399135 45985027)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40690402 40690402) (.lf 45376956 45940714)) (.spT (.lf 40663768 40663768) (.lf 45354800 45896400))) (.spC (.spT (.lf 40638158 40638158) (.lf 45332686 45852152)) (.spT (.lf 40613569 40613569) (.lf 45310551 45807882)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40589996 40589996) (.lf 45310648 45785930)) (.spT (.lf 40567436 40567436) (.lf 45288535 45741703))) (.spC (.spT (.lf 40545883 40545883) (.lf 45266421 45697476)) (.spT (.lf 40525335 40525335) (.lf 45266421 45675373)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40505788 40505788) (.lf 45244307 45631135)) (.spT (.lf 40487239 40487239) (.lf 45244307 45609043))) (.spC (.spT (.lf 40469685 40469685) (.lf 45222226 45586973)) (.spT (.lf 40453121 40453121) (.lf 45222226 45564892)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40437547 40437547) (.lf 45222334 45521160)) (.spT (.lf 40422959 40422959) (.lf 45200253 45499079))) (.spC (.spT (.lf 40409354 40409354) (.lf 45200264 45477019)) (.spT (.lf 40396731 40396731) (.lf 45200264 45454949)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40385087 40385087) (.lf 45200264 45432878)) (.spT (.lf 40374420 40374420) (.lf 45200264 45410808))) (.spC (.spT (.lf 40364728 40364728) (.lf 45200264 45388737)) (.spT (.lf 40356011 40356011) (.lf 45200264 45366667)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40348265 40348265) (.lf 45200264 45344597)) (.spT (.lf 40341491 40341491) (.lf 45200264 45322526))) (.spC (.spT (.lf 40335686 40335686) (.lf 45200264 45300456)) (.spT (.lf 40330851 40330851) (.lf 45200264 45300456)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_151_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40326983 40326983) (.lf 45200253 45278396)) (.spT (.lf 40324083 40324083) (.lf 45222334 45278396))) (.spC (.spT (.lf 40322150 40322150) (.lf 45222334 45256315)) (.spT (.lf 40321184 40321184) (.lf 45222334 45234234)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_151 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40807284 40807284) (.lf 45465681 46118119)) (.spT (.lf 40776502 40776502) (.lf 45443491 46073741))) (.spC (.spT (.lf 40746764 40746764) (.lf 45421302 46029362)) (.spT (.lf 40718066 40718066) (.lf 45399135 45985027)))) (.spC (.spC (.spT (.lf 40690402 40690402) (.lf 45376956 45940714)) (.spT (.lf 40663768 40663768) (.lf 45354800 45896400))) (.spC (.spT (.lf 40638158 40638158) (.lf 45332686 45852152)) (.spT (.lf 40613569 40613569) (.lf 45310551 45807882))))) (.spC (.spC (.spC (.spT (.lf 40589996 40589996) (.lf 45310648 45785930)) (.spT (.lf 40567436 40567436) (.lf 45288535 45741703))) (.spC (.spT (.lf 40545883 40545883) (.lf 45266421 45697476)) (.spT (.lf 40525335 40525335) (.lf 45266421 45675373)))) (.spC (.spC (.spT (.lf 40505788 40505788) (.lf 45244307 45631135)) (.spT (.lf 40487239 40487239) (.lf 45244307 45609043))) (.spC (.spT (.lf 40469685 40469685) (.lf 45222226 45586973)) (.spT (.lf 40453121 40453121) (.lf 45222226 45564892)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40437547 40437547) (.lf 45222334 45521160)) (.spT (.lf 40422959 40422959) (.lf 45200253 45499079))) (.spC (.spT (.lf 40409354 40409354) (.lf 45200264 45477019)) (.spT (.lf 40396731 40396731) (.lf 45200264 45454949)))) (.spC (.spC (.spT (.lf 40385087 40385087) (.lf 45200264 45432878)) (.spT (.lf 40374420 40374420) (.lf 45200264 45410808))) (.spC (.spT (.lf 40364728 40364728) (.lf 45200264 45388737)) (.spT (.lf 40356011 40356011) (.lf 45200264 45366667))))) (.spC (.spC (.spC (.spT (.lf 40348265 40348265) (.lf 45200264 45344597)) (.spT (.lf 40341491 40341491) (.lf 45200264 45322526))) (.spC (.spT (.lf 40335686 40335686) (.lf 45200264 45300456)) (.spT (.lf 40330851 40330851) (.lf 45200264 45300456)))) (.spC (.spC (.spT (.lf 40326983 40326983) (.lf 45200253 45278396)) (.spT (.lf 40324083 40324083) (.lf 45222334 45278396))) (.spC (.spT (.lf 40322150 40322150) (.lf 45222334 45256315)) (.spT (.lf 40321184 40321184) (.lf 45222334 45234234))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B2a_sub_151_p0 c4_B2a_sub_151_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B2a_sub_151_p2 c4_B2a_sub_151_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B2a_sub_151_p4 c4_B2a_sub_151_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B2a_sub_151_p6 c4_B2a_sub_151_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16523279 16523279) (.lf 18961629 19092338)) (.spT (.lf 16520198 16520198) (.lf 18961629 19083075))) (.lf 29473481 29680281)) (.spT (.spC (.spT (.lf 16517218 16517218) (.lf 18961634 19080535)) (.spT (.lf 16514338 16514338) (.lf 18961634 19080535))) (.lf 29459097 29654052))) (.spC (.spT (.spC (.spT (.lf 16511559 16511559) (.lf 18961634 19068713)) (.spT (.lf 16508880 16508880) (.lf 18961634 19068713))) (.lf 29459097 29642231)) (.spT (.spC (.spT (.lf 16506301 16506301) (.lf 18952375 19056892)) (.spT (.lf 16503823 16503823) (.lf 18952375 19056892))) (.lf 29459097 29630410)))) (.spC (.spC (.spT (.spC (.spT (.lf 16501444 16501444) (.lf 18952375 19047647)) (.spT (.lf 16499165 16499165) (.lf 18952375 19047647))) (.lf 29444713 29616002)) (.spT (.spC (.spT (.lf 16496986 16496986) (.lf 18952375 19045080)) (.spT (.lf 16494907 16494907) (.lf 18952375 19035826))) (.lf 29444713 29604181))) (.spC (.spT (.spC (.spT (.lf 16492927 16492927) (.lf 18952375 19034251)) (.spT (.lf 16491046 16491046) (.lf 18952375 19024997))) (.lf 29444713 29592359)) (.spT (.spC (.spT (.lf 16489265 16489265) (.lf 18952375 19022435)) (.spT (.lf 16487584 16487584) (.lf 18952375 19022435))) (.lf 29444713 29580543))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16486002 16486002) (.lf 18961629 19019893)) (.spT (.lf 16484519 16484519) (.lf 18952371 19010635))) (.lf 29459090 29535871)) (.spT (.spC (.spT (.lf 16483135 16483135) (.lf 18952371 19008078)) (.spT (.lf 16481850 16481850) (.lf 18952371 19008078))) (.lf 29459090 29524055))) (.spC (.spT (.spC (.spT (.lf 16480664 16480664) (.lf 18952375 19005513)) (.spT (.lf 16479577 16479577) (.lf 18952375 18996255))) (.lf 29459097 29512235)) (.spT (.spC (.spT (.lf 16478589 16478589) (.lf 18952375 18993692)) (.spT (.lf 16477701 16477701) (.lf 18961634 18993692))) (.lf 29459097 29500414)))) (.spC (.spC (.spT (.spC (.spT (.lf 16476910 16476910) (.lf 18961629 18993693)) (.spT (.lf 16476219 16476219) (.lf 18961629 18984435))) (.lf 29459090 29500413)) (.spT (.spC (.spT (.lf 16475627 16475627) (.lf 18961629 18981872)) (.spT (.lf 16475133 16475133) (.lf 18961629 18981872))) (.lf 29459090 29488591))) (.spC (.spT (.spC (.spT (.lf 16474738 16474738) (.lf 18961629 18979303)) (.spT (.lf 16474442 16474442) (.lf 18970893 18979303))) (.lf 29473481 29491155)) (.spT (.spC (.spT (.lf 16474245 16474245) (.lf 18970893 18976739)) (.spT (.lf 16474146 16474146) (.lf 18970893 18976739))) (.lf 29473481 29479328)))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 42386188 42386188) (.lf 46880992 48251848)) (.spT (.lf 42317912 42317912) (.lf 46812385 48160373))) (.spC (.spT (.lf 42250970 42250970) (.lf 46743890 48069076)) (.spT (.lf 42185348 42185348) (.lf 46675451 47977824)))) (.spC (.spC (.spT (.lf 42121032 42121032) (.lf 46630003 47886816)) (.spT (.lf 42058011 42058011) (.lf 46584510 47818577))) (.spC (.spT (.lf 41996272 41996272) (.lf 46516316 47727680)) (.spT (.lf 41935803 41935803) (.lf 46448210 47659574))))) (.spC (.spC (.spC (.spT (.lf 41876591 41876591) (.lf 46402316 47568209)) (.spT (.lf 41818626 41818626) (.lf 46357045 47500303))) (.spC (.spT (.lf 41761897 41761897) (.lf 46289183 47409850)) (.spT (.lf 41706392 41706392) (.lf 46244001 47342077)))) (.spC (.spC (.spT (.lf 41652101 41652101) (.lf 46199039 47274678)) (.spT (.lf 41599014 41599014) (.lf 46153945 47207037))) (.spC (.spT (.lf 41547121 41547121) (.lf 46108894 47139461)) (.spT (.lf 41496412 41496412) (.lf 46063888 47071952)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41446877 41446877) (.lf 46020843 47006944)) (.spT (.lf 41398508 41398508) (.lf 45975945 46939597))) (.spC (.spT (.lf 41351295 41351295) (.lf 45931047 46872249)) (.spT (.lf 41305230 41305230) (.lf 45886214 46805000)))) (.spC (.spC (.spT (.lf 41260303 41260303) (.lf 45841512 46737926)) (.spT (.lf 41216508 41216508) (.lf 45819140 46693181))) (.spC (.spT (.lf 41173836 41173836) (.lf 45774394 46626041)) (.spT (.lf 41132279 41132279) (.lf 45729693 46558989))))) (.spC (.spC (.spC (.spT (.lf 41091829 41091829) (.lf 45707167 46514198)) (.spT (.lf 41052481 41052481) (.lf 45662553 46447277))) (.spC (.spT (.lf 41014225 41014225) (.lf 45640278 46402718)) (.spT (.lf 40977056 40977056) (.lf 45595729 46358169)))) (.spC (.spC (.spT (.lf 40940967 40940967) (.lf 45573553 46291541)) (.spT (.lf 40905951 40905951) (.lf 45551311 46247057))) (.spC (.spT (.lf 40872003 40872003) (.lf 45506849 46202595)) (.spT (.lf 40839115 40839115) (.lf 45484629 46158155))))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40807284 40807284) (.lf 45465681 46118119)) (.spT (.lf 40776502 40776502) (.lf 45443491 46073741))) (.spC (.spT (.lf 40746764 40746764) (.lf 45421302 46029362)) (.spT (.lf 40718066 40718066) (.lf 45399135 45985027)))) (.spC (.spC (.spT (.lf 40690402 40690402) (.lf 45376956 45940714)) (.spT (.lf 40663768 40663768) (.lf 45354800 45896400))) (.spC (.spT (.lf 40638158 40638158) (.lf 45332686 45852152)) (.spT (.lf 40613569 40613569) (.lf 45310551 45807882))))) (.spC (.spC (.spC (.spT (.lf 40589996 40589996) (.lf 45310648 45785930)) (.spT (.lf 40567436 40567436) (.lf 45288535 45741703))) (.spC (.spT (.lf 40545883 40545883) (.lf 45266421 45697476)) (.spT (.lf 40525335 40525335) (.lf 45266421 45675373)))) (.spC (.spC (.spT (.lf 40505788 40505788) (.lf 45244307 45631135)) (.spT (.lf 40487239 40487239) (.lf 45244307 45609043))) (.spC (.spT (.lf 40469685 40469685) (.lf 45222226 45586973)) (.spT (.lf 40453121 40453121) (.lf 45222226 45564892)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40437547 40437547) (.lf 45222334 45521160)) (.spT (.lf 40422959 40422959) (.lf 45200253 45499079))) (.spC (.spT (.lf 40409354 40409354) (.lf 45200264 45477019)) (.spT (.lf 40396731 40396731) (.lf 45200264 45454949)))) (.spC (.spC (.spT (.lf 40385087 40385087) (.lf 45200264 45432878)) (.spT (.lf 40374420 40374420) (.lf 45200264 45410808))) (.spC (.spT (.lf 40364728 40364728) (.lf 45200264 45388737)) (.spT (.lf 40356011 40356011) (.lf 45200264 45366667))))) (.spC (.spC (.spC (.spT (.lf 40348265 40348265) (.lf 45200264 45344597)) (.spT (.lf 40341491 40341491) (.lf 45200264 45322526))) (.spC (.spT (.lf 40335686 40335686) (.lf 45200264 45300456)) (.spT (.lf 40330851 40330851) (.lf 45200264 45300456)))) (.spC (.spC (.spT (.lf 40326983 40326983) (.lf 45200253 45278396)) (.spT (.lf 40324083 40324083) (.lf 45222334 45278396))) (.spC (.spT (.lf 40322150 40322150) (.lf 45222334 45256315)) (.spT (.lf 40321184 40321184) (.lf 45222334 45234234))))))) = true) :=
  ⟨c4_B2a_sub_149, c4_B2a_sub_150, c4_B2a_sub_151⟩
