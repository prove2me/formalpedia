-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:30.933047+00:00
-- url     : https://prove2.me/submissions/c0740764-eff9-40fb-849b-aa4fcfe06232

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
import Definitions.hex_81.hex_f8.Def_YuHalf_Cert_Data_C4_B6_Base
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

private theorem c4_B6_sub_39_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11690802 16714276) (.lf 14117195 20188429)) (.spT (.lf 11668035 16666057) (.lf 14089703 20133445))) (.lf 18965500 27124831)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11617803 16593934) (.lf 14062211 20082022)) (.spT (.lf 11595156 16552763) (.lf 14034799 20034051))) (.lf 18910045 27032407)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11566881 16503146) (.lf 14000574 19975945)) (.spT (.lf 11522624 16433054) (.lf 13980056 19928068))) (.lf 18873147 26940127)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11488899 16394247) (.lf 13939139 19879031)) (.spT (.lf 11477658 16343100) (.lf 13925500 19824475))) (.lf 18817909 26829650)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p4 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11450883 16294574) (.lf 13893014 19767828)) (.spT (.lf 11422981 16208277) (.lf 13859162 19727205))) (.lf 18781369 26756677)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p5 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11346682 16165355) (.lf 13832146 19677423)) (.spT (.lf 11324521 16124937) (.lf 13805130 19630145))) (.lf 18735605 26655997)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p6 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11307956 16082817) (.lf 13784937 19582899)) (.spT (.lf 11285849 16035760) (.lf 13757987 19528999))) (.lf 18689913 26564666)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p7 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11259100 15978944) (.lf 13725379 19490711)) (.spT (.lf 11210397 15932280) (.lf 13698624 19437201))) (.lf 18653445 26491730)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p8 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11193999 15872712) (.lf 13678586 19399223)) (.spT (.lf 11145493 15826213) (.lf 13651896 19345843))) (.lf 18607988 26409870)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p9 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11123746 15788682) (.lf 13625258 19301444)) (.spT (.lf 11101999 15755593) (.lf 13598620 19261488))) (.lf 18571680 26319100)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p10 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11091189 15701752) (.lf 13585379 19204233)) (.spT (.lf 11058631 15619243) (.lf 13545501 19164354))) (.lf 18535442 26246660)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p11 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11047885 15581666) (.lf 13532337 19123332)) (.spT (.lf 11026222 15548809) (.lf 13505803 19083531))) (.lf 18499275 26165285)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p12 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11004692 15510548) (.lf 13479431 19038368)) (.spT (.lf 10983071 15477755) (.lf 13452949 18998644))) (.lf 18463152 26093052)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p13 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10930902 15411386) (.lf 13421155 18950167)) (.spT (.lf 10894060 15375591) (.lf 13408074 18910924))) (.lf 18436120 26020966)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p14 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10871321 15323613) (.lf 13380087 18877698)) (.spT (.lf 10850334 15291729) (.lf 13354257 18838953))) (.lf 18400147 25949020)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_39_p15 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10824027 15233568) (.lf 13353980 18806801)) (.spT (.lf 10803131 15214938) (.lf 13328200 18755241))) (.lf 18364244 25877214)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_39 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11690802 16714276) (.lf 14117195 20188429)) (.spT (.lf 11668035 16666057) (.lf 14089703 20133445))) (.lf 18965500 27124831)) (.spT (.spC (.spT (.lf 11617803 16593934) (.lf 14062211 20082022)) (.spT (.lf 11595156 16552763) (.lf 14034799 20034051))) (.lf 18910045 27032407))) (.spC (.spT (.spC (.spT (.lf 11566881 16503146) (.lf 14000574 19975945)) (.spT (.lf 11522624 16433054) (.lf 13980056 19928068))) (.lf 18873147 26940127)) (.spT (.spC (.spT (.lf 11488899 16394247) (.lf 13939139 19879031)) (.spT (.lf 11477658 16343100) (.lf 13925500 19824475))) (.lf 18817909 26829650)))) (.spC (.spC (.spT (.spC (.spT (.lf 11450883 16294574) (.lf 13893014 19767828)) (.spT (.lf 11422981 16208277) (.lf 13859162 19727205))) (.lf 18781369 26756677)) (.spT (.spC (.spT (.lf 11346682 16165355) (.lf 13832146 19677423)) (.spT (.lf 11324521 16124937) (.lf 13805130 19630145))) (.lf 18735605 26655997))) (.spC (.spT (.spC (.spT (.lf 11307956 16082817) (.lf 13784937 19582899)) (.spT (.lf 11285849 16035760) (.lf 13757987 19528999))) (.lf 18689913 26564666)) (.spT (.spC (.spT (.lf 11259100 15978944) (.lf 13725379 19490711)) (.spT (.lf 11210397 15932280) (.lf 13698624 19437201))) (.lf 18653445 26491730))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11193999 15872712) (.lf 13678586 19399223)) (.spT (.lf 11145493 15826213) (.lf 13651896 19345843))) (.lf 18607988 26409870)) (.spT (.spC (.spT (.lf 11123746 15788682) (.lf 13625258 19301444)) (.spT (.lf 11101999 15755593) (.lf 13598620 19261488))) (.lf 18571680 26319100))) (.spC (.spT (.spC (.spT (.lf 11091189 15701752) (.lf 13585379 19204233)) (.spT (.lf 11058631 15619243) (.lf 13545501 19164354))) (.lf 18535442 26246660)) (.spT (.spC (.spT (.lf 11047885 15581666) (.lf 13532337 19123332)) (.spT (.lf 11026222 15548809) (.lf 13505803 19083531))) (.lf 18499275 26165285)))) (.spC (.spC (.spT (.spC (.spT (.lf 11004692 15510548) (.lf 13479431 19038368)) (.spT (.lf 10983071 15477755) (.lf 13452949 18998644))) (.lf 18463152 26093052)) (.spT (.spC (.spT (.lf 10930902 15411386) (.lf 13421155 18950167)) (.spT (.lf 10894060 15375591) (.lf 13408074 18910924))) (.lf 18436120 26020966))) (.spC (.spT (.spC (.spT (.lf 10871321 15323613) (.lf 13380087 18877698)) (.spT (.lf 10850334 15291729) (.lf 13354257 18838953))) (.lf 18400147 25949020)) (.spT (.spC (.spT (.lf 10824027 15233568) (.lf 13353980 18806801)) (.spT (.lf 10803131 15214938) (.lf 13328200 18755241))) (.lf 18364244 25877214)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p0 c4_B6_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p2 c4_B6_sub_39_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p4 c4_B6_sub_39_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p6 c4_B6_sub_39_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p8 c4_B6_sub_39_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p10 c4_B6_sub_39_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p12 c4_B6_sub_39_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B6_sub_39_p14 c4_B6_sub_39_p15))))

private theorem c4_B6_sub_40_p0 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10757115 15131585) (.lf 13303486 18717290)) (.spT (.lf 10736309 15099922) (.lf 13277754 18678692))) (.lf 18330192 25800325)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p1 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10716345 15060295) (.lf 13253064 18632410)) (.spT (.lf 10705838 15037810) (.lf 13240071 18606423))) (.lf 18312309 25746676)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p2 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10684170 15000255) (.lf 13213273 18561645)) (.spT (.lf 10663424 14968685) (.lf 13187616 18523159))) (.lf 18276595 25675283)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p3 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10652970 14936520) (.lf 13174688 18487510)) (.spT (.lf 10591204 14862951) (.lf 13161884 18461903))) (.lf 18240933 25612875)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p4 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10565462 14823967) (.lf 13129894 18414172)) (.spT (.lf 10555174 14789108) (.lf 13117110 18375818))) (.lf 23337093 32728041)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p5 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10539720 14760943) (.lf 13097904 18342401)) (.spT (.lf 10519175 14729626) (.lf 13072372 18304103))) (.lf 23231879 32655294)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p6 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10508922 14703326) (.lf 13059631 18274319)) (.spT (.lf 10488417 14672070) (.lf 13034149 18236096))) (.lf 23257500 32650162)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p7 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10467932 14596438) (.lf 13008692 18204317)) (.spT (.lf 10467932 14621796) (.lf 13008692 18178860))) (.lf 23234788 32589918)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p8 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10442469 14579593) (.lf 12977049 18128005)) (.spT (.lf 10432241 14557648) (.lf 12964339 18102585))) (.lf 23200972 32518090)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p9 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10366399 14473642) (.lf 12945357 18063956)) (.spT (.lf 10346073 14442608) (.lf 12919974 18025882))) (.lf 23167003 32445663)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p10 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10330947 14380468) (.lf 12901085 18008898)) (.spT (.lf 10310651 14387200) (.lf 12875739 17958206))) (.lf 23274188 32382252)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p11 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10265500 14318113) (.lf 12882197 17941231)) (.spT (.lf 10245332 14287268) (.lf 12856888 17903267))) (.lf 23240112 32318849)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p12 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10233694 14260711) (.lf 12842283 17872603)) (.spT (.lf 10213765 14230231) (.lf 12817274 17835089))) (.lf 23217439 32390922)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p13 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 10198818 14211500) (.lf 10198818 14181621)) (.lf 12798517 17811083)) (.spT (.spC (.spT (.lf 8879793 12335897) (.lf 10193843 14167603)) (.spT (.lf 8866792 12318679) (.lf 10178918 14147703))) (.lf 12786030 17773624))) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p14 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23183462 32336285) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p15 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8862450 12307988) (.lf 10173933 14136116)) (.spT (.lf 8858120 12293970) (.lf 10168963 14121206))) (.lf 12773526 17743581)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p16 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8849461 12277883) (.lf 10159023 14103332)) (.spT (.lf 8832177 12261607) (.lf 10139181 14083491))) (.lf 12748578 17718633)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p17 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23160789 32276373) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p18 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8827579 12244470) (.lf 10133902 14065405)) (.spT (.lf 8818983 12270989) (.lf 10124034 14050604))) (.lf 12742368 17689104)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p19 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 8810320 12227595) (.lf 10114090 14044970)) (.spT (.lf 8797452 12245079) (.lf 10099318 14020350))) (.lf 12717456 17651736)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_40_p20 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 23126878 32213073) = true :=
  (evalC4Tree_of_params p_fn4_B6_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_40 :
    evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10757115 15131585) (.lf 13303486 18717290)) (.spT (.lf 10736309 15099922) (.lf 13277754 18678692))) (.lf 18330192 25800325)) (.spT (.spC (.spT (.lf 10716345 15060295) (.lf 13253064 18632410)) (.spT (.lf 10705838 15037810) (.lf 13240071 18606423))) (.lf 18312309 25746676))) (.spC (.spT (.spC (.spT (.lf 10684170 15000255) (.lf 13213273 18561645)) (.spT (.lf 10663424 14968685) (.lf 13187616 18523159))) (.lf 18276595 25675283)) (.spT (.spC (.spT (.lf 10652970 14936520) (.lf 13174688 18487510)) (.spT (.lf 10591204 14862951) (.lf 13161884 18461903))) (.lf 18240933 25612875)))) (.spC (.spC (.spT (.spC (.spT (.lf 10565462 14823967) (.lf 13129894 18414172)) (.spT (.lf 10555174 14789108) (.lf 13117110 18375818))) (.lf 23337093 32728041)) (.spT (.spC (.spT (.lf 10539720 14760943) (.lf 13097904 18342401)) (.spT (.lf 10519175 14729626) (.lf 13072372 18304103))) (.lf 23231879 32655294))) (.spC (.spT (.spC (.spT (.lf 10508922 14703326) (.lf 13059631 18274319)) (.spT (.lf 10488417 14672070) (.lf 13034149 18236096))) (.lf 23257500 32650162)) (.spT (.spC (.spT (.lf 10467932 14596438) (.lf 13008692 18204317)) (.spT (.lf 10467932 14621796) (.lf 13008692 18178860))) (.lf 23234788 32589918))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10442469 14579593) (.lf 12977049 18128005)) (.spT (.lf 10432241 14557648) (.lf 12964339 18102585))) (.lf 23200972 32518090)) (.spT (.spC (.spT (.lf 10366399 14473642) (.lf 12945357 18063956)) (.spT (.lf 10346073 14442608) (.lf 12919974 18025882))) (.lf 23167003 32445663))) (.spC (.spT (.spC (.spT (.lf 10330947 14380468) (.lf 12901085 18008898)) (.spT (.lf 10310651 14387200) (.lf 12875739 17958206))) (.lf 23274188 32382252)) (.spT (.spC (.spT (.lf 10265500 14318113) (.lf 12882197 17941231)) (.spT (.lf 10245332 14287268) (.lf 12856888 17903267))) (.lf 23240112 32318849)))) (.spC (.spC (.spT (.spC (.spT (.lf 10233694 14260711) (.lf 12842283 17872603)) (.spT (.lf 10213765 14230231) (.lf 12817274 17835089))) (.lf 23217439 32390922)) (.spT (.spC (.spT (.spC (.lf 10198818 14211500) (.lf 10198818 14181621)) (.lf 12798517 17811083)) (.spT (.spC (.spT (.lf 8879793 12335897) (.lf 10193843 14167603)) (.spT (.lf 8866792 12318679) (.lf 10178918 14147703))) (.lf 12786030 17773624))) (.lf 23183462 32336285))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8862450 12307988) (.lf 10173933 14136116)) (.spT (.lf 8858120 12293970) (.lf 10168963 14121206))) (.lf 12773526 17743581)) (.spT (.spC (.spT (.lf 8849461 12277883) (.lf 10159023 14103332)) (.spT (.lf 8832177 12261607) (.lf 10139181 14083491))) (.lf 12748578 17718633))) (.lf 23160789 32276373)) (.spT (.spC (.spT (.spC (.spT (.lf 8827579 12244470) (.lf 10133902 14065405)) (.spT (.lf 8818983 12270989) (.lf 10124034 14050604))) (.lf 12742368 17689104)) (.spT (.spC (.spT (.lf 8810320 12227595) (.lf 10114090 14044970)) (.spT (.lf 8797452 12245079) (.lf 10099318 14020350))) (.lf 12717456 17651736))) (.lf 23126878 32213073)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p0 c4_B6_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p2 c4_B6_sub_40_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p4 c4_B6_sub_40_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p6 c4_B6_sub_40_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p8 c4_B6_sub_40_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p10 c4_B6_sub_40_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p12 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p13 c4_B6_sub_40_p14)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p15 c4_B6_sub_40_p16) c4_B6_sub_40_p17) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B6_sub_40_p18 c4_B6_sub_40_p19) c4_B6_sub_40_p20)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11690802 16714276) (.lf 14117195 20188429)) (.spT (.lf 11668035 16666057) (.lf 14089703 20133445))) (.lf 18965500 27124831)) (.spT (.spC (.spT (.lf 11617803 16593934) (.lf 14062211 20082022)) (.spT (.lf 11595156 16552763) (.lf 14034799 20034051))) (.lf 18910045 27032407))) (.spC (.spT (.spC (.spT (.lf 11566881 16503146) (.lf 14000574 19975945)) (.spT (.lf 11522624 16433054) (.lf 13980056 19928068))) (.lf 18873147 26940127)) (.spT (.spC (.spT (.lf 11488899 16394247) (.lf 13939139 19879031)) (.spT (.lf 11477658 16343100) (.lf 13925500 19824475))) (.lf 18817909 26829650)))) (.spC (.spC (.spT (.spC (.spT (.lf 11450883 16294574) (.lf 13893014 19767828)) (.spT (.lf 11422981 16208277) (.lf 13859162 19727205))) (.lf 18781369 26756677)) (.spT (.spC (.spT (.lf 11346682 16165355) (.lf 13832146 19677423)) (.spT (.lf 11324521 16124937) (.lf 13805130 19630145))) (.lf 18735605 26655997))) (.spC (.spT (.spC (.spT (.lf 11307956 16082817) (.lf 13784937 19582899)) (.spT (.lf 11285849 16035760) (.lf 13757987 19528999))) (.lf 18689913 26564666)) (.spT (.spC (.spT (.lf 11259100 15978944) (.lf 13725379 19490711)) (.spT (.lf 11210397 15932280) (.lf 13698624 19437201))) (.lf 18653445 26491730))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11193999 15872712) (.lf 13678586 19399223)) (.spT (.lf 11145493 15826213) (.lf 13651896 19345843))) (.lf 18607988 26409870)) (.spT (.spC (.spT (.lf 11123746 15788682) (.lf 13625258 19301444)) (.spT (.lf 11101999 15755593) (.lf 13598620 19261488))) (.lf 18571680 26319100))) (.spC (.spT (.spC (.spT (.lf 11091189 15701752) (.lf 13585379 19204233)) (.spT (.lf 11058631 15619243) (.lf 13545501 19164354))) (.lf 18535442 26246660)) (.spT (.spC (.spT (.lf 11047885 15581666) (.lf 13532337 19123332)) (.spT (.lf 11026222 15548809) (.lf 13505803 19083531))) (.lf 18499275 26165285)))) (.spC (.spC (.spT (.spC (.spT (.lf 11004692 15510548) (.lf 13479431 19038368)) (.spT (.lf 10983071 15477755) (.lf 13452949 18998644))) (.lf 18463152 26093052)) (.spT (.spC (.spT (.lf 10930902 15411386) (.lf 13421155 18950167)) (.spT (.lf 10894060 15375591) (.lf 13408074 18910924))) (.lf 18436120 26020966))) (.spC (.spT (.spC (.spT (.lf 10871321 15323613) (.lf 13380087 18877698)) (.spT (.lf 10850334 15291729) (.lf 13354257 18838953))) (.lf 18400147 25949020)) (.spT (.spC (.spT (.lf 10824027 15233568) (.lf 13353980 18806801)) (.spT (.lf 10803131 15214938) (.lf 13328200 18755241))) (.lf 18364244 25877214)))))) = true) ∧
    (evalC4Tree fn4_B6_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10757115 15131585) (.lf 13303486 18717290)) (.spT (.lf 10736309 15099922) (.lf 13277754 18678692))) (.lf 18330192 25800325)) (.spT (.spC (.spT (.lf 10716345 15060295) (.lf 13253064 18632410)) (.spT (.lf 10705838 15037810) (.lf 13240071 18606423))) (.lf 18312309 25746676))) (.spC (.spT (.spC (.spT (.lf 10684170 15000255) (.lf 13213273 18561645)) (.spT (.lf 10663424 14968685) (.lf 13187616 18523159))) (.lf 18276595 25675283)) (.spT (.spC (.spT (.lf 10652970 14936520) (.lf 13174688 18487510)) (.spT (.lf 10591204 14862951) (.lf 13161884 18461903))) (.lf 18240933 25612875)))) (.spC (.spC (.spT (.spC (.spT (.lf 10565462 14823967) (.lf 13129894 18414172)) (.spT (.lf 10555174 14789108) (.lf 13117110 18375818))) (.lf 23337093 32728041)) (.spT (.spC (.spT (.lf 10539720 14760943) (.lf 13097904 18342401)) (.spT (.lf 10519175 14729626) (.lf 13072372 18304103))) (.lf 23231879 32655294))) (.spC (.spT (.spC (.spT (.lf 10508922 14703326) (.lf 13059631 18274319)) (.spT (.lf 10488417 14672070) (.lf 13034149 18236096))) (.lf 23257500 32650162)) (.spT (.spC (.spT (.lf 10467932 14596438) (.lf 13008692 18204317)) (.spT (.lf 10467932 14621796) (.lf 13008692 18178860))) (.lf 23234788 32589918))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10442469 14579593) (.lf 12977049 18128005)) (.spT (.lf 10432241 14557648) (.lf 12964339 18102585))) (.lf 23200972 32518090)) (.spT (.spC (.spT (.lf 10366399 14473642) (.lf 12945357 18063956)) (.spT (.lf 10346073 14442608) (.lf 12919974 18025882))) (.lf 23167003 32445663))) (.spC (.spT (.spC (.spT (.lf 10330947 14380468) (.lf 12901085 18008898)) (.spT (.lf 10310651 14387200) (.lf 12875739 17958206))) (.lf 23274188 32382252)) (.spT (.spC (.spT (.lf 10265500 14318113) (.lf 12882197 17941231)) (.spT (.lf 10245332 14287268) (.lf 12856888 17903267))) (.lf 23240112 32318849)))) (.spC (.spC (.spT (.spC (.spT (.lf 10233694 14260711) (.lf 12842283 17872603)) (.spT (.lf 10213765 14230231) (.lf 12817274 17835089))) (.lf 23217439 32390922)) (.spT (.spC (.spT (.spC (.lf 10198818 14211500) (.lf 10198818 14181621)) (.lf 12798517 17811083)) (.spT (.spC (.spT (.lf 8879793 12335897) (.lf 10193843 14167603)) (.spT (.lf 8866792 12318679) (.lf 10178918 14147703))) (.lf 12786030 17773624))) (.lf 23183462 32336285))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8862450 12307988) (.lf 10173933 14136116)) (.spT (.lf 8858120 12293970) (.lf 10168963 14121206))) (.lf 12773526 17743581)) (.spT (.spC (.spT (.lf 8849461 12277883) (.lf 10159023 14103332)) (.spT (.lf 8832177 12261607) (.lf 10139181 14083491))) (.lf 12748578 17718633))) (.lf 23160789 32276373)) (.spT (.spC (.spT (.spC (.spT (.lf 8827579 12244470) (.lf 10133902 14065405)) (.spT (.lf 8818983 12270989) (.lf 10124034 14050604))) (.lf 12742368 17689104)) (.spT (.spC (.spT (.lf 8810320 12227595) (.lf 10114090 14044970)) (.spT (.lf 8797452 12245079) (.lf 10099318 14020350))) (.lf 12717456 17651736))) (.lf 23126878 32213073)))))) = true) :=
  ⟨c4_B6_sub_39, c4_B6_sub_40⟩
