-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:25:38.963707+00:00
-- url     : https://prove2.me/submissions/641d37ab-67d5-47eb-88f2-f927b7a3438c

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

private theorem c4_B6_sub_50_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13143314 18677706) (.lf 15577261 22146081)) (.spT (.lf 13091973 18569795) (.lf 15516412 22085232))) (.lf 20345810 28950577)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13015561 18463266) (.lf 15425850 21958185)) (.spT (.lf 12999052 18475294) (.lf 15335287 21829888))) (.lf 20187477 28762557)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12901756 18330281) (.lf 15290970 21794641)) (.spT (.lf 12838697 18250056) (.lf 15216234 21697484))) (.lf 19991402 28488082)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12788693 18177036) (.lf 15156970 21611037)) (.spT (.lf 12751079 18171870) (.lf 15112390 21536738))) (.lf 19874493 28332203)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12709167 18090303) (.lf 15062716 21444111)) (.spT (.lf 12672114 18019571) (.lf 15018801 21363601))) (.lf 19779992 28141016)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p5 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12635001 17940005) (.lf 14974816 21274242)) (.spT (.lf 12539803 17818576) (.lf 14931115 21201407))) (.lf 19683692 27967676)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p6 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12502922 17746508) (.lf 14887200 21119389)) (.spT (.lf 12466399 17676633) (.lf 14843713 21039662))) (.lf 19587579 27794636)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p7 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12429936 17615182) (.lf 14800296 20968374)) (.spT (.lf 12393591 17545648) (.lf 14757020 20889035))) (.lf 19492216 27603910)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p8 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12357360 17475218) (.lf 14713880 20808831)) (.spT (.lf 12321192 17413200) (.lf 14670815 20737056))) (.lf 24095098 34101418)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p9 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12285165 17354976) (.lf 14627918 20669114)) (.spT (.lf 12255143 17284430) (.lf 14592170 20590469))) (.lf 24001160 33924176)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p10 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12225377 17219809) (.lf 14556728 20517817)) (.spT (.lf 12189526 17158333) (.lf 14514040 20446670))) (.lf 23884353 33722601)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p11 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12105745 17037557) (.lf 14481638 20375122)) (.spT (.lf 12070382 17040256) (.lf 14439336 20311668))) (.lf 23866052 33621725)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p12 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12034947 16906953) (.lf 14396946 20224999)) (.spT (.lf 12005622 16915010) (.lf 14361866 20168871))) (.lf 23749602 33421000)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p13 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11976343 16858377) (.lf 14326840 20104302)) (.spT (.lf 11941290 16797991) (.lf 14284908 20034415))) (.lf 23582851 33181685)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p14 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11914153 16634145) (.lf 14252445 19974562)) (.spT (.lf 11885207 16684083) (.lf 14217818 19905308))) (.lf 23638651 33155880)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_50_p15 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11856171 16516938) (.lf 14183083 19841098)) (.spT (.lf 11833104 16461320) (.lf 14155489 19779013))) (.lf 23546493 32991722)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_50 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13143314 18677706) (.lf 15577261 22146081)) (.spT (.lf 13091973 18569795) (.lf 15516412 22085232))) (.lf 20345810 28950577)) (.spT (.spC (.spT (.lf 13015561 18463266) (.lf 15425850 21958185)) (.spT (.lf 12999052 18475294) (.lf 15335287 21829888))) (.lf 20187477 28762557))) (.spC (.spT (.spC (.spT (.lf 12901756 18330281) (.lf 15290970 21794641)) (.spT (.lf 12838697 18250056) (.lf 15216234 21697484))) (.lf 19991402 28488082)) (.spT (.spC (.spT (.lf 12788693 18177036) (.lf 15156970 21611037)) (.spT (.lf 12751079 18171870) (.lf 15112390 21536738))) (.lf 19874493 28332203)))) (.spC (.spC (.spT (.spC (.spT (.lf 12709167 18090303) (.lf 15062716 21444111)) (.spT (.lf 12672114 18019571) (.lf 15018801 21363601))) (.lf 19779992 28141016)) (.spT (.spC (.spT (.lf 12635001 17940005) (.lf 14974816 21274242)) (.spT (.lf 12539803 17818576) (.lf 14931115 21201407))) (.lf 19683692 27967676))) (.spC (.spT (.spC (.spT (.lf 12502922 17746508) (.lf 14887200 21119389)) (.spT (.lf 12466399 17676633) (.lf 14843713 21039662))) (.lf 19587579 27794636)) (.spT (.spC (.spT (.lf 12429936 17615182) (.lf 14800296 20968374)) (.spT (.lf 12393591 17545648) (.lf 14757020 20889035))) (.lf 19492216 27603910))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12357360 17475218) (.lf 14713880 20808831)) (.spT (.lf 12321192 17413200) (.lf 14670815 20737056))) (.lf 24095098 34101418)) (.spT (.spC (.spT (.lf 12285165 17354976) (.lf 14627918 20669114)) (.spT (.lf 12255143 17284430) (.lf 14592170 20590469))) (.lf 24001160 33924176))) (.spC (.spT (.spC (.spT (.lf 12225377 17219809) (.lf 14556728 20517817)) (.spT (.lf 12189526 17158333) (.lf 14514040 20446670))) (.lf 23884353 33722601)) (.spT (.spC (.spT (.lf 12105745 17037557) (.lf 14481638 20375122)) (.spT (.lf 12070382 17040256) (.lf 14439336 20311668))) (.lf 23866052 33621725)))) (.spC (.spC (.spT (.spC (.spT (.lf 12034947 16906953) (.lf 14396946 20224999)) (.spT (.lf 12005622 16915010) (.lf 14361866 20168871))) (.lf 23749602 33421000)) (.spT (.spC (.spT (.lf 11976343 16858377) (.lf 14326840 20104302)) (.spT (.lf 11941290 16797991) (.lf 14284908 20034415))) (.lf 23582851 33181685))) (.spC (.spT (.spC (.spT (.lf 11914153 16634145) (.lf 14252445 19974562)) (.spT (.lf 11885207 16684083) (.lf 14217818 19905308))) (.lf 23638651 33155880)) (.spT (.spC (.spT (.lf 11856171 16516938) (.lf 14183083 19841098)) (.spT (.lf 11833104 16461320) (.lf 14155489 19779013))) (.lf 23546493 32991722)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p0 c4_B6_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p2 c4_B6_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p4 c4_B6_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p6 c4_B6_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p8 c4_B6_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p10 c4_B6_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p12 c4_B6_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B6_sub_50_p14 c4_B6_sub_50_p15))))

private theorem c4_B6_sub_51_p0 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11800411 16406579) (.lf 14116380 19715106)) (.spT (.lf 11765941 16347517) (.lf 14075144 19646379))) (.lf 23458574 32809755)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p1 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11737238 16301044) (.lf 14040808 19591858)) (.spT (.lf 11708624 16247454) (.lf 14006579 19530246))) (.lf 23367117 32655994)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p2 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11680078 16189872) (.lf 13972429 19464660)) (.spT (.lf 11657276 16141712) (.lf 13945153 19410107))) (.lf 23276017 32484682)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p3 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11623190 16091815) (.lf 13904377 19350653)) (.spT (.lf 11546259 16043819) (.lf 13877194 19296286))) (.lf 23196615 32344382)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p4 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11518312 15992756) (.lf 13843605 19237351)) (.spT (.lf 11495771 15931378) (.lf 13816514 19169623))) (.lf 23117827 32186946)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p5 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11473450 15890957) (.lf 13789687 19122915)) (.spT (.lf 11439771 15832980) (.lf 13749208 19055450))) (.lf 23027787 32035566)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p6 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11417417 15786246) (.lf 13722341 19002420)) (.spT (.lf 11368281 15711990) (.lf 13695434 18948607))) (.lf 22960257 31890658)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p7 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11311418 15642882) (.lf 13659071 18897582)) (.spT (.lf 11289454 15622783) (.lf 13632549 18844537))) (.lf 23013685 31749114)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p8 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11267681 15572650) (.lf 13606257 18788191)) (.spT (.lf 11261328 15529133) (.lf 13566588 18735300))) (.lf 22946979 31615694)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p9 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11212845 15475663) (.lf 13540040 18675556)) (.spT (.lf 11191030 15415981) (.lf 13513697 18636042))) (.lf 22999489 31608193)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p10 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11169130 15360916) (.lf 13487252 18574676)) (.spT (.lf 11136504 15317774) (.lf 13447854 18522145))) (.lf 22790573 31341013)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p11 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11125628 15281610) (.lf 13434721 18482852)) (.spT (.lf 11077752 15235473) (.lf 13408532 18430475))) (.lf 22865076 31339909)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p12 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11031060 15182183) (.lf 13383656 18371258)) (.spT (.lf 11009765 15136666) (.lf 13357819 18319583))) (.lf 22798282 31215081)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p13 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10977572 15058905) (.lf 13318761 18284542)) (.spT (.lf 10966956 15062477) (.lf 13305880 18233019))) (.lf 22731620 31090811)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p14 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10945380 14981751) (.lf 13279703 18197929)) (.spT (.lf 10913624 14926867) (.lf 13241174 18133714))) (.lf 22664959 30966643)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_51_p15 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10892267 14885539) (.lf 13215262 18086110)) (.spT (.lf 10881712 14850224) (.lf 13202457 18047694))) (.lf 22598687 30843099)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_51 :
    evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11800411 16406579) (.lf 14116380 19715106)) (.spT (.lf 11765941 16347517) (.lf 14075144 19646379))) (.lf 23458574 32809755)) (.spT (.spC (.spT (.lf 11737238 16301044) (.lf 14040808 19591858)) (.spT (.lf 11708624 16247454) (.lf 14006579 19530246))) (.lf 23367117 32655994))) (.spC (.spT (.spC (.spT (.lf 11680078 16189872) (.lf 13972429 19464660)) (.spT (.lf 11657276 16141712) (.lf 13945153 19410107))) (.lf 23276017 32484682)) (.spT (.spC (.spT (.lf 11623190 16091815) (.lf 13904377 19350653)) (.spT (.lf 11546259 16043819) (.lf 13877194 19296286))) (.lf 23196615 32344382)))) (.spC (.spC (.spT (.spC (.spT (.lf 11518312 15992756) (.lf 13843605 19237351)) (.spT (.lf 11495771 15931378) (.lf 13816514 19169623))) (.lf 23117827 32186946)) (.spT (.spC (.spT (.lf 11473450 15890957) (.lf 13789687 19122915)) (.spT (.lf 11439771 15832980) (.lf 13749208 19055450))) (.lf 23027787 32035566))) (.spC (.spT (.spC (.spT (.lf 11417417 15786246) (.lf 13722341 19002420)) (.spT (.lf 11368281 15711990) (.lf 13695434 18948607))) (.lf 22960257 31890658)) (.spT (.spC (.spT (.lf 11311418 15642882) (.lf 13659071 18897582)) (.spT (.lf 11289454 15622783) (.lf 13632549 18844537))) (.lf 23013685 31749114))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11267681 15572650) (.lf 13606257 18788191)) (.spT (.lf 11261328 15529133) (.lf 13566588 18735300))) (.lf 22946979 31615694)) (.spT (.spC (.spT (.lf 11212845 15475663) (.lf 13540040 18675556)) (.spT (.lf 11191030 15415981) (.lf 13513697 18636042))) (.lf 22999489 31608193))) (.spC (.spT (.spC (.spT (.lf 11169130 15360916) (.lf 13487252 18574676)) (.spT (.lf 11136504 15317774) (.lf 13447854 18522145))) (.lf 22790573 31341013)) (.spT (.spC (.spT (.lf 11125628 15281610) (.lf 13434721 18482852)) (.spT (.lf 11077752 15235473) (.lf 13408532 18430475))) (.lf 22865076 31339909)))) (.spC (.spC (.spT (.spC (.spT (.lf 11031060 15182183) (.lf 13383656 18371258)) (.spT (.lf 11009765 15136666) (.lf 13357819 18319583))) (.lf 22798282 31215081)) (.spT (.spC (.spT (.lf 10977572 15058905) (.lf 13318761 18284542)) (.spT (.lf 10966956 15062477) (.lf 13305880 18233019))) (.lf 22731620 31090811))) (.spC (.spT (.spC (.spT (.lf 10945380 14981751) (.lf 13279703 18197929)) (.spT (.lf 10913624 14926867) (.lf 13241174 18133714))) (.lf 22664959 30966643)) (.spT (.spC (.spT (.lf 10892267 14885539) (.lf 13215262 18086110)) (.spT (.lf 10881712 14850224) (.lf 13202457 18047694))) (.lf 22598687 30843099)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p0 c4_B6_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p2 c4_B6_sub_51_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p4 c4_B6_sub_51_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p6 c4_B6_sub_51_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p8 c4_B6_sub_51_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p10 c4_B6_sub_51_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p12 c4_B6_sub_51_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B6_sub_51_p14 c4_B6_sub_51_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13143314 18677706) (.lf 15577261 22146081)) (.spT (.lf 13091973 18569795) (.lf 15516412 22085232))) (.lf 20345810 28950577)) (.spT (.spC (.spT (.lf 13015561 18463266) (.lf 15425850 21958185)) (.spT (.lf 12999052 18475294) (.lf 15335287 21829888))) (.lf 20187477 28762557))) (.spC (.spT (.spC (.spT (.lf 12901756 18330281) (.lf 15290970 21794641)) (.spT (.lf 12838697 18250056) (.lf 15216234 21697484))) (.lf 19991402 28488082)) (.spT (.spC (.spT (.lf 12788693 18177036) (.lf 15156970 21611037)) (.spT (.lf 12751079 18171870) (.lf 15112390 21536738))) (.lf 19874493 28332203)))) (.spC (.spC (.spT (.spC (.spT (.lf 12709167 18090303) (.lf 15062716 21444111)) (.spT (.lf 12672114 18019571) (.lf 15018801 21363601))) (.lf 19779992 28141016)) (.spT (.spC (.spT (.lf 12635001 17940005) (.lf 14974816 21274242)) (.spT (.lf 12539803 17818576) (.lf 14931115 21201407))) (.lf 19683692 27967676))) (.spC (.spT (.spC (.spT (.lf 12502922 17746508) (.lf 14887200 21119389)) (.spT (.lf 12466399 17676633) (.lf 14843713 21039662))) (.lf 19587579 27794636)) (.spT (.spC (.spT (.lf 12429936 17615182) (.lf 14800296 20968374)) (.spT (.lf 12393591 17545648) (.lf 14757020 20889035))) (.lf 19492216 27603910))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12357360 17475218) (.lf 14713880 20808831)) (.spT (.lf 12321192 17413200) (.lf 14670815 20737056))) (.lf 24095098 34101418)) (.spT (.spC (.spT (.lf 12285165 17354976) (.lf 14627918 20669114)) (.spT (.lf 12255143 17284430) (.lf 14592170 20590469))) (.lf 24001160 33924176))) (.spC (.spT (.spC (.spT (.lf 12225377 17219809) (.lf 14556728 20517817)) (.spT (.lf 12189526 17158333) (.lf 14514040 20446670))) (.lf 23884353 33722601)) (.spT (.spC (.spT (.lf 12105745 17037557) (.lf 14481638 20375122)) (.spT (.lf 12070382 17040256) (.lf 14439336 20311668))) (.lf 23866052 33621725)))) (.spC (.spC (.spT (.spC (.spT (.lf 12034947 16906953) (.lf 14396946 20224999)) (.spT (.lf 12005622 16915010) (.lf 14361866 20168871))) (.lf 23749602 33421000)) (.spT (.spC (.spT (.lf 11976343 16858377) (.lf 14326840 20104302)) (.spT (.lf 11941290 16797991) (.lf 14284908 20034415))) (.lf 23582851 33181685))) (.spC (.spT (.spC (.spT (.lf 11914153 16634145) (.lf 14252445 19974562)) (.spT (.lf 11885207 16684083) (.lf 14217818 19905308))) (.lf 23638651 33155880)) (.spT (.spC (.spT (.lf 11856171 16516938) (.lf 14183083 19841098)) (.spT (.lf 11833104 16461320) (.lf 14155489 19779013))) (.lf 23546493 32991722)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11800411 16406579) (.lf 14116380 19715106)) (.spT (.lf 11765941 16347517) (.lf 14075144 19646379))) (.lf 23458574 32809755)) (.spT (.spC (.spT (.lf 11737238 16301044) (.lf 14040808 19591858)) (.spT (.lf 11708624 16247454) (.lf 14006579 19530246))) (.lf 23367117 32655994))) (.spC (.spT (.spC (.spT (.lf 11680078 16189872) (.lf 13972429 19464660)) (.spT (.lf 11657276 16141712) (.lf 13945153 19410107))) (.lf 23276017 32484682)) (.spT (.spC (.spT (.lf 11623190 16091815) (.lf 13904377 19350653)) (.spT (.lf 11546259 16043819) (.lf 13877194 19296286))) (.lf 23196615 32344382)))) (.spC (.spC (.spT (.spC (.spT (.lf 11518312 15992756) (.lf 13843605 19237351)) (.spT (.lf 11495771 15931378) (.lf 13816514 19169623))) (.lf 23117827 32186946)) (.spT (.spC (.spT (.lf 11473450 15890957) (.lf 13789687 19122915)) (.spT (.lf 11439771 15832980) (.lf 13749208 19055450))) (.lf 23027787 32035566))) (.spC (.spT (.spC (.spT (.lf 11417417 15786246) (.lf 13722341 19002420)) (.spT (.lf 11368281 15711990) (.lf 13695434 18948607))) (.lf 22960257 31890658)) (.spT (.spC (.spT (.lf 11311418 15642882) (.lf 13659071 18897582)) (.spT (.lf 11289454 15622783) (.lf 13632549 18844537))) (.lf 23013685 31749114))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11267681 15572650) (.lf 13606257 18788191)) (.spT (.lf 11261328 15529133) (.lf 13566588 18735300))) (.lf 22946979 31615694)) (.spT (.spC (.spT (.lf 11212845 15475663) (.lf 13540040 18675556)) (.spT (.lf 11191030 15415981) (.lf 13513697 18636042))) (.lf 22999489 31608193))) (.spC (.spT (.spC (.spT (.lf 11169130 15360916) (.lf 13487252 18574676)) (.spT (.lf 11136504 15317774) (.lf 13447854 18522145))) (.lf 22790573 31341013)) (.spT (.spC (.spT (.lf 11125628 15281610) (.lf 13434721 18482852)) (.spT (.lf 11077752 15235473) (.lf 13408532 18430475))) (.lf 22865076 31339909)))) (.spC (.spC (.spT (.spC (.spT (.lf 11031060 15182183) (.lf 13383656 18371258)) (.spT (.lf 11009765 15136666) (.lf 13357819 18319583))) (.lf 22798282 31215081)) (.spT (.spC (.spT (.lf 10977572 15058905) (.lf 13318761 18284542)) (.spT (.lf 10966956 15062477) (.lf 13305880 18233019))) (.lf 22731620 31090811))) (.spC (.spT (.spC (.spT (.lf 10945380 14981751) (.lf 13279703 18197929)) (.spT (.lf 10913624 14926867) (.lf 13241174 18133714))) (.lf 22664959 30966643)) (.spT (.spC (.spT (.lf 10892267 14885539) (.lf 13215262 18086110)) (.spT (.lf 10881712 14850224) (.lf 13202457 18047694))) (.lf 22598687 30843099)))))) = true) :=
  ⟨c4_B6_sub_50, c4_B6_sub_51⟩
