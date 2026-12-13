-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:51:31.623578+00:00
-- url     : https://prove2.me/submissions/ee21987a-1836-491b-ac90-06c3891f8216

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_51_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13453685 17938764) (.lf 15945108 21302186)) (.spT (.lf 13414270 17909690) (.lf 15898394 21263257))) (.lf 25707420 34341958)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13368132 17866762) (.lf 15843712 21208795)) (.spT (.lf 13289918 17762717) (.lf 15751013 21085197))) (.lf 25506580 34108069)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13251616 17729188) (.lf 15705619 21042092)) (.spT (.lf 13186657 17653042) (.lf 15628631 20949706))) (.lf 25420603 34067260)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13118503 17589846) (.lf 15583930 20907519)) (.spT (.lf 13041487 17487336) (.lf 15492439 20785531))) (.lf 25253945 33904811)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13003836 17459100) (.lf 15447713 20747774)) (.spT (.lf 12934398 17364178) (.lf 15365225 20635290))) (.lf 25094841 33723945)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12890112 17311425) (.lf 15312616 20571338)) (.spT (.lf 12869796 17249692) (.lf 15253092 20496932))) (.lf 24978098 33554837)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12772732 17159083) (.lf 15208462 20426526)) (.spT (.lf 12735421 17087180) (.lf 15164036 20345079))) (.lf 24856512 33346826)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12704040 17023690) (.lf 15126671 20273560)) (.spT (.lf 12654024 16962042) (.lf 15067117 20199118))) (.lf 24735497 33159367)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p8 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12638736 16903049) (.lf 15048914 20136214)) (.spT (.lf 12589462 16842316) (.lf 14990244 20062876))) (.lf 24619722 32977433)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p9 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12552627 16782484) (.lf 14946384 19993621)) (.spT (.lf 12515852 16718911) (.lf 14902596 19920641))) (.lf 24499743 32849305)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p10 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12491478 16659373) (.lf 14873573 19854867)) (.spT (.lf 12454846 16596048) (.lf 14829956 19782172))) (.lf 24404226 32689509)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p11 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12389631 16512754) (.lf 14786692 19718463)) (.spT (.lf 12369906 16481727) (.lf 14728819 19646121))) (.lf 24285413 32505087)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p12 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12288250 16388993) (.lf 14699962 19575899)) (.spT (.lf 12264155 16337595) (.lf 14671139 19518252))) (.lf 24190308 32326860)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p13 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12220950 16256753) (.lf 14619454 19454758)) (.spT (.lf 12197220 16206188) (.lf 14591067 19397984))) (.lf 24148121 32143877)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p14 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12161567 16150722) (.lf 14548416 19333188)) (.spT (.lf 12126110 16089308) (.lf 14506001 19262496))) (.lf 24054136 31987058)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_51_p15 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12102381 16038023) (.lf 14477614 19205001)) (.spT (.lf 12067062 15983890) (.lf 14435364 19141626))) (.lf 23960357 31830663)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_51 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13453685 17938764) (.lf 15945108 21302186)) (.spT (.lf 13414270 17909690) (.lf 15898394 21263257))) (.lf 25707420 34341958)) (.spT (.spC (.spT (.lf 13368132 17866762) (.lf 15843712 21208795)) (.spT (.lf 13289918 17762717) (.lf 15751013 21085197))) (.lf 25506580 34108069))) (.spC (.spT (.spC (.spT (.lf 13251616 17729188) (.lf 15705619 21042092)) (.spT (.lf 13186657 17653042) (.lf 15628631 20949706))) (.lf 25420603 34067260)) (.spT (.spC (.spT (.lf 13118503 17589846) (.lf 15583930 20907519)) (.spT (.lf 13041487 17487336) (.lf 15492439 20785531))) (.lf 25253945 33904811)))) (.spC (.spC (.spT (.spC (.spT (.lf 13003836 17459100) (.lf 15447713 20747774)) (.spT (.lf 12934398 17364178) (.lf 15365225 20635290))) (.lf 25094841 33723945)) (.spT (.spC (.spT (.lf 12890112 17311425) (.lf 15312616 20571338)) (.spT (.lf 12869796 17249692) (.lf 15253092 20496932))) (.lf 24978098 33554837))) (.spC (.spT (.spC (.spT (.lf 12772732 17159083) (.lf 15208462 20426526)) (.spT (.lf 12735421 17087180) (.lf 15164036 20345079))) (.lf 24856512 33346826)) (.spT (.spC (.spT (.lf 12704040 17023690) (.lf 15126671 20273560)) (.spT (.lf 12654024 16962042) (.lf 15067117 20199118))) (.lf 24735497 33159367))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12638736 16903049) (.lf 15048914 20136214)) (.spT (.lf 12589462 16842316) (.lf 14990244 20062876))) (.lf 24619722 32977433)) (.spT (.spC (.spT (.lf 12552627 16782484) (.lf 14946384 19993621)) (.spT (.lf 12515852 16718911) (.lf 14902596 19920641))) (.lf 24499743 32849305))) (.spC (.spT (.spC (.spT (.lf 12491478 16659373) (.lf 14873573 19854867)) (.spT (.lf 12454846 16596048) (.lf 14829956 19782172))) (.lf 24404226 32689509)) (.spT (.spC (.spT (.lf 12389631 16512754) (.lf 14786692 19718463)) (.spT (.lf 12369906 16481727) (.lf 14728819 19646121))) (.lf 24285413 32505087)))) (.spC (.spC (.spT (.spC (.spT (.lf 12288250 16388993) (.lf 14699962 19575899)) (.spT (.lf 12264155 16337595) (.lf 14671139 19518252))) (.lf 24190308 32326860)) (.spT (.spC (.spT (.lf 12220950 16256753) (.lf 14619454 19454758)) (.spT (.lf 12197220 16206188) (.lf 14591067 19397984))) (.lf 24148121 32143877))) (.spC (.spT (.spC (.spT (.lf 12161567 16150722) (.lf 14548416 19333188)) (.spT (.lf 12126110 16089308) (.lf 14506001 19262496))) (.lf 24054136 31987058)) (.spT (.spC (.spT (.lf 12102381 16038023) (.lf 14477614 19205001)) (.spT (.lf 12067062 15983890) (.lf 14435364 19141626))) (.lf 23960357 31830663)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p0 c4_B5_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p2 c4_B5_sub_51_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p4 c4_B5_sub_51_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p6 c4_B5_sub_51_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p8 c4_B5_sub_51_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p10 c4_B5_sub_51_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p12 c4_B5_sub_51_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B5_sub_51_p14 c4_B5_sub_51_p15))))

private theorem c4_B5_sub_52_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12044582 15932676) (.lf 14408472 19084529)) (.spT (.lf 12009398 15885764) (.lf 14366383 19028410))) (.lf 23943971 31743968)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11974260 15830973) (.lf 14324348 18964424)) (.spT (.lf 11939213 15784244) (.lf 14282424 18908525))) (.lf 23850622 31588484)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11915940 15726652) (.lf 14254582 18844842)) (.spT (.lf 11892666 15677060) (.lf 14226741 18789160))) (.lf 23757637 31433605)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11869484 15633614) (.lf 14199009 18739647)) (.spT (.lf 11834710 15587248) (.lf 14157410 18684182))) (.lf 23665014 31353284)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11701270 15428996) (.lf 14129836 18630287)) (.spT (.lf 11666956 15383135) (.lf 14088400 18575038))) (.lf 23572747 31217765)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11640326 15334858) (.lf 14056243 18519476)) (.spT (.lf 11617636 15286266) (.lf 14028843 18464675))) (.lf 23503821 31070579)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11590470 15235360) (.lf 13996039 18406338)) (.spT (.lf 11567986 15200786) (.lf 13968889 18365612))) (.lf 23558559 30936112)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11545371 15156407) (.lf 13941580 18315046)) (.spT (.lf 11511743 15104697) (.lf 13900973 18254136))) (.lf 23489674 30808183)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p8 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11478723 15046461) (.lf 13861099 18186867)) (.spT (.lf 11467556 15022549) (.lf 13847615 18159900))) (.lf 23399511 30659017)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p9 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11439532 14972651) (.lf 13813775 18102335)) (.spT (.lf 11411726 14933250) (.lf 13780198 18055326))) (.lf 23308285 30525861)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p10 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11389514 14882770) (.lf 13753375 17998769)) (.spT (.lf 11367333 14848663) (.lf 13726591 17958594))) (.lf 23240264 30399432)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p11 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11339592 14806399) (.lf 13693092 17908740)) (.spT (.lf 11311948 14760552) (.lf 13659711 17855330))) (.lf 23172244 30273108)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p12 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11295366 14726985) (.lf 13639687 17817227)) (.spT (.lf 11273315 14686421) (.lf 13613060 17770630))) (.lf 23104398 30165363)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p13 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11245838 14643938) (.lf 13579880 17720629)) (.spT (.lf 11223873 14616793) (.lf 13553357 17687475))) (.lf 23014322 30033887)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p14 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11202005 14560296) (.lf 13526949 17624996)) (.spT (.lf 11180105 14526619) (.lf 13500504 17585327))) (.lf 22947029 29908860)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_52_p15 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11158301 14488091) (.lf 13474174 17540833)) (.spT (.lf 11083934 14401982) (.lf 13447806 17501281))) (.lf 22879867 29801930)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_52 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12044582 15932676) (.lf 14408472 19084529)) (.spT (.lf 12009398 15885764) (.lf 14366383 19028410))) (.lf 23943971 31743968)) (.spT (.spC (.spT (.lf 11974260 15830973) (.lf 14324348 18964424)) (.spT (.lf 11939213 15784244) (.lf 14282424 18908525))) (.lf 23850622 31588484))) (.spC (.spT (.spC (.spT (.lf 11915940 15726652) (.lf 14254582 18844842)) (.spT (.lf 11892666 15677060) (.lf 14226741 18789160))) (.lf 23757637 31433605)) (.spT (.spC (.spT (.lf 11869484 15633614) (.lf 14199009 18739647)) (.spT (.lf 11834710 15587248) (.lf 14157410 18684182))) (.lf 23665014 31353284)))) (.spC (.spC (.spT (.spC (.spT (.lf 11701270 15428996) (.lf 14129836 18630287)) (.spT (.lf 11666956 15383135) (.lf 14088400 18575038))) (.lf 23572747 31217765)) (.spT (.spC (.spT (.lf 11640326 15334858) (.lf 14056243 18519476)) (.spT (.lf 11617636 15286266) (.lf 14028843 18464675))) (.lf 23503821 31070579))) (.spC (.spT (.spC (.spT (.lf 11590470 15235360) (.lf 13996039 18406338)) (.spT (.lf 11567986 15200786) (.lf 13968889 18365612))) (.lf 23558559 30936112)) (.spT (.spC (.spT (.lf 11545371 15156407) (.lf 13941580 18315046)) (.spT (.lf 11511743 15104697) (.lf 13900973 18254136))) (.lf 23489674 30808183))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11478723 15046461) (.lf 13861099 18186867)) (.spT (.lf 11467556 15022549) (.lf 13847615 18159900))) (.lf 23399511 30659017)) (.spT (.spC (.spT (.lf 11439532 14972651) (.lf 13813775 18102335)) (.spT (.lf 11411726 14933250) (.lf 13780198 18055326))) (.lf 23308285 30525861))) (.spC (.spT (.spC (.spT (.lf 11389514 14882770) (.lf 13753375 17998769)) (.spT (.lf 11367333 14848663) (.lf 13726591 17958594))) (.lf 23240264 30399432)) (.spT (.spC (.spT (.lf 11339592 14806399) (.lf 13693092 17908740)) (.spT (.lf 11311948 14760552) (.lf 13659711 17855330))) (.lf 23172244 30273108)))) (.spC (.spC (.spT (.spC (.spT (.lf 11295366 14726985) (.lf 13639687 17817227)) (.spT (.lf 11273315 14686421) (.lf 13613060 17770630))) (.lf 23104398 30165363)) (.spT (.spC (.spT (.lf 11245838 14643938) (.lf 13579880 17720629)) (.spT (.lf 11223873 14616793) (.lf 13553357 17687475))) (.lf 23014322 30033887))) (.spC (.spT (.spC (.spT (.lf 11202005 14560296) (.lf 13526949 17624996)) (.spT (.lf 11180105 14526619) (.lf 13500504 17585327))) (.lf 22947029 29908860)) (.spT (.spC (.spT (.lf 11158301 14488091) (.lf 13474174 17540833)) (.spT (.lf 11083934 14401982) (.lf 13447806 17501281))) (.lf 22879867 29801930)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p0 c4_B5_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p2 c4_B5_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p4 c4_B5_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p6 c4_B5_sub_52_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p8 c4_B5_sub_52_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p10 c4_B5_sub_52_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p12 c4_B5_sub_52_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B5_sub_52_p14 c4_B5_sub_52_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13453685 17938764) (.lf 15945108 21302186)) (.spT (.lf 13414270 17909690) (.lf 15898394 21263257))) (.lf 25707420 34341958)) (.spT (.spC (.spT (.lf 13368132 17866762) (.lf 15843712 21208795)) (.spT (.lf 13289918 17762717) (.lf 15751013 21085197))) (.lf 25506580 34108069))) (.spC (.spT (.spC (.spT (.lf 13251616 17729188) (.lf 15705619 21042092)) (.spT (.lf 13186657 17653042) (.lf 15628631 20949706))) (.lf 25420603 34067260)) (.spT (.spC (.spT (.lf 13118503 17589846) (.lf 15583930 20907519)) (.spT (.lf 13041487 17487336) (.lf 15492439 20785531))) (.lf 25253945 33904811)))) (.spC (.spC (.spT (.spC (.spT (.lf 13003836 17459100) (.lf 15447713 20747774)) (.spT (.lf 12934398 17364178) (.lf 15365225 20635290))) (.lf 25094841 33723945)) (.spT (.spC (.spT (.lf 12890112 17311425) (.lf 15312616 20571338)) (.spT (.lf 12869796 17249692) (.lf 15253092 20496932))) (.lf 24978098 33554837))) (.spC (.spT (.spC (.spT (.lf 12772732 17159083) (.lf 15208462 20426526)) (.spT (.lf 12735421 17087180) (.lf 15164036 20345079))) (.lf 24856512 33346826)) (.spT (.spC (.spT (.lf 12704040 17023690) (.lf 15126671 20273560)) (.spT (.lf 12654024 16962042) (.lf 15067117 20199118))) (.lf 24735497 33159367))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12638736 16903049) (.lf 15048914 20136214)) (.spT (.lf 12589462 16842316) (.lf 14990244 20062876))) (.lf 24619722 32977433)) (.spT (.spC (.spT (.lf 12552627 16782484) (.lf 14946384 19993621)) (.spT (.lf 12515852 16718911) (.lf 14902596 19920641))) (.lf 24499743 32849305))) (.spC (.spT (.spC (.spT (.lf 12491478 16659373) (.lf 14873573 19854867)) (.spT (.lf 12454846 16596048) (.lf 14829956 19782172))) (.lf 24404226 32689509)) (.spT (.spC (.spT (.lf 12389631 16512754) (.lf 14786692 19718463)) (.spT (.lf 12369906 16481727) (.lf 14728819 19646121))) (.lf 24285413 32505087)))) (.spC (.spC (.spT (.spC (.spT (.lf 12288250 16388993) (.lf 14699962 19575899)) (.spT (.lf 12264155 16337595) (.lf 14671139 19518252))) (.lf 24190308 32326860)) (.spT (.spC (.spT (.lf 12220950 16256753) (.lf 14619454 19454758)) (.spT (.lf 12197220 16206188) (.lf 14591067 19397984))) (.lf 24148121 32143877))) (.spC (.spT (.spC (.spT (.lf 12161567 16150722) (.lf 14548416 19333188)) (.spT (.lf 12126110 16089308) (.lf 14506001 19262496))) (.lf 24054136 31987058)) (.spT (.spC (.spT (.lf 12102381 16038023) (.lf 14477614 19205001)) (.spT (.lf 12067062 15983890) (.lf 14435364 19141626))) (.lf 23960357 31830663)))))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12044582 15932676) (.lf 14408472 19084529)) (.spT (.lf 12009398 15885764) (.lf 14366383 19028410))) (.lf 23943971 31743968)) (.spT (.spC (.spT (.lf 11974260 15830973) (.lf 14324348 18964424)) (.spT (.lf 11939213 15784244) (.lf 14282424 18908525))) (.lf 23850622 31588484))) (.spC (.spT (.spC (.spT (.lf 11915940 15726652) (.lf 14254582 18844842)) (.spT (.lf 11892666 15677060) (.lf 14226741 18789160))) (.lf 23757637 31433605)) (.spT (.spC (.spT (.lf 11869484 15633614) (.lf 14199009 18739647)) (.spT (.lf 11834710 15587248) (.lf 14157410 18684182))) (.lf 23665014 31353284)))) (.spC (.spC (.spT (.spC (.spT (.lf 11701270 15428996) (.lf 14129836 18630287)) (.spT (.lf 11666956 15383135) (.lf 14088400 18575038))) (.lf 23572747 31217765)) (.spT (.spC (.spT (.lf 11640326 15334858) (.lf 14056243 18519476)) (.spT (.lf 11617636 15286266) (.lf 14028843 18464675))) (.lf 23503821 31070579))) (.spC (.spT (.spC (.spT (.lf 11590470 15235360) (.lf 13996039 18406338)) (.spT (.lf 11567986 15200786) (.lf 13968889 18365612))) (.lf 23558559 30936112)) (.spT (.spC (.spT (.lf 11545371 15156407) (.lf 13941580 18315046)) (.spT (.lf 11511743 15104697) (.lf 13900973 18254136))) (.lf 23489674 30808183))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11478723 15046461) (.lf 13861099 18186867)) (.spT (.lf 11467556 15022549) (.lf 13847615 18159900))) (.lf 23399511 30659017)) (.spT (.spC (.spT (.lf 11439532 14972651) (.lf 13813775 18102335)) (.spT (.lf 11411726 14933250) (.lf 13780198 18055326))) (.lf 23308285 30525861))) (.spC (.spT (.spC (.spT (.lf 11389514 14882770) (.lf 13753375 17998769)) (.spT (.lf 11367333 14848663) (.lf 13726591 17958594))) (.lf 23240264 30399432)) (.spT (.spC (.spT (.lf 11339592 14806399) (.lf 13693092 17908740)) (.spT (.lf 11311948 14760552) (.lf 13659711 17855330))) (.lf 23172244 30273108)))) (.spC (.spC (.spT (.spC (.spT (.lf 11295366 14726985) (.lf 13639687 17817227)) (.spT (.lf 11273315 14686421) (.lf 13613060 17770630))) (.lf 23104398 30165363)) (.spT (.spC (.spT (.lf 11245838 14643938) (.lf 13579880 17720629)) (.spT (.lf 11223873 14616793) (.lf 13553357 17687475))) (.lf 23014322 30033887))) (.spC (.spT (.spC (.spT (.lf 11202005 14560296) (.lf 13526949 17624996)) (.spT (.lf 11180105 14526619) (.lf 13500504 17585327))) (.lf 22947029 29908860)) (.spT (.spC (.spT (.lf 11158301 14488091) (.lf 13474174 17540833)) (.spT (.lf 11083934 14401982) (.lf 13447806 17501281))) (.lf 22879867 29801930)))))) = true) :=
  ⟨c4_B5_sub_51, c4_B5_sub_52⟩
