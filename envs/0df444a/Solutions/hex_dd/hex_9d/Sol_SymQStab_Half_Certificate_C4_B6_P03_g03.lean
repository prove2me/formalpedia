-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B6_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:19:41.591576+00:00
-- url     : https://prove2.me/submissions/59d9b0b0-3205-439c-8881-dbfa8f9549b3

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

private theorem c4_B6_sub_85_p0 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16583430 19744027) (.lf 19297082 22909955)) (.spT (.lf 16583430 19706448) (.lf 19297082 22872375))) (.lf 30015512 35571246)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p1 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16559193 19672829) (.lf 19268879 22834129)) (.spT (.lf 16543053 19638349) (.lf 19250099 22796568))) (.lf 30000856 35508018)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p2 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16534940 19608339) (.lf 19240658 22765009)) (.spT (.lf 16526874 19572336) (.lf 19231272 22727466))) (.lf 29986143 35432683)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p3 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16510751 19540364) (.lf 19212510 22692416)) (.spT (.lf 16502693 19513773) (.lf 19203133 22664287))) (.lf 29956888 35366484)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p4 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16486628 19478734) (.lf 19184440 22626181)) (.spT (.lf 16478574 19452155) (.lf 19175068 22598065))) (.lf 29942346 35303468)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p5 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16462466 19416595) (.lf 19156324 22559429)) (.spT (.lf 16446358 19316798) (.lf 19137580 22531313))) (.lf 29942346 35255461)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p6 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16438335 19355009) (.lf 19128244 22493237)) (.spT (.lf 16430285 19253761) (.lf 19118877 22465135))) (.lf 29927740 35192443)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p7 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16422266 19294522) (.lf 19109546 22429682)) (.spT (.lf 16414220 19258606) (.lf 19100183 22392230))) (.lf 29913134 35141415)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p8 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16404222 19164334) (.lf 19088549 22370614)) (.spT (.lf 16388218 19130216) (.lf 19069926 22333368))) (.lf 29994407 35174424)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p9 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16372214 19104053) (.lf 19051303 22304076)) (.spT (.lf 16372214 19150537) (.lf 19051303 22276142))) (.lf 29994407 35126509)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p10 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16212825 18977609) (.lf 19038914 22249923)) (.spT (.lf 16197054 18953012) (.lf 19020394 22222142))) (.lf 30075543 35075448)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p11 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16197054 18923641) (.lf 19020394 22192771)) (.spT (.lf 16181283 18889784) (.lf 19001874 22155731))) (.lf 30075543 35027557)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p12 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16173405 18862082) (.lf 18992622 22126439)) (.spT (.lf 16165519 18845153) (.lf 18983362 22107918))) (.lf 30075557 34979751)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p13 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16157626 18817339) (.lf 18974093 22078512)) (.spT (.lf 16141863 18783498) (.lf 18955582 22041489))) (.lf 30060872 35024462)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p14 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16141866 18763407) (.lf 18955586 22021398)) (.spT (.lf 16133985 18737231) (.lf 18946331 21993631))) (.lf 30060879 34976607)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_85_p15 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16126103 18709465) (.lf 18937075 21964275)) (.spT (.lf 16126103 18690954) (.lf 18937075 21945764))) (.lf 30060879 34928740)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_85 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16583430 19744027) (.lf 19297082 22909955)) (.spT (.lf 16583430 19706448) (.lf 19297082 22872375))) (.lf 30015512 35571246)) (.spT (.spC (.spT (.lf 16559193 19672829) (.lf 19268879 22834129)) (.spT (.lf 16543053 19638349) (.lf 19250099 22796568))) (.lf 30000856 35508018))) (.spC (.spT (.spC (.spT (.lf 16534940 19608339) (.lf 19240658 22765009)) (.spT (.lf 16526874 19572336) (.lf 19231272 22727466))) (.lf 29986143 35432683)) (.spT (.spC (.spT (.lf 16510751 19540364) (.lf 19212510 22692416)) (.spT (.lf 16502693 19513773) (.lf 19203133 22664287))) (.lf 29956888 35366484)))) (.spC (.spC (.spT (.spC (.spT (.lf 16486628 19478734) (.lf 19184440 22626181)) (.spT (.lf 16478574 19452155) (.lf 19175068 22598065))) (.lf 29942346 35303468)) (.spT (.spC (.spT (.lf 16462466 19416595) (.lf 19156324 22559429)) (.spT (.lf 16446358 19316798) (.lf 19137580 22531313))) (.lf 29942346 35255461))) (.spC (.spT (.spC (.spT (.lf 16438335 19355009) (.lf 19128244 22493237)) (.spT (.lf 16430285 19253761) (.lf 19118877 22465135))) (.lf 29927740 35192443)) (.spT (.spC (.spT (.lf 16422266 19294522) (.lf 19109546 22429682)) (.spT (.lf 16414220 19258606) (.lf 19100183 22392230))) (.lf 29913134 35141415))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16404222 19164334) (.lf 19088549 22370614)) (.spT (.lf 16388218 19130216) (.lf 19069926 22333368))) (.lf 29994407 35174424)) (.spT (.spC (.spT (.lf 16372214 19104053) (.lf 19051303 22304076)) (.spT (.lf 16372214 19150537) (.lf 19051303 22276142))) (.lf 29994407 35126509))) (.spC (.spT (.spC (.spT (.lf 16212825 18977609) (.lf 19038914 22249923)) (.spT (.lf 16197054 18953012) (.lf 19020394 22222142))) (.lf 30075543 35075448)) (.spT (.spC (.spT (.lf 16197054 18923641) (.lf 19020394 22192771)) (.spT (.lf 16181283 18889784) (.lf 19001874 22155731))) (.lf 30075543 35027557)))) (.spC (.spC (.spT (.spC (.spT (.lf 16173405 18862082) (.lf 18992622 22126439)) (.spT (.lf 16165519 18845153) (.lf 18983362 22107918))) (.lf 30075557 34979751)) (.spT (.spC (.spT (.lf 16157626 18817339) (.lf 18974093 22078512)) (.spT (.lf 16141863 18783498) (.lf 18955582 22041489))) (.lf 30060872 35024462))) (.spC (.spT (.spC (.spT (.lf 16141866 18763407) (.lf 18955586 22021398)) (.spT (.lf 16133985 18737231) (.lf 18946331 21993631))) (.lf 30060879 34976607)) (.spT (.spC (.spT (.lf 16126103 18709465) (.lf 18937075 21964275)) (.spT (.lf 16126103 18690954) (.lf 18937075 21945764))) (.lf 30060879 34928740)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p0 c4_B6_sub_85_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p2 c4_B6_sub_85_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p4 c4_B6_sub_85_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p6 c4_B6_sub_85_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p8 c4_B6_sub_85_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p10 c4_B6_sub_85_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p12 c4_B6_sub_85_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B6_sub_85_p14 c4_B6_sub_85_p15))))

private theorem c4_B6_sub_86_p0 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16110339 18658585) (.lf 18918564 21910213)) (.spT (.lf 16110339 18640074) (.lf 18918564 21891702))) (.lf 30060879 34893189)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p1 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16094576 18613899) (.lf 18900052 21862346)) (.spT (.lf 16094576 18586132) (.lf 18900052 21834579))) (.lf 30060879 34845322)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p2 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16094576 18559487) (.lf 18900052 21807934)) (.spT (.lf 16078812 18544157) (.lf 18881541 21789422))) (.lf 30060879 34809421)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p3 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16063049 18511438) (.lf 18863030 21753522)) (.spT (.lf 16063049 18492927) (.lf 18863030 21735010))) (.lf 30156614 34773520)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p4 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16060330 18472957) (.lf 18859837 21714492)) (.spT (.lf 15978849 18382479) (.lf 18850624 21696065))) (.lf 30171325 34740842)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p5 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16036793 18423363) (.lf 18832197 21660147)) (.spT (.lf 15963230 18331373) (.lf 18832197 21641720))) (.lf 30171325 34704924)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p6 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15963230 18304645) (.lf 18832197 21614992)) (.spT (.lf 15947610 18280244) (.lf 18813770 21587352))) (.lf 30171325 34668982)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p7 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15952148 18263834) (.lf 18819124 21571883)) (.spT (.lf 15936601 18239545) (.lf 18800782 21544370))) (.lf 30281893 34732057)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p8 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15936570 18222064) (.lf 18800746 21526883)) (.spT (.lf 16010011 18277162) (.lf 18800746 21508540))) (.lf 30281835 34696202)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p9 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15855392 18104761) (.lf 18791575 21481372)) (.spT (.lf 15847650 18088059) (.lf 18782400 21463021))) (.lf 30296621 34675473)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p10 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15847654 18067210) (.lf 18782404 21442173)) (.spT (.lf 15847654 18048850) (.lf 18782404 21423813))) (.lf 30311436 34642726)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p11 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15832162 18016178) (.lf 18764044 21387842)) (.spT (.lf 15832162 18006998) (.lf 18764044 21378662))) (.lf 30311436 34606755)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p12 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15836176 17987950) (.lf 18768801 21360469)) (.spT (.lf 15828466 17971316) (.lf 18759664 21342193))) (.lf 30422206 34585930)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p13 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15820768 17945730) (.lf 18750539 21314968)) (.spT (.lf 15813054 17929089) (.lf 18741397 21296683))) (.lf 30437061 34565171)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p14 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15813069 17910956) (.lf 18741415 21278554)) (.spT (.lf 15813069 17892663) (.lf 18741415 21260261))) (.lf 30451944 34544383)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B6_sub_86_p15 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15813069 17871691) (.lf 18741415 21239289)) (.spT (.lf 15813069 17853389) (.lf 18741415 21220987))) (.lf 30466813 34511596)) = true :=
  (evalC4Tree_of_params p_fn4_B6_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B6_sub_86 :
    evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16110339 18658585) (.lf 18918564 21910213)) (.spT (.lf 16110339 18640074) (.lf 18918564 21891702))) (.lf 30060879 34893189)) (.spT (.spC (.spT (.lf 16094576 18613899) (.lf 18900052 21862346)) (.spT (.lf 16094576 18586132) (.lf 18900052 21834579))) (.lf 30060879 34845322))) (.spC (.spT (.spC (.spT (.lf 16094576 18559487) (.lf 18900052 21807934)) (.spT (.lf 16078812 18544157) (.lf 18881541 21789422))) (.lf 30060879 34809421)) (.spT (.spC (.spT (.lf 16063049 18511438) (.lf 18863030 21753522)) (.spT (.lf 16063049 18492927) (.lf 18863030 21735010))) (.lf 30156614 34773520)))) (.spC (.spC (.spT (.spC (.spT (.lf 16060330 18472957) (.lf 18859837 21714492)) (.spT (.lf 15978849 18382479) (.lf 18850624 21696065))) (.lf 30171325 34740842)) (.spT (.spC (.spT (.lf 16036793 18423363) (.lf 18832197 21660147)) (.spT (.lf 15963230 18331373) (.lf 18832197 21641720))) (.lf 30171325 34704924))) (.spC (.spT (.spC (.spT (.lf 15963230 18304645) (.lf 18832197 21614992)) (.spT (.lf 15947610 18280244) (.lf 18813770 21587352))) (.lf 30171325 34668982)) (.spT (.spC (.spT (.lf 15952148 18263834) (.lf 18819124 21571883)) (.spT (.lf 15936601 18239545) (.lf 18800782 21544370))) (.lf 30281893 34732057))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15936570 18222064) (.lf 18800746 21526883)) (.spT (.lf 16010011 18277162) (.lf 18800746 21508540))) (.lf 30281835 34696202)) (.spT (.spC (.spT (.lf 15855392 18104761) (.lf 18791575 21481372)) (.spT (.lf 15847650 18088059) (.lf 18782400 21463021))) (.lf 30296621 34675473))) (.spC (.spT (.spC (.spT (.lf 15847654 18067210) (.lf 18782404 21442173)) (.spT (.lf 15847654 18048850) (.lf 18782404 21423813))) (.lf 30311436 34642726)) (.spT (.spC (.spT (.lf 15832162 18016178) (.lf 18764044 21387842)) (.spT (.lf 15832162 18006998) (.lf 18764044 21378662))) (.lf 30311436 34606755)))) (.spC (.spC (.spT (.spC (.spT (.lf 15836176 17987950) (.lf 18768801 21360469)) (.spT (.lf 15828466 17971316) (.lf 18759664 21342193))) (.lf 30422206 34585930)) (.spT (.spC (.spT (.lf 15820768 17945730) (.lf 18750539 21314968)) (.spT (.lf 15813054 17929089) (.lf 18741397 21296683))) (.lf 30437061 34565171))) (.spC (.spT (.spC (.spT (.lf 15813069 17910956) (.lf 18741415 21278554)) (.spT (.lf 15813069 17892663) (.lf 18741415 21260261))) (.lf 30451944 34544383)) (.spT (.spC (.spT (.lf 15813069 17871691) (.lf 18741415 21239289)) (.spT (.lf 15813069 17853389) (.lf 18741415 21220987))) (.lf 30466813 34511596)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p0 c4_B6_sub_86_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p2 c4_B6_sub_86_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p4 c4_B6_sub_86_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p6 c4_B6_sub_86_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p8 c4_B6_sub_86_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p10 c4_B6_sub_86_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p12 c4_B6_sub_86_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B6_sub_86_p14 c4_B6_sub_86_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16583430 19744027) (.lf 19297082 22909955)) (.spT (.lf 16583430 19706448) (.lf 19297082 22872375))) (.lf 30015512 35571246)) (.spT (.spC (.spT (.lf 16559193 19672829) (.lf 19268879 22834129)) (.spT (.lf 16543053 19638349) (.lf 19250099 22796568))) (.lf 30000856 35508018))) (.spC (.spT (.spC (.spT (.lf 16534940 19608339) (.lf 19240658 22765009)) (.spT (.lf 16526874 19572336) (.lf 19231272 22727466))) (.lf 29986143 35432683)) (.spT (.spC (.spT (.lf 16510751 19540364) (.lf 19212510 22692416)) (.spT (.lf 16502693 19513773) (.lf 19203133 22664287))) (.lf 29956888 35366484)))) (.spC (.spC (.spT (.spC (.spT (.lf 16486628 19478734) (.lf 19184440 22626181)) (.spT (.lf 16478574 19452155) (.lf 19175068 22598065))) (.lf 29942346 35303468)) (.spT (.spC (.spT (.lf 16462466 19416595) (.lf 19156324 22559429)) (.spT (.lf 16446358 19316798) (.lf 19137580 22531313))) (.lf 29942346 35255461))) (.spC (.spT (.spC (.spT (.lf 16438335 19355009) (.lf 19128244 22493237)) (.spT (.lf 16430285 19253761) (.lf 19118877 22465135))) (.lf 29927740 35192443)) (.spT (.spC (.spT (.lf 16422266 19294522) (.lf 19109546 22429682)) (.spT (.lf 16414220 19258606) (.lf 19100183 22392230))) (.lf 29913134 35141415))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16404222 19164334) (.lf 19088549 22370614)) (.spT (.lf 16388218 19130216) (.lf 19069926 22333368))) (.lf 29994407 35174424)) (.spT (.spC (.spT (.lf 16372214 19104053) (.lf 19051303 22304076)) (.spT (.lf 16372214 19150537) (.lf 19051303 22276142))) (.lf 29994407 35126509))) (.spC (.spT (.spC (.spT (.lf 16212825 18977609) (.lf 19038914 22249923)) (.spT (.lf 16197054 18953012) (.lf 19020394 22222142))) (.lf 30075543 35075448)) (.spT (.spC (.spT (.lf 16197054 18923641) (.lf 19020394 22192771)) (.spT (.lf 16181283 18889784) (.lf 19001874 22155731))) (.lf 30075543 35027557)))) (.spC (.spC (.spT (.spC (.spT (.lf 16173405 18862082) (.lf 18992622 22126439)) (.spT (.lf 16165519 18845153) (.lf 18983362 22107918))) (.lf 30075557 34979751)) (.spT (.spC (.spT (.lf 16157626 18817339) (.lf 18974093 22078512)) (.spT (.lf 16141863 18783498) (.lf 18955582 22041489))) (.lf 30060872 35024462))) (.spC (.spT (.spC (.spT (.lf 16141866 18763407) (.lf 18955586 22021398)) (.spT (.lf 16133985 18737231) (.lf 18946331 21993631))) (.lf 30060879 34976607)) (.spT (.spC (.spT (.lf 16126103 18709465) (.lf 18937075 21964275)) (.spT (.lf 16126103 18690954) (.lf 18937075 21945764))) (.lf 30060879 34928740)))))) = true) ∧
    (evalC4Tree fn4_B6_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16110339 18658585) (.lf 18918564 21910213)) (.spT (.lf 16110339 18640074) (.lf 18918564 21891702))) (.lf 30060879 34893189)) (.spT (.spC (.spT (.lf 16094576 18613899) (.lf 18900052 21862346)) (.spT (.lf 16094576 18586132) (.lf 18900052 21834579))) (.lf 30060879 34845322))) (.spC (.spT (.spC (.spT (.lf 16094576 18559487) (.lf 18900052 21807934)) (.spT (.lf 16078812 18544157) (.lf 18881541 21789422))) (.lf 30060879 34809421)) (.spT (.spC (.spT (.lf 16063049 18511438) (.lf 18863030 21753522)) (.spT (.lf 16063049 18492927) (.lf 18863030 21735010))) (.lf 30156614 34773520)))) (.spC (.spC (.spT (.spC (.spT (.lf 16060330 18472957) (.lf 18859837 21714492)) (.spT (.lf 15978849 18382479) (.lf 18850624 21696065))) (.lf 30171325 34740842)) (.spT (.spC (.spT (.lf 16036793 18423363) (.lf 18832197 21660147)) (.spT (.lf 15963230 18331373) (.lf 18832197 21641720))) (.lf 30171325 34704924))) (.spC (.spT (.spC (.spT (.lf 15963230 18304645) (.lf 18832197 21614992)) (.spT (.lf 15947610 18280244) (.lf 18813770 21587352))) (.lf 30171325 34668982)) (.spT (.spC (.spT (.lf 15952148 18263834) (.lf 18819124 21571883)) (.spT (.lf 15936601 18239545) (.lf 18800782 21544370))) (.lf 30281893 34732057))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15936570 18222064) (.lf 18800746 21526883)) (.spT (.lf 16010011 18277162) (.lf 18800746 21508540))) (.lf 30281835 34696202)) (.spT (.spC (.spT (.lf 15855392 18104761) (.lf 18791575 21481372)) (.spT (.lf 15847650 18088059) (.lf 18782400 21463021))) (.lf 30296621 34675473))) (.spC (.spT (.spC (.spT (.lf 15847654 18067210) (.lf 18782404 21442173)) (.spT (.lf 15847654 18048850) (.lf 18782404 21423813))) (.lf 30311436 34642726)) (.spT (.spC (.spT (.lf 15832162 18016178) (.lf 18764044 21387842)) (.spT (.lf 15832162 18006998) (.lf 18764044 21378662))) (.lf 30311436 34606755)))) (.spC (.spC (.spT (.spC (.spT (.lf 15836176 17987950) (.lf 18768801 21360469)) (.spT (.lf 15828466 17971316) (.lf 18759664 21342193))) (.lf 30422206 34585930)) (.spT (.spC (.spT (.lf 15820768 17945730) (.lf 18750539 21314968)) (.spT (.lf 15813054 17929089) (.lf 18741397 21296683))) (.lf 30437061 34565171))) (.spC (.spT (.spC (.spT (.lf 15813069 17910956) (.lf 18741415 21278554)) (.spT (.lf 15813069 17892663) (.lf 18741415 21260261))) (.lf 30451944 34544383)) (.spT (.spC (.spT (.lf 15813069 17871691) (.lf 18741415 21239289)) (.spT (.lf 15813069 17853389) (.lf 18741415 21220987))) (.lf 30466813 34511596)))))) = true) :=
  ⟨c4_B6_sub_85, c4_B6_sub_86⟩
