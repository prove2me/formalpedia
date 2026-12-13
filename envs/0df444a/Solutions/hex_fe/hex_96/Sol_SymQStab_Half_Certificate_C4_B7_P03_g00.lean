-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P03_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:06:33.666914+00:00
-- url     : https://prove2.me/submissions/ba14f08e-2d8b-4acf-b3cd-b60bfa1addf0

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_73_p0 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14561819 18227180) (.lf 17022035 21285827)) (.spT (.lf 14533350 18183242) (.lf 16988756 21235909))) (.lf 26799523 33582041)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p1 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14457680 18141823) (.lf 16977826 21192526)) (.spT (.lf 14509857 18111731) (.lf 16961294 21159463))) (.lf 26845781 33487436)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p2 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14502779 18074455) (.lf 16953021 21120701)) (.spT (.lf 14481576 18029339) (.lf 16928235 21071131))) (.lf 26832686 33409613)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p3 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14467441 17930563) (.lf 16911712 21035447)) (.spT (.lf 14380294 17885587) (.lf 16886951 20985925))) (.lf 26806495 33328872)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p4 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14373279 17851497) (.lf 16878713 20950324)) (.spT (.lf 14352215 17823057) (.lf 16853977 20917341))) (.lf 26780329 33248240)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p5 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14345210 17785964) (.lf 16845751 20878738)) (.spT (.lf 14331174 17739541) (.lf 16829268 20829289))) (.lf 26767259 33170652)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p6 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14317192 17707055) (.lf 16812849 20793789)) (.spT (.lf 14303169 17677144) (.lf 16796382 20760855))) (.lf 26741145 33090178)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p7 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14289201 17638787) (.lf 16779980 20719486)) (.spT (.lf 14275192 17608905) (.lf 16763529 20686584))) (.lf 26715030 33020318)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p8 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14254308 17559009) (.lf 16739004 20632186)) (.spT (.lf 14254308 17526123) (.lf 16739004 20599300))) (.lf 26872228 33113608)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p9 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14241979 17494299) (.lf 16724526 20564818)) (.spT (.lf 14162859 17407616) (.lf 16708257 20540414))) (.lf 26859113 33046788)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p10 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14155936 17372798) (.lf 16700091 20504065)) (.spT (.lf 14142153 17343325) (.lf 16683830 20471543))) (.lf 26845986 32979935)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p11 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14135251 17316709) (.lf 16675687 20443400)) (.spT (.lf 14121474 17303535) (.lf 16659434 20394641))) (.lf 26832884 32913181)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p12 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14114612 17271447) (.lf 16651339 20361051)) (.spT (.lf 14100842 17217603) (.lf 16635094 20336683))) (.lf 26819846 32857264)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p13 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14061485 17182903) (.lf 16626976 20300461)) (.spT (.lf 14047753 17153473) (.lf 16610738 20267986))) (.lf 26806757 32790575)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p14 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14040894 17121253) (.lf 16602628 20234245)) (.spT (.lf 14027169 17091837) (.lf 16586398 20201787))) (.lf 26793667 32734490)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_73_p15 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14013444 17058090) (.lf 16570169 20164996)) (.spT (.lf 14013444 17033746) (.lf 16570169 20140652))) (.lf 26793667 32681470)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_73 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14561819 18227180) (.lf 17022035 21285827)) (.spT (.lf 14533350 18183242) (.lf 16988756 21235909))) (.lf 26799523 33582041)) (.spT (.spC (.spT (.lf 14457680 18141823) (.lf 16977826 21192526)) (.spT (.lf 14509857 18111731) (.lf 16961294 21159463))) (.lf 26845781 33487436))) (.spC (.spT (.spC (.spT (.lf 14502779 18074455) (.lf 16953021 21120701)) (.spT (.lf 14481576 18029339) (.lf 16928235 21071131))) (.lf 26832686 33409613)) (.spT (.spC (.spT (.lf 14467441 17930563) (.lf 16911712 21035447)) (.spT (.lf 14380294 17885587) (.lf 16886951 20985925))) (.lf 26806495 33328872)))) (.spC (.spC (.spT (.spC (.spT (.lf 14373279 17851497) (.lf 16878713 20950324)) (.spT (.lf 14352215 17823057) (.lf 16853977 20917341))) (.lf 26780329 33248240)) (.spT (.spC (.spT (.lf 14345210 17785964) (.lf 16845751 20878738)) (.spT (.lf 14331174 17739541) (.lf 16829268 20829289))) (.lf 26767259 33170652))) (.spC (.spT (.spC (.spT (.lf 14317192 17707055) (.lf 16812849 20793789)) (.spT (.lf 14303169 17677144) (.lf 16796382 20760855))) (.lf 26741145 33090178)) (.spT (.spC (.spT (.lf 14289201 17638787) (.lf 16779980 20719486)) (.spT (.lf 14275192 17608905) (.lf 16763529 20686584))) (.lf 26715030 33020318))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14254308 17559009) (.lf 16739004 20632186)) (.spT (.lf 14254308 17526123) (.lf 16739004 20599300))) (.lf 26872228 33113608)) (.spT (.spC (.spT (.lf 14241979 17494299) (.lf 16724526 20564818)) (.spT (.lf 14162859 17407616) (.lf 16708257 20540414))) (.lf 26859113 33046788))) (.spC (.spT (.spC (.spT (.lf 14155936 17372798) (.lf 16700091 20504065)) (.spT (.lf 14142153 17343325) (.lf 16683830 20471543))) (.lf 26845986 32979935)) (.spT (.spC (.spT (.lf 14135251 17316709) (.lf 16675687 20443400)) (.spT (.lf 14121474 17303535) (.lf 16659434 20394641))) (.lf 26832884 32913181)))) (.spC (.spC (.spT (.spC (.spT (.lf 14114612 17271447) (.lf 16651339 20361051)) (.spT (.lf 14100842 17217603) (.lf 16635094 20336683))) (.lf 26819846 32857264)) (.spT (.spC (.spT (.lf 14061485 17182903) (.lf 16626976 20300461)) (.spT (.lf 14047753 17153473) (.lf 16610738 20267986))) (.lf 26806757 32790575))) (.spC (.spT (.spC (.spT (.lf 14040894 17121253) (.lf 16602628 20234245)) (.spT (.lf 14027169 17091837) (.lf 16586398 20201787))) (.lf 26793667 32734490)) (.spT (.spC (.spT (.lf 14013444 17058090) (.lf 16570169 20164996)) (.spT (.lf 14013444 17033746) (.lf 16570169 20140652))) (.lf 26793667 32681470)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p0 c4_B7_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p2 c4_B7_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p4 c4_B7_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p6 c4_B7_sub_73_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p8 c4_B7_sub_73_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p10 c4_B7_sub_73_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p12 c4_B7_sub_73_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B7_sub_73_p14 c4_B7_sub_73_p15))))

private theorem c4_B7_sub_74_p0 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36579443 47241394) (.lf 41252588 53364825)) (.spT (.lf 36418300 47201109) (.lf 41252588 53324540))) (.spT (.lf 36418300 47120537) (.lf 41252588 53243968))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p1 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 36579443 46999601) (.lf 41252588 53123032)) (.spT (.lf 36597313 46895846) (.lf 41272740 53022269))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p2 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36597313 46795083) (.lf 41272740 52921505)) (.spT (.lf 36534532 46711481) (.lf 41292893 52840894))) (.spC (.spT (.lf 36534515 46610740) (.lf 41292873 52740150)) (.spT (.lf 36552363 46527056) (.lf 41313046 52659461)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p3 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36570263 46442801) (.lf 41333277 52578209)) (.spT (.lf 36507351 46359076) (.lf 41353460 52497480))) (.spC (.spT (.lf 36525168 46275361) (.lf 41373642 52416761)) (.spT (.lf 36543012 46191513) (.lf 41393854 52335913)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p4 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36560803 46107773) (.lf 41414006 52255165)) (.spT (.lf 36578663 46044075) (.lf 41434238 52194470))) (.spC (.spT (.lf 36573917 45977269) (.lf 41474741 52133676)) (.spT (.lf 36632298 45893258) (.lf 41494992 52052671)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p5 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36626274 45846898) (.lf 41534114 52012118)) (.spT (.lf 36621459 45780003) (.lf 41574694 51951247))) (.spC (.spT (.lf 36639262 45716172) (.lf 41594905 51890416)) (.spT (.lf 36675078 45649147) (.lf 41635565 51829426)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p6 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36710920 45602547) (.lf 41676255 51788866)) (.spT (.lf 36665309 45535423) (.lf 41716974 51727787))) (.spC (.spT (.lf 36701133 45488594) (.lf 41757733 51687007)) (.spT (.lf 36736991 45441739) (.lf 41798532 51646209)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p7 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36773071 45394595) (.lf 41839583 51605158)) (.spT (.lf 36809017 45347625) (.lf 41880482 51564259))) (.spC (.spT (.lf 36862972 45318044) (.lf 41941870 51543790)) (.spT (.lf 36898988 45270982) (.lf 41982849 51502811)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_74_p8 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36952969 45220846) (.lf 42044267 51461792)) (.spT (.lf 36989074 45194209) (.lf 42085346 51441253))) (.spC (.spT (.lf 37043319 45143878) (.lf 42147065 51400083)) (.spT (.lf 37079512 45117176) (.lf 42188244 51379494)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_74 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36579443 47241394) (.lf 41252588 53364825)) (.spT (.lf 36418300 47201109) (.lf 41252588 53324540))) (.spT (.lf 36418300 47120537) (.lf 41252588 53243968))) (.spC (.spT (.lf 36579443 46999601) (.lf 41252588 53123032)) (.spT (.lf 36597313 46895846) (.lf 41272740 53022269)))) (.spC (.spC (.spT (.lf 36597313 46795083) (.lf 41272740 52921505)) (.spT (.lf 36534532 46711481) (.lf 41292893 52840894))) (.spC (.spT (.lf 36534515 46610740) (.lf 41292873 52740150)) (.spT (.lf 36552363 46527056) (.lf 41313046 52659461))))) (.spC (.spC (.spC (.spT (.lf 36570263 46442801) (.lf 41333277 52578209)) (.spT (.lf 36507351 46359076) (.lf 41353460 52497480))) (.spC (.spT (.lf 36525168 46275361) (.lf 41373642 52416761)) (.spT (.lf 36543012 46191513) (.lf 41393854 52335913)))) (.spC (.spC (.spT (.lf 36560803 46107773) (.lf 41414006 52255165)) (.spT (.lf 36578663 46044075) (.lf 41434238 52194470))) (.spC (.spT (.lf 36573917 45977269) (.lf 41474741 52133676)) (.spT (.lf 36632298 45893258) (.lf 41494992 52052671)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36626274 45846898) (.lf 41534114 52012118)) (.spT (.lf 36621459 45780003) (.lf 41574694 51951247))) (.spC (.spT (.lf 36639262 45716172) (.lf 41594905 51890416)) (.spT (.lf 36675078 45649147) (.lf 41635565 51829426)))) (.spC (.spC (.spT (.lf 36710920 45602547) (.lf 41676255 51788866)) (.spT (.lf 36665309 45535423) (.lf 41716974 51727787))) (.spC (.spT (.lf 36701133 45488594) (.lf 41757733 51687007)) (.spT (.lf 36736991 45441739) (.lf 41798532 51646209))))) (.spC (.spC (.spC (.spT (.lf 36773071 45394595) (.lf 41839583 51605158)) (.spT (.lf 36809017 45347625) (.lf 41880482 51564259))) (.spC (.spT (.lf 36862972 45318044) (.lf 41941870 51543790)) (.spT (.lf 36898988 45270982) (.lf 41982849 51502811)))) (.spC (.spC (.spT (.lf 36952969 45220846) (.lf 42044267 51461792)) (.spT (.lf 36989074 45194209) (.lf 42085346 51441253))) (.spC (.spT (.lf 37043319 45143878) (.lf 42147065 51400083)) (.spT (.lf 37079512 45117176) (.lf 42188244 51379494))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B7_sub_74_p0 c4_B7_sub_74_p1) c4_B7_sub_74_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B7_sub_74_p3 c4_B7_sub_74_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B7_sub_74_p5 c4_B7_sub_74_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B7_sub_74_p7 c4_B7_sub_74_p8)))

private theorem c4_B7_sub_75_p0 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59937785 77619388) (.lf 69430194 89823914)) (.spT (.lf 60326707 77697596) (.lf 69565932 89654241))) (.spC (.spT (.lf 60444648 77504282) (.lf 69701936 89484302)) (.spT (.lf 60621905 77298813) (.lf 69906341 89313965)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_75_p1 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60769681 77166719) (.lf 70076749 89211160)) (.spT (.lf 60918262 77034468) (.lf 70248086 89108358))) (.spC (.spT (.lf 61126800 76889932) (.lf 70488562 89005153)) (.spT (.lf 61029991 76785448) (.lf 70695374 88936216)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_75_p2 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61236447 76671908) (.lf 70934527 88863780)) (.spT (.lf 61416201 76601416) (.lf 71142749 88829076))) (.spC (.spT (.lf 61656285 76518709) (.lf 71420855 88794168)) (.spT (.lf 61867437 76476670) (.lf 71665447 88794168)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_75_p3 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61969133 76428446) (.lf 71946023 88794168)) (.spT (.lf 62211673 76380048) (.lf 72227612 88794168))) (.spC (.spT (.lf 62424565 76337428) (.lf 72474778 88794030)) (.spT (.lf 62557253 76318037) (.lf 72793894 88829488)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_75 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 59937785 77619388) (.lf 69430194 89823914)) (.spT (.lf 60326707 77697596) (.lf 69565932 89654241))) (.spC (.spT (.lf 60444648 77504282) (.lf 69701936 89484302)) (.spT (.lf 60621905 77298813) (.lf 69906341 89313965)))) (.spC (.spC (.spT (.lf 60769681 77166719) (.lf 70076749 89211160)) (.spT (.lf 60918262 77034468) (.lf 70248086 89108358))) (.spC (.spT (.lf 61126800 76889932) (.lf 70488562 89005153)) (.spT (.lf 61029991 76785448) (.lf 70695374 88936216))))) (.spC (.spC (.spC (.spT (.lf 61236447 76671908) (.lf 70934527 88863780)) (.spT (.lf 61416201 76601416) (.lf 71142749 88829076))) (.spC (.spT (.lf 61656285 76518709) (.lf 71420855 88794168)) (.spT (.lf 61867437 76476670) (.lf 71665447 88794168)))) (.spC (.spC (.spT (.lf 61969133 76428446) (.lf 71946023 88794168)) (.spT (.lf 62211673 76380048) (.lf 72227612 88794168))) (.spC (.spT (.lf 62424565 76337428) (.lf 72474778 88794030)) (.spT (.lf 62557253 76318037) (.lf 72793894 88829488)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B7_sub_75_p0 c4_B7_sub_75_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B7_sub_75_p2 c4_B7_sub_75_p3))

private theorem c4_B7_sub_76_p0 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106991995 138340067) (.lf 125641975 162879515)) (.spT (.lf 107726253 138419459) (.lf 126504224 162633158))) (.spC (.spT (.lf 108623268 138155460) (.lf 127557599 162570782)) (.spT (.lf 109528019 138014596) (.lf 128620059 162633279)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_76_p1 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 109986540 137917112) (.lf 129753706 162752782)) (.spT (.lf 111159533 138348358) (.lf 130836048 162880117))) (.spC (.spT (.lf 111935120 138374442) (.lf 132052492 163134284)) (.spT (.lf 113143448 138625523) (.lf 133477985 163652645)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_76 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 106991995 138340067) (.lf 125641975 162879515)) (.spT (.lf 107726253 138419459) (.lf 126504224 162633158))) (.spC (.spT (.lf 108623268 138155460) (.lf 127557599 162570782)) (.spT (.lf 109528019 138014596) (.lf 128620059 162633279)))) (.spC (.spC (.spT (.lf 109986540 137917112) (.lf 129753706 162752782)) (.spT (.lf 111159533 138348358) (.lf 130836048 162880117))) (.spC (.spT (.lf 111935120 138374442) (.lf 132052492 163134284)) (.spT (.lf 113143448 138625523) (.lf 133477985 163652645))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B7_sub_76_p0 c4_B7_sub_76_p1)

private theorem c4_B7_sub_77_p0 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 200675621 260227794) (.lf 200675621 260227794)) (.lf 237837773 309003118)) (.spT (.spC (.lf 204432111 260729849) (.lf 204432111 260729849)) (.lf 242289909 309471764))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_77_p1 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 208257651 261493350) (.lf 208257651 261493350)) (.lf 246823883 310665295)) (.spT (.spC (.lf 212776062 263115490) (.lf 212776062 263115490)) (.lf 252179036 312369208))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_77 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 200675621 260227794) (.lf 200675621 260227794)) (.lf 237837773 309003118)) (.spT (.spC (.lf 204432111 260729849) (.lf 204432111 260729849)) (.lf 242289909 309471764))) (.spC (.spT (.spC (.lf 208257651 261493350) (.lf 208257651 261493350)) (.lf 246823883 310665295)) (.spT (.spC (.lf 212776062 263115490) (.lf 212776062 263115490)) (.lf 252179036 312369208)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B7_sub_77_p0 c4_B7_sub_77_p1)

theorem c4_B7_sub_78 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 387104563 504250017) (.lf 387104563 504250017)) (.lf 532943957 698702542)) (.spT (.spC (.lf 403298181 508525275) (.lf 403298181 508525275)) (.lf 555238425 704546949))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_79 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 741434050 986053246) (.lf 759228467 989018983)) (.spC (.lf 1031007711 1366003095) (.lf 1031007711 1366003095))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_80 :
    evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1290463681 1732785737) (.lf 1417848508 1910016801)) (.lf 1868982124 2586717225)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14561819 18227180) (.lf 17022035 21285827)) (.spT (.lf 14533350 18183242) (.lf 16988756 21235909))) (.lf 26799523 33582041)) (.spT (.spC (.spT (.lf 14457680 18141823) (.lf 16977826 21192526)) (.spT (.lf 14509857 18111731) (.lf 16961294 21159463))) (.lf 26845781 33487436))) (.spC (.spT (.spC (.spT (.lf 14502779 18074455) (.lf 16953021 21120701)) (.spT (.lf 14481576 18029339) (.lf 16928235 21071131))) (.lf 26832686 33409613)) (.spT (.spC (.spT (.lf 14467441 17930563) (.lf 16911712 21035447)) (.spT (.lf 14380294 17885587) (.lf 16886951 20985925))) (.lf 26806495 33328872)))) (.spC (.spC (.spT (.spC (.spT (.lf 14373279 17851497) (.lf 16878713 20950324)) (.spT (.lf 14352215 17823057) (.lf 16853977 20917341))) (.lf 26780329 33248240)) (.spT (.spC (.spT (.lf 14345210 17785964) (.lf 16845751 20878738)) (.spT (.lf 14331174 17739541) (.lf 16829268 20829289))) (.lf 26767259 33170652))) (.spC (.spT (.spC (.spT (.lf 14317192 17707055) (.lf 16812849 20793789)) (.spT (.lf 14303169 17677144) (.lf 16796382 20760855))) (.lf 26741145 33090178)) (.spT (.spC (.spT (.lf 14289201 17638787) (.lf 16779980 20719486)) (.spT (.lf 14275192 17608905) (.lf 16763529 20686584))) (.lf 26715030 33020318))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14254308 17559009) (.lf 16739004 20632186)) (.spT (.lf 14254308 17526123) (.lf 16739004 20599300))) (.lf 26872228 33113608)) (.spT (.spC (.spT (.lf 14241979 17494299) (.lf 16724526 20564818)) (.spT (.lf 14162859 17407616) (.lf 16708257 20540414))) (.lf 26859113 33046788))) (.spC (.spT (.spC (.spT (.lf 14155936 17372798) (.lf 16700091 20504065)) (.spT (.lf 14142153 17343325) (.lf 16683830 20471543))) (.lf 26845986 32979935)) (.spT (.spC (.spT (.lf 14135251 17316709) (.lf 16675687 20443400)) (.spT (.lf 14121474 17303535) (.lf 16659434 20394641))) (.lf 26832884 32913181)))) (.spC (.spC (.spT (.spC (.spT (.lf 14114612 17271447) (.lf 16651339 20361051)) (.spT (.lf 14100842 17217603) (.lf 16635094 20336683))) (.lf 26819846 32857264)) (.spT (.spC (.spT (.lf 14061485 17182903) (.lf 16626976 20300461)) (.spT (.lf 14047753 17153473) (.lf 16610738 20267986))) (.lf 26806757 32790575))) (.spC (.spT (.spC (.spT (.lf 14040894 17121253) (.lf 16602628 20234245)) (.spT (.lf 14027169 17091837) (.lf 16586398 20201787))) (.lf 26793667 32734490)) (.spT (.spC (.spT (.lf 14013444 17058090) (.lf 16570169 20164996)) (.spT (.lf 14013444 17033746) (.lf 16570169 20140652))) (.lf 26793667 32681470)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36579443 47241394) (.lf 41252588 53364825)) (.spT (.lf 36418300 47201109) (.lf 41252588 53324540))) (.spT (.lf 36418300 47120537) (.lf 41252588 53243968))) (.spC (.spT (.lf 36579443 46999601) (.lf 41252588 53123032)) (.spT (.lf 36597313 46895846) (.lf 41272740 53022269)))) (.spC (.spC (.spT (.lf 36597313 46795083) (.lf 41272740 52921505)) (.spT (.lf 36534532 46711481) (.lf 41292893 52840894))) (.spC (.spT (.lf 36534515 46610740) (.lf 41292873 52740150)) (.spT (.lf 36552363 46527056) (.lf 41313046 52659461))))) (.spC (.spC (.spC (.spT (.lf 36570263 46442801) (.lf 41333277 52578209)) (.spT (.lf 36507351 46359076) (.lf 41353460 52497480))) (.spC (.spT (.lf 36525168 46275361) (.lf 41373642 52416761)) (.spT (.lf 36543012 46191513) (.lf 41393854 52335913)))) (.spC (.spC (.spT (.lf 36560803 46107773) (.lf 41414006 52255165)) (.spT (.lf 36578663 46044075) (.lf 41434238 52194470))) (.spC (.spT (.lf 36573917 45977269) (.lf 41474741 52133676)) (.spT (.lf 36632298 45893258) (.lf 41494992 52052671)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36626274 45846898) (.lf 41534114 52012118)) (.spT (.lf 36621459 45780003) (.lf 41574694 51951247))) (.spC (.spT (.lf 36639262 45716172) (.lf 41594905 51890416)) (.spT (.lf 36675078 45649147) (.lf 41635565 51829426)))) (.spC (.spC (.spT (.lf 36710920 45602547) (.lf 41676255 51788866)) (.spT (.lf 36665309 45535423) (.lf 41716974 51727787))) (.spC (.spT (.lf 36701133 45488594) (.lf 41757733 51687007)) (.spT (.lf 36736991 45441739) (.lf 41798532 51646209))))) (.spC (.spC (.spC (.spT (.lf 36773071 45394595) (.lf 41839583 51605158)) (.spT (.lf 36809017 45347625) (.lf 41880482 51564259))) (.spC (.spT (.lf 36862972 45318044) (.lf 41941870 51543790)) (.spT (.lf 36898988 45270982) (.lf 41982849 51502811)))) (.spC (.spC (.spT (.lf 36952969 45220846) (.lf 42044267 51461792)) (.spT (.lf 36989074 45194209) (.lf 42085346 51441253))) (.spC (.spT (.lf 37043319 45143878) (.lf 42147065 51400083)) (.spT (.lf 37079512 45117176) (.lf 42188244 51379494))))))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 59937785 77619388) (.lf 69430194 89823914)) (.spT (.lf 60326707 77697596) (.lf 69565932 89654241))) (.spC (.spT (.lf 60444648 77504282) (.lf 69701936 89484302)) (.spT (.lf 60621905 77298813) (.lf 69906341 89313965)))) (.spC (.spC (.spT (.lf 60769681 77166719) (.lf 70076749 89211160)) (.spT (.lf 60918262 77034468) (.lf 70248086 89108358))) (.spC (.spT (.lf 61126800 76889932) (.lf 70488562 89005153)) (.spT (.lf 61029991 76785448) (.lf 70695374 88936216))))) (.spC (.spC (.spC (.spT (.lf 61236447 76671908) (.lf 70934527 88863780)) (.spT (.lf 61416201 76601416) (.lf 71142749 88829076))) (.spC (.spT (.lf 61656285 76518709) (.lf 71420855 88794168)) (.spT (.lf 61867437 76476670) (.lf 71665447 88794168)))) (.spC (.spC (.spT (.lf 61969133 76428446) (.lf 71946023 88794168)) (.spT (.lf 62211673 76380048) (.lf 72227612 88794168))) (.spC (.spT (.lf 62424565 76337428) (.lf 72474778 88794030)) (.spT (.lf 62557253 76318037) (.lf 72793894 88829488)))))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 106991995 138340067) (.lf 125641975 162879515)) (.spT (.lf 107726253 138419459) (.lf 126504224 162633158))) (.spC (.spT (.lf 108623268 138155460) (.lf 127557599 162570782)) (.spT (.lf 109528019 138014596) (.lf 128620059 162633279)))) (.spC (.spC (.spT (.lf 109986540 137917112) (.lf 129753706 162752782)) (.spT (.lf 111159533 138348358) (.lf 130836048 162880117))) (.spC (.spT (.lf 111935120 138374442) (.lf 132052492 163134284)) (.spT (.lf 113143448 138625523) (.lf 133477985 163652645))))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 200675621 260227794) (.lf 200675621 260227794)) (.lf 237837773 309003118)) (.spT (.spC (.lf 204432111 260729849) (.lf 204432111 260729849)) (.lf 242289909 309471764))) (.spC (.spT (.spC (.lf 208257651 261493350) (.lf 208257651 261493350)) (.lf 246823883 310665295)) (.spT (.spC (.lf 212776062 263115490) (.lf 212776062 263115490)) (.lf 252179036 312369208)))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 387104563 504250017) (.lf 387104563 504250017)) (.lf 532943957 698702542)) (.spT (.spC (.lf 403298181 508525275) (.lf 403298181 508525275)) (.lf 555238425 704546949))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 741434050 986053246) (.lf 759228467 989018983)) (.spC (.lf 1031007711 1366003095) (.lf 1031007711 1366003095))) = true) ∧
    (evalC4Tree fn4_B7_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1290463681 1732785737) (.lf 1417848508 1910016801)) (.lf 1868982124 2586717225)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B7_sub_73, c4_B7_sub_74, c4_B7_sub_75, c4_B7_sub_76, c4_B7_sub_77, c4_B7_sub_78, c4_B7_sub_79, c4_B7_sub_80, c4_B7_bot_s1_3⟩
