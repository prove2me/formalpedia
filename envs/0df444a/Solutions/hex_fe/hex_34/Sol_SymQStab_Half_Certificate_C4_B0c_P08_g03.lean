-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P08_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:55.095823+00:00
-- url     : https://prove2.me/submissions/9ecc90c1-b4dd-44dd-99ba-22783792747b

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_133_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56884809 56884809) (.lf 60913219 62757736)) (.spT (.lf 56852063 56852063) (.lf 60913219 62728022))) (.lf 81781193 81781193)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56820520 56820520) (.lf 60842934 62679481)) (.spT (.lf 56790162 56790162) (.lf 60842934 62679481))) (.lf 81737131 81737131)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56760968 56760968) (.lf 60834256 62615250)) (.spT (.lf 56732919 56732919) (.lf 60775021 62585633))) (.lf 81699080 81699080)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56705997 56705997) (.lf 60745361 62556150)) (.spT (.lf 56680184 56680184) (.lf 60745361 62526547))) (.lf 81666848 81666848)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56655463 56655463) (.lf 60715685 62492189)) (.spT (.lf 56631815 56631815) (.lf 60715685 62492189))) (.lf 81640252 81640252)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56609225 56609225) (.lf 60715685 62457758)) (.spT (.lf 56587676 56587676) (.lf 60686097 62428170))) (.lf 81619119 81619119)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56567151 56567151) (.lf 60656479 62398747)) (.spT (.lf 56547636 56547636) (.lf 60656479 62398747))) (.lf 81603283 81603283)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56529115 56529115) (.lf 60626905 62364333)) (.spT (.lf 56511573 56511573) (.lf 60626905 62334759))) (.lf 81592588 81592588)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56494996 56494996) (.lf 60597447 62335042)) (.spT (.lf 56479369 56479369) (.lf 60627021 62305468))) (.lf 81586881 81586881)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56464678 56464678) (.lf 60597447 62300628)) (.spT (.lf 56450911 56450911) (.lf 60597447 62300628))) (.lf 81586021 81586021)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56438053 56438053) (.lf 60597418 62271203)) (.spT (.lf 56426091 56426091) (.lf 60567858 62241643))) (.lf 81589869 81589869)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56415014 56415014) (.lf 60567873 62236641)) (.spT (.lf 56404808 56404808) (.lf 60567873 62236641))) (.lf 81598296 81598296)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p12 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56395462 56395462) (.lf 60567873 62236641)) (.spT (.lf 56386963 56386963) (.lf 60567873 62207067))) (.lf 81611176 81611176)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p13 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56379300 56379300) (.lf 60567873 62207067)) (.spT (.lf 56372462 56372462) (.lf 60567873 62207067))) (.lf 81628391 81628391)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p14 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56366438 56366438) (.lf 60567858 62202049)) (.spT (.lf 56361216 56361216) (.lf 60567858 62202049))) (.lf 81649826 81649826)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_133_p15 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56356786 56356786) (.lf 60567858 62172461)) (.spT (.lf 56353138 56353138) (.lf 60567858 62172461))) (.lf 81675371 81675371)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_133 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56884809 56884809) (.lf 60913219 62757736)) (.spT (.lf 56852063 56852063) (.lf 60913219 62728022))) (.lf 81781193 81781193)) (.spT (.spC (.spT (.lf 56820520 56820520) (.lf 60842934 62679481)) (.spT (.lf 56790162 56790162) (.lf 60842934 62679481))) (.lf 81737131 81737131))) (.spC (.spT (.spC (.spT (.lf 56760968 56760968) (.lf 60834256 62615250)) (.spT (.lf 56732919 56732919) (.lf 60775021 62585633))) (.lf 81699080 81699080)) (.spT (.spC (.spT (.lf 56705997 56705997) (.lf 60745361 62556150)) (.spT (.lf 56680184 56680184) (.lf 60745361 62526547))) (.lf 81666848 81666848)))) (.spC (.spC (.spT (.spC (.spT (.lf 56655463 56655463) (.lf 60715685 62492189)) (.spT (.lf 56631815 56631815) (.lf 60715685 62492189))) (.lf 81640252 81640252)) (.spT (.spC (.spT (.lf 56609225 56609225) (.lf 60715685 62457758)) (.spT (.lf 56587676 56587676) (.lf 60686097 62428170))) (.lf 81619119 81619119))) (.spC (.spT (.spC (.spT (.lf 56567151 56567151) (.lf 60656479 62398747)) (.spT (.lf 56547636 56547636) (.lf 60656479 62398747))) (.lf 81603283 81603283)) (.spT (.spC (.spT (.lf 56529115 56529115) (.lf 60626905 62364333)) (.spT (.lf 56511573 56511573) (.lf 60626905 62334759))) (.lf 81592588 81592588))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56494996 56494996) (.lf 60597447 62335042)) (.spT (.lf 56479369 56479369) (.lf 60627021 62305468))) (.lf 81586881 81586881)) (.spT (.spC (.spT (.lf 56464678 56464678) (.lf 60597447 62300628)) (.spT (.lf 56450911 56450911) (.lf 60597447 62300628))) (.lf 81586021 81586021))) (.spC (.spT (.spC (.spT (.lf 56438053 56438053) (.lf 60597418 62271203)) (.spT (.lf 56426091 56426091) (.lf 60567858 62241643))) (.lf 81589869 81589869)) (.spT (.spC (.spT (.lf 56415014 56415014) (.lf 60567873 62236641)) (.spT (.lf 56404808 56404808) (.lf 60567873 62236641))) (.lf 81598296 81598296)))) (.spC (.spC (.spT (.spC (.spT (.lf 56395462 56395462) (.lf 60567873 62236641)) (.spT (.lf 56386963 56386963) (.lf 60567873 62207067))) (.lf 81611176 81611176)) (.spT (.spC (.spT (.lf 56379300 56379300) (.lf 60567873 62207067)) (.spT (.lf 56372462 56372462) (.lf 60567873 62207067))) (.lf 81628391 81628391))) (.spC (.spT (.spC (.spT (.lf 56366438 56366438) (.lf 60567858 62202049)) (.spT (.lf 56361216 56361216) (.lf 60567858 62202049))) (.lf 81649826 81649826)) (.spT (.spC (.spT (.lf 56356786 56356786) (.lf 60567858 62172461)) (.spT (.lf 56353138 56353138) (.lf 60567858 62172461))) (.lf 81675371 81675371)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p0 c4_B0c_sub_133_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p2 c4_B0c_sub_133_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p4 c4_B0c_sub_133_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p6 c4_B0c_sub_133_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p8 c4_B0c_sub_133_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p10 c4_B0c_sub_133_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p12 c4_B0c_sub_133_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) c4_B0c_sub_133_p14 c4_B0c_sub_133_p15))))

private theorem c4_B0c_sub_134_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103370691 103370691) (.lf 110964991 115493153)) (.spT (.lf 103186246 103186246) (.lf 110748685 115276847))) (.spC (.lf 149358318 156334806) (.lf 149358318 156334806))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 103014672 103014672) (.lf 110640532 115098082)) (.spT (.lf 102855430 102855430) (.lf 110478619 114936169))) (.spC (.lf 149066887 155914016) (.lf 149066887 155914016))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102708014 102708014) (.lf 110370677 114757402)) (.spT (.lf 102571946 102571946) (.lf 110209080 114595805))) (.spC (.lf 148775883 155493655) (.lf 148775883 155493655))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102446776 102446776) (.lf 110101454 114416523)) (.spT (.lf 102332079 102332079) (.lf 110047641 114308896))) (.spC (.lf 148630594 154967848) (.lf 148630594 154967848))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102227454 102227454) (.lf 109941245 114157433)) (.spT (.lf 102132521 102132521) (.lf 109887511 114049964))) (.lf 148414322 154687218)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102046922 102046922) (.lf 109796257 113978315)) (.spT (.lf 101970317 101970317) (.lf 109742698 113871197))) (.spC (.lf 148269457 154667386) (.lf 148269457 154667386))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101902385 101902385) (.lf 109726674 113808869)) (.spT (.lf 101842821 101842821) (.lf 109673017 113701557))) (.lf 148197095 154531369)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101791336 101791336) (.lf 109635606 113629072)) (.spT (.lf 101747656 101747656) (.lf 109635606 113575539))) (.lf 148197095 154405351)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101711520 101711520) (.lf 109597210 113581537)) (.spT (.lf 101682680 101682680) (.lf 109597210 113528128))) (.lf 148197095 154342926)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101660902 101660902) (.lf 109597288 113464731)) (.spT (.lf 101645963 101645963) (.lf 109650724 113464731))) (.lf 148269457 154352894)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101637648 101637648) (.lf 109597314 113454744)) (.spT (.lf 101635757 101635757) (.lf 109650776 113454744))) (.spC (.lf 148846383 154615144) (.lf 148846383 154615144))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101640095 101640095) (.lf 109650855 113444742)) (.spT (.lf 101650480 101650480) (.lf 109704343 113444742))) (.spC (.lf 148919097 154625250) (.lf 148919097 154625250))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p12 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101666735 101666735) (.lf 109757518 113487579)) (.spT (.lf 101688693 101688693) (.lf 109811058 113487579))) (.spC (.lf 149063958 154708146) (.lf 149063958 154708146))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p13 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101716196 101716196) (.lf 109864834 113520741)) (.spT (.lf 101749091 101749091) (.lf 109918452 113520741))) (.spC (.lf 149282527 154801748) (.lf 149282527 154801748))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p14 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101787232 101787232) (.lf 109972255 113563503)) (.spT (.lf 101830480 101830480) (.lf 110079649 113617201))) (.spC (.lf 149501452 154958747) (.lf 149501452 154958747))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_134_p15 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101878704 101878704) (.lf 110133426 113669649)) (.spT (.lf 101931776 101931776) (.lf 110187202 113723425))) (.spC (.lf 149720555 155179336) (.lf 149720555 155179336))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_134 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103370691 103370691) (.lf 110964991 115493153)) (.spT (.lf 103186246 103186246) (.lf 110748685 115276847))) (.spC (.lf 149358318 156334806) (.lf 149358318 156334806))) (.spT (.spC (.spT (.lf 103014672 103014672) (.lf 110640532 115098082)) (.spT (.lf 102855430 102855430) (.lf 110478619 114936169))) (.spC (.lf 149066887 155914016) (.lf 149066887 155914016)))) (.spC (.spT (.spC (.spT (.lf 102708014 102708014) (.lf 110370677 114757402)) (.spT (.lf 102571946 102571946) (.lf 110209080 114595805))) (.spC (.lf 148775883 155493655) (.lf 148775883 155493655))) (.spT (.spC (.spT (.lf 102446776 102446776) (.lf 110101454 114416523)) (.spT (.lf 102332079 102332079) (.lf 110047641 114308896))) (.spC (.lf 148630594 154967848) (.lf 148630594 154967848))))) (.spC (.spC (.spT (.spC (.spT (.lf 102227454 102227454) (.lf 109941245 114157433)) (.spT (.lf 102132521 102132521) (.lf 109887511 114049964))) (.lf 148414322 154687218)) (.spT (.spC (.spT (.lf 102046922 102046922) (.lf 109796257 113978315)) (.spT (.lf 101970317 101970317) (.lf 109742698 113871197))) (.spC (.lf 148269457 154667386) (.lf 148269457 154667386)))) (.spC (.spT (.spC (.spT (.lf 101902385 101902385) (.lf 109726674 113808869)) (.spT (.lf 101842821 101842821) (.lf 109673017 113701557))) (.lf 148197095 154531369)) (.spT (.spC (.spT (.lf 101791336 101791336) (.lf 109635606 113629072)) (.spT (.lf 101747656 101747656) (.lf 109635606 113575539))) (.lf 148197095 154405351))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101711520 101711520) (.lf 109597210 113581537)) (.spT (.lf 101682680 101682680) (.lf 109597210 113528128))) (.lf 148197095 154342926)) (.spT (.spC (.spT (.lf 101660902 101660902) (.lf 109597288 113464731)) (.spT (.lf 101645963 101645963) (.lf 109650724 113464731))) (.lf 148269457 154352894))) (.spC (.spT (.spC (.spT (.lf 101637648 101637648) (.lf 109597314 113454744)) (.spT (.lf 101635757 101635757) (.lf 109650776 113454744))) (.spC (.lf 148846383 154615144) (.lf 148846383 154615144))) (.spT (.spC (.spT (.lf 101640095 101640095) (.lf 109650855 113444742)) (.spT (.lf 101650480 101650480) (.lf 109704343 113444742))) (.spC (.lf 148919097 154625250) (.lf 148919097 154625250))))) (.spC (.spC (.spT (.spC (.spT (.lf 101666735 101666735) (.lf 109757518 113487579)) (.spT (.lf 101688693 101688693) (.lf 109811058 113487579))) (.spC (.lf 149063958 154708146) (.lf 149063958 154708146))) (.spT (.spC (.spT (.lf 101716196 101716196) (.lf 109864834 113520741)) (.spT (.lf 101749091 101749091) (.lf 109918452 113520741))) (.spC (.lf 149282527 154801748) (.lf 149282527 154801748)))) (.spC (.spT (.spC (.spT (.lf 101787232 101787232) (.lf 109972255 113563503)) (.spT (.lf 101830480 101830480) (.lf 110079649 113617201))) (.spC (.lf 149501452 154958747) (.lf 149501452 154958747))) (.spT (.spC (.spT (.lf 101878704 101878704) (.lf 110133426 113669649)) (.spT (.lf 101931776 101931776) (.lf 110187202 113723425))) (.spC (.lf 149720555 155179336) (.lf 149720555 155179336))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p0 c4_B0c_sub_134_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p2 c4_B0c_sub_134_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p4 c4_B0c_sub_134_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p6 c4_B0c_sub_134_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p8 c4_B0c_sub_134_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p10 c4_B0c_sub_134_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p12 c4_B0c_sub_134_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B0c_sub_134_p14 c4_B0c_sub_134_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56884809 56884809) (.lf 60913219 62757736)) (.spT (.lf 56852063 56852063) (.lf 60913219 62728022))) (.lf 81781193 81781193)) (.spT (.spC (.spT (.lf 56820520 56820520) (.lf 60842934 62679481)) (.spT (.lf 56790162 56790162) (.lf 60842934 62679481))) (.lf 81737131 81737131))) (.spC (.spT (.spC (.spT (.lf 56760968 56760968) (.lf 60834256 62615250)) (.spT (.lf 56732919 56732919) (.lf 60775021 62585633))) (.lf 81699080 81699080)) (.spT (.spC (.spT (.lf 56705997 56705997) (.lf 60745361 62556150)) (.spT (.lf 56680184 56680184) (.lf 60745361 62526547))) (.lf 81666848 81666848)))) (.spC (.spC (.spT (.spC (.spT (.lf 56655463 56655463) (.lf 60715685 62492189)) (.spT (.lf 56631815 56631815) (.lf 60715685 62492189))) (.lf 81640252 81640252)) (.spT (.spC (.spT (.lf 56609225 56609225) (.lf 60715685 62457758)) (.spT (.lf 56587676 56587676) (.lf 60686097 62428170))) (.lf 81619119 81619119))) (.spC (.spT (.spC (.spT (.lf 56567151 56567151) (.lf 60656479 62398747)) (.spT (.lf 56547636 56547636) (.lf 60656479 62398747))) (.lf 81603283 81603283)) (.spT (.spC (.spT (.lf 56529115 56529115) (.lf 60626905 62364333)) (.spT (.lf 56511573 56511573) (.lf 60626905 62334759))) (.lf 81592588 81592588))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56494996 56494996) (.lf 60597447 62335042)) (.spT (.lf 56479369 56479369) (.lf 60627021 62305468))) (.lf 81586881 81586881)) (.spT (.spC (.spT (.lf 56464678 56464678) (.lf 60597447 62300628)) (.spT (.lf 56450911 56450911) (.lf 60597447 62300628))) (.lf 81586021 81586021))) (.spC (.spT (.spC (.spT (.lf 56438053 56438053) (.lf 60597418 62271203)) (.spT (.lf 56426091 56426091) (.lf 60567858 62241643))) (.lf 81589869 81589869)) (.spT (.spC (.spT (.lf 56415014 56415014) (.lf 60567873 62236641)) (.spT (.lf 56404808 56404808) (.lf 60567873 62236641))) (.lf 81598296 81598296)))) (.spC (.spC (.spT (.spC (.spT (.lf 56395462 56395462) (.lf 60567873 62236641)) (.spT (.lf 56386963 56386963) (.lf 60567873 62207067))) (.lf 81611176 81611176)) (.spT (.spC (.spT (.lf 56379300 56379300) (.lf 60567873 62207067)) (.spT (.lf 56372462 56372462) (.lf 60567873 62207067))) (.lf 81628391 81628391))) (.spC (.spT (.spC (.spT (.lf 56366438 56366438) (.lf 60567858 62202049)) (.spT (.lf 56361216 56361216) (.lf 60567858 62202049))) (.lf 81649826 81649826)) (.spT (.spC (.spT (.lf 56356786 56356786) (.lf 60567858 62172461)) (.spT (.lf 56353138 56353138) (.lf 60567858 62172461))) (.lf 81675371 81675371)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 103370691 103370691) (.lf 110964991 115493153)) (.spT (.lf 103186246 103186246) (.lf 110748685 115276847))) (.spC (.lf 149358318 156334806) (.lf 149358318 156334806))) (.spT (.spC (.spT (.lf 103014672 103014672) (.lf 110640532 115098082)) (.spT (.lf 102855430 102855430) (.lf 110478619 114936169))) (.spC (.lf 149066887 155914016) (.lf 149066887 155914016)))) (.spC (.spT (.spC (.spT (.lf 102708014 102708014) (.lf 110370677 114757402)) (.spT (.lf 102571946 102571946) (.lf 110209080 114595805))) (.spC (.lf 148775883 155493655) (.lf 148775883 155493655))) (.spT (.spC (.spT (.lf 102446776 102446776) (.lf 110101454 114416523)) (.spT (.lf 102332079 102332079) (.lf 110047641 114308896))) (.spC (.lf 148630594 154967848) (.lf 148630594 154967848))))) (.spC (.spC (.spT (.spC (.spT (.lf 102227454 102227454) (.lf 109941245 114157433)) (.spT (.lf 102132521 102132521) (.lf 109887511 114049964))) (.lf 148414322 154687218)) (.spT (.spC (.spT (.lf 102046922 102046922) (.lf 109796257 113978315)) (.spT (.lf 101970317 101970317) (.lf 109742698 113871197))) (.spC (.lf 148269457 154667386) (.lf 148269457 154667386)))) (.spC (.spT (.spC (.spT (.lf 101902385 101902385) (.lf 109726674 113808869)) (.spT (.lf 101842821 101842821) (.lf 109673017 113701557))) (.lf 148197095 154531369)) (.spT (.spC (.spT (.lf 101791336 101791336) (.lf 109635606 113629072)) (.spT (.lf 101747656 101747656) (.lf 109635606 113575539))) (.lf 148197095 154405351))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101711520 101711520) (.lf 109597210 113581537)) (.spT (.lf 101682680 101682680) (.lf 109597210 113528128))) (.lf 148197095 154342926)) (.spT (.spC (.spT (.lf 101660902 101660902) (.lf 109597288 113464731)) (.spT (.lf 101645963 101645963) (.lf 109650724 113464731))) (.lf 148269457 154352894))) (.spC (.spT (.spC (.spT (.lf 101637648 101637648) (.lf 109597314 113454744)) (.spT (.lf 101635757 101635757) (.lf 109650776 113454744))) (.spC (.lf 148846383 154615144) (.lf 148846383 154615144))) (.spT (.spC (.spT (.lf 101640095 101640095) (.lf 109650855 113444742)) (.spT (.lf 101650480 101650480) (.lf 109704343 113444742))) (.spC (.lf 148919097 154625250) (.lf 148919097 154625250))))) (.spC (.spC (.spT (.spC (.spT (.lf 101666735 101666735) (.lf 109757518 113487579)) (.spT (.lf 101688693 101688693) (.lf 109811058 113487579))) (.spC (.lf 149063958 154708146) (.lf 149063958 154708146))) (.spT (.spC (.spT (.lf 101716196 101716196) (.lf 109864834 113520741)) (.spT (.lf 101749091 101749091) (.lf 109918452 113520741))) (.spC (.lf 149282527 154801748) (.lf 149282527 154801748)))) (.spC (.spT (.spC (.spT (.lf 101787232 101787232) (.lf 109972255 113563503)) (.spT (.lf 101830480 101830480) (.lf 110079649 113617201))) (.spC (.lf 149501452 154958747) (.lf 149501452 154958747))) (.spT (.spC (.spT (.lf 101878704 101878704) (.lf 110133426 113669649)) (.spT (.lf 101931776 101931776) (.lf 110187202 113723425))) (.spC (.lf 149720555 155179336) (.lf 149720555 155179336))))))) = true) :=
  ⟨c4_B0c_sub_133, c4_B0c_sub_134⟩
