-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:40:19.031788+00:00
-- url     : https://prove2.me/submissions/5c5d4f3c-7460-40fd-8421-324246041373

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_69_p0 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14210754 20215113) (.lf 16368742 23300237)) (.spT (.lf 14180934 20170243) (.lf 16352789 23268330))) (.lf 20704107 29462723)) (.spT (.spT (.lf 14185154 20137669) (.lf 16320896 23261591)) (.lf 20683908 29402126))) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p1 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14146356 20063202) (.lf 16312915 23153735)) (.spT (.lf 14132555 20002557) (.lf 16297000 23090074))) (.lf 20653624 29301194)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p2 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14111866 19941682) (.lf 16273143 23024680)) (.spT (.lf 14091205 19850923) (.lf 16249317 22961144))) (.lf 20613324 29160145)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p3 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14014045 19786948) (.lf 16233464 22894134)) (.spT (.lf 14000346 19726511) (.lf 16217596 22830660))) (.lf 20593214 29039481)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p4 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13973108 19672026) (.lf 16186044 22770136)) (.spT (.lf 13959436 19611707) (.lf 16170206 22706786))) (.lf 20553149 28919365)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p5 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13938974 19565171) (.lf 16146504 22655713)) (.spT (.lf 13932145 19519219) (.lf 16138593 22608246))) (.lf 20533078 28798937)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p6 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13888842 19443202) (.lf 16088433 22522628)) (.spT (.lf 13888842 19396251) (.lf 16088433 22475678))) (.lf 20513065 28678802)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p7 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13861742 19341146) (.lf 16057041 22414564)) (.spT (.lf 13848258 19281657) (.lf 16041421 22352085))) (.lf 20473040 28558725)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p8 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13834747 19237942) (.lf 16025770 22305375)) (.spT (.lf 13821276 19178511) (.lf 16010166 22242957))) (.lf 24927173 34690939)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p9 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13745300 19114500) (.lf 15994531 22175953)) (.spT (.lf 13731903 19047302) (.lf 15978942 22136980))) (.lf 24902830 34565011)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p10 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13711788 18996996) (.lf 15955535 22082148)) (.spT (.lf 13698404 18945498) (.lf 15939961 22027639))) (.lf 24878487 34459096)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p11 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13685040 18868385) (.lf 15924410 21978622)) (.spT (.lf 13671669 18816968) (.lf 15908851 21924166))) (.lf 24854216 34343494)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p12 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13651665 18769012) (.lf 15885574 21871663)) (.spT (.lf 13607311 18717645) (.lf 15870030 21817260))) (.lf 24829991 34247799)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p13 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13594023 18673855) (.lf 15854532 21770444)) (.spT (.lf 13580708 18622539) (.lf 15839004 21716094))) (.lf 24805743 34142258)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p14 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13536553 18571011) (.lf 15823551 21661549)) (.spT (.lf 13523282 18527502) (.lf 15808038 21615009))) (.lf 24781542 34036807)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_69_p15 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13578399 18494787) (.lf 15800319 21580787)) (.spT (.lf 13503414 18435793) (.lf 15784813 21518764))) (.lf 24769442 33934497)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_69 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14210754 20215113) (.lf 16368742 23300237)) (.spT (.lf 14180934 20170243) (.lf 16352789 23268330))) (.lf 20704107 29462723)) (.spT (.spT (.lf 14185154 20137669) (.lf 16320896 23261591)) (.lf 20683908 29402126))) (.spT (.spC (.spT (.lf 14146356 20063202) (.lf 16312915 23153735)) (.spT (.lf 14132555 20002557) (.lf 16297000 23090074))) (.lf 20653624 29301194))) (.spC (.spT (.spC (.spT (.lf 14111866 19941682) (.lf 16273143 23024680)) (.spT (.lf 14091205 19850923) (.lf 16249317 22961144))) (.lf 20613324 29160145)) (.spT (.spC (.spT (.lf 14014045 19786948) (.lf 16233464 22894134)) (.spT (.lf 14000346 19726511) (.lf 16217596 22830660))) (.lf 20593214 29039481)))) (.spC (.spC (.spT (.spC (.spT (.lf 13973108 19672026) (.lf 16186044 22770136)) (.spT (.lf 13959436 19611707) (.lf 16170206 22706786))) (.lf 20553149 28919365)) (.spT (.spC (.spT (.lf 13938974 19565171) (.lf 16146504 22655713)) (.spT (.lf 13932145 19519219) (.lf 16138593 22608246))) (.lf 20533078 28798937))) (.spC (.spT (.spC (.spT (.lf 13888842 19443202) (.lf 16088433 22522628)) (.spT (.lf 13888842 19396251) (.lf 16088433 22475678))) (.lf 20513065 28678802)) (.spT (.spC (.spT (.lf 13861742 19341146) (.lf 16057041 22414564)) (.spT (.lf 13848258 19281657) (.lf 16041421 22352085))) (.lf 20473040 28558725))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13834747 19237942) (.lf 16025770 22305375)) (.spT (.lf 13821276 19178511) (.lf 16010166 22242957))) (.lf 24927173 34690939)) (.spT (.spC (.spT (.lf 13745300 19114500) (.lf 15994531 22175953)) (.spT (.lf 13731903 19047302) (.lf 15978942 22136980))) (.lf 24902830 34565011))) (.spC (.spT (.spC (.spT (.lf 13711788 18996996) (.lf 15955535 22082148)) (.spT (.lf 13698404 18945498) (.lf 15939961 22027639))) (.lf 24878487 34459096)) (.spT (.spC (.spT (.lf 13685040 18868385) (.lf 15924410 21978622)) (.spT (.lf 13671669 18816968) (.lf 15908851 21924166))) (.lf 24854216 34343494)))) (.spC (.spC (.spT (.spC (.spT (.lf 13651665 18769012) (.lf 15885574 21871663)) (.spT (.lf 13607311 18717645) (.lf 15870030 21817260))) (.lf 24829991 34247799)) (.spT (.spC (.spT (.lf 13594023 18673855) (.lf 15854532 21770444)) (.spT (.lf 13580708 18622539) (.lf 15839004 21716094))) (.lf 24805743 34142258))) (.spC (.spT (.spC (.spT (.lf 13536553 18571011) (.lf 15823551 21661549)) (.spT (.lf 13523282 18527502) (.lf 15808038 21615009))) (.lf 24781542 34036807)) (.spT (.spC (.spT (.lf 13578399 18494787) (.lf 15800319 21580787)) (.spT (.lf 13503414 18435793) (.lf 15784813 21518764))) (.lf 24769442 33934497)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p0 c4_B13_sub_69_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p2 c4_B13_sub_69_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p4 c4_B13_sub_69_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p6 c4_B13_sub_69_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p8 c4_B13_sub_69_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p10 c4_B13_sub_69_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p12 c4_B13_sub_69_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B13_sub_69_p14 c4_B13_sub_69_p15))))

private theorem c4_B13_sub_70_p0 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13545540 18392910) (.lf 15762082 21471442)) (.spT (.lf 13532221 18349441) (.lf 15746584 21424946))) (.lf 24758093 33834990)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p1 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13418784 18299668) (.lf 15757838 21377370)) (.spT (.lf 13454112 18259670) (.lf 15727181 21331385))) (.lf 24892466 33749593)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p2 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13441002 18217851) (.lf 15711856 21286573)) (.spT (.lf 13373104 18112040) (.lf 15704195 21240610))) (.lf 24880336 33647504)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p3 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13360054 18069524) (.lf 15688870 21195041)) (.spT (.lf 13408238 18026633) (.lf 15673557 21149100))) (.lf 24868187 33565250)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p4 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13340499 18049189) (.lf 15665907 21108936)) (.spT (.lf 13327465 18006259) (.lf 15650601 21063017))) (.lf 24856050 33473108)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p5 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13314447 17963765) (.lf 15635313 21017537)) (.spT (.lf 13301419 17920857) (.lf 15620015 20971641))) (.lf 24843919 33390974)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p6 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13294924 17770159) (.lf 15612388 20941426)) (.spT (.lf 13281902 17727392) (.lf 15597097 20895552))) (.lf 24831789 33308820)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p7 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13281902 17800744) (.lf 15597097 20847052)) (.spT (.lf 13255860 17639230) (.lf 15566514 20801179))) (.lf 24831789 33229738)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p8 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13262427 17607743) (.lf 15574227 20771258)) (.spT (.lf 13249412 17564996) (.lf 15558943 20725406))) (.lf 24819711 33147921)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p9 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13250830 17528209) (.lf 15560608 20688957)) (.spT (.lf 13237953 17501036) (.lf 15545486 20658713))) (.lf 24965608 33223917)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p10 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13212198 17453172) (.lf 15515242 20604706)) (.spT (.lf 13212198 17422928) (.lf 15515242 20574462))) (.lf 24965608 33154788)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p11 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13151591 17384043) (.lf 15515242 20535576)) (.spT (.lf 13138773 17402296) (.lf 15500119 20490210))) (.lf 24965608 33085658)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p12 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13132364 17315441) (.lf 15492558 20462367)) (.spT (.lf 13125955 17279172) (.lf 15484997 20424562))) (.lf 24965608 32937610)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p13 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13119549 17244902) (.lf 15477440 20388757)) (.spT (.lf 13106737 17202628) (.lf 15462325 20343413))) (.lf 24953424 32865469)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p14 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13076537 17171319) (.lf 15462325 20312104)) (.spT (.lf 13093925 17136602) (.lf 15447211 20274317))) (.lf 24953424 32796373)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_70_p15 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13063754 17105293) (.lf 15447211 20243008)) (.spT (.lf 13050972 17070577) (.lf 15432096 20205221))) (.lf 24953424 32727277)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_70 :
    evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13545540 18392910) (.lf 15762082 21471442)) (.spT (.lf 13532221 18349441) (.lf 15746584 21424946))) (.lf 24758093 33834990)) (.spT (.spC (.spT (.lf 13418784 18299668) (.lf 15757838 21377370)) (.spT (.lf 13454112 18259670) (.lf 15727181 21331385))) (.lf 24892466 33749593))) (.spC (.spT (.spC (.spT (.lf 13441002 18217851) (.lf 15711856 21286573)) (.spT (.lf 13373104 18112040) (.lf 15704195 21240610))) (.lf 24880336 33647504)) (.spT (.spC (.spT (.lf 13360054 18069524) (.lf 15688870 21195041)) (.spT (.lf 13408238 18026633) (.lf 15673557 21149100))) (.lf 24868187 33565250)))) (.spC (.spC (.spT (.spC (.spT (.lf 13340499 18049189) (.lf 15665907 21108936)) (.spT (.lf 13327465 18006259) (.lf 15650601 21063017))) (.lf 24856050 33473108)) (.spT (.spC (.spT (.lf 13314447 17963765) (.lf 15635313 21017537)) (.spT (.lf 13301419 17920857) (.lf 15620015 20971641))) (.lf 24843919 33390974))) (.spC (.spT (.spC (.spT (.lf 13294924 17770159) (.lf 15612388 20941426)) (.spT (.lf 13281902 17727392) (.lf 15597097 20895552))) (.lf 24831789 33308820)) (.spT (.spC (.spT (.lf 13281902 17800744) (.lf 15597097 20847052)) (.spT (.lf 13255860 17639230) (.lf 15566514 20801179))) (.lf 24831789 33229738))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13262427 17607743) (.lf 15574227 20771258)) (.spT (.lf 13249412 17564996) (.lf 15558943 20725406))) (.lf 24819711 33147921)) (.spT (.spC (.spT (.lf 13250830 17528209) (.lf 15560608 20688957)) (.spT (.lf 13237953 17501036) (.lf 15545486 20658713))) (.lf 24965608 33223917))) (.spC (.spT (.spC (.spT (.lf 13212198 17453172) (.lf 15515242 20604706)) (.spT (.lf 13212198 17422928) (.lf 15515242 20574462))) (.lf 24965608 33154788)) (.spT (.spC (.spT (.lf 13151591 17384043) (.lf 15515242 20535576)) (.spT (.lf 13138773 17402296) (.lf 15500119 20490210))) (.lf 24965608 33085658)))) (.spC (.spC (.spT (.spC (.spT (.lf 13132364 17315441) (.lf 15492558 20462367)) (.spT (.lf 13125955 17279172) (.lf 15484997 20424562))) (.lf 24965608 32937610)) (.spT (.spC (.spT (.lf 13119549 17244902) (.lf 15477440 20388757)) (.spT (.lf 13106737 17202628) (.lf 15462325 20343413))) (.lf 24953424 32865469))) (.spC (.spT (.spC (.spT (.lf 13076537 17171319) (.lf 15462325 20312104)) (.spT (.lf 13093925 17136602) (.lf 15447211 20274317))) (.lf 24953424 32796373)) (.spT (.spC (.spT (.lf 13063754 17105293) (.lf 15447211 20243008)) (.spT (.lf 13050972 17070577) (.lf 15432096 20205221))) (.lf 24953424 32727277)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p0 c4_B13_sub_70_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p2 c4_B13_sub_70_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p4 c4_B13_sub_70_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p6 c4_B13_sub_70_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p8 c4_B13_sub_70_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p10 c4_B13_sub_70_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p12 c4_B13_sub_70_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B13_sub_70_p14 c4_B13_sub_70_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14210754 20215113) (.lf 16368742 23300237)) (.spT (.lf 14180934 20170243) (.lf 16352789 23268330))) (.lf 20704107 29462723)) (.spT (.spT (.lf 14185154 20137669) (.lf 16320896 23261591)) (.lf 20683908 29402126))) (.spT (.spC (.spT (.lf 14146356 20063202) (.lf 16312915 23153735)) (.spT (.lf 14132555 20002557) (.lf 16297000 23090074))) (.lf 20653624 29301194))) (.spC (.spT (.spC (.spT (.lf 14111866 19941682) (.lf 16273143 23024680)) (.spT (.lf 14091205 19850923) (.lf 16249317 22961144))) (.lf 20613324 29160145)) (.spT (.spC (.spT (.lf 14014045 19786948) (.lf 16233464 22894134)) (.spT (.lf 14000346 19726511) (.lf 16217596 22830660))) (.lf 20593214 29039481)))) (.spC (.spC (.spT (.spC (.spT (.lf 13973108 19672026) (.lf 16186044 22770136)) (.spT (.lf 13959436 19611707) (.lf 16170206 22706786))) (.lf 20553149 28919365)) (.spT (.spC (.spT (.lf 13938974 19565171) (.lf 16146504 22655713)) (.spT (.lf 13932145 19519219) (.lf 16138593 22608246))) (.lf 20533078 28798937))) (.spC (.spT (.spC (.spT (.lf 13888842 19443202) (.lf 16088433 22522628)) (.spT (.lf 13888842 19396251) (.lf 16088433 22475678))) (.lf 20513065 28678802)) (.spT (.spC (.spT (.lf 13861742 19341146) (.lf 16057041 22414564)) (.spT (.lf 13848258 19281657) (.lf 16041421 22352085))) (.lf 20473040 28558725))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13834747 19237942) (.lf 16025770 22305375)) (.spT (.lf 13821276 19178511) (.lf 16010166 22242957))) (.lf 24927173 34690939)) (.spT (.spC (.spT (.lf 13745300 19114500) (.lf 15994531 22175953)) (.spT (.lf 13731903 19047302) (.lf 15978942 22136980))) (.lf 24902830 34565011))) (.spC (.spT (.spC (.spT (.lf 13711788 18996996) (.lf 15955535 22082148)) (.spT (.lf 13698404 18945498) (.lf 15939961 22027639))) (.lf 24878487 34459096)) (.spT (.spC (.spT (.lf 13685040 18868385) (.lf 15924410 21978622)) (.spT (.lf 13671669 18816968) (.lf 15908851 21924166))) (.lf 24854216 34343494)))) (.spC (.spC (.spT (.spC (.spT (.lf 13651665 18769012) (.lf 15885574 21871663)) (.spT (.lf 13607311 18717645) (.lf 15870030 21817260))) (.lf 24829991 34247799)) (.spT (.spC (.spT (.lf 13594023 18673855) (.lf 15854532 21770444)) (.spT (.lf 13580708 18622539) (.lf 15839004 21716094))) (.lf 24805743 34142258))) (.spC (.spT (.spC (.spT (.lf 13536553 18571011) (.lf 15823551 21661549)) (.spT (.lf 13523282 18527502) (.lf 15808038 21615009))) (.lf 24781542 34036807)) (.spT (.spC (.spT (.lf 13578399 18494787) (.lf 15800319 21580787)) (.spT (.lf 13503414 18435793) (.lf 15784813 21518764))) (.lf 24769442 33934497)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13545540 18392910) (.lf 15762082 21471442)) (.spT (.lf 13532221 18349441) (.lf 15746584 21424946))) (.lf 24758093 33834990)) (.spT (.spC (.spT (.lf 13418784 18299668) (.lf 15757838 21377370)) (.spT (.lf 13454112 18259670) (.lf 15727181 21331385))) (.lf 24892466 33749593))) (.spC (.spT (.spC (.spT (.lf 13441002 18217851) (.lf 15711856 21286573)) (.spT (.lf 13373104 18112040) (.lf 15704195 21240610))) (.lf 24880336 33647504)) (.spT (.spC (.spT (.lf 13360054 18069524) (.lf 15688870 21195041)) (.spT (.lf 13408238 18026633) (.lf 15673557 21149100))) (.lf 24868187 33565250)))) (.spC (.spC (.spT (.spC (.spT (.lf 13340499 18049189) (.lf 15665907 21108936)) (.spT (.lf 13327465 18006259) (.lf 15650601 21063017))) (.lf 24856050 33473108)) (.spT (.spC (.spT (.lf 13314447 17963765) (.lf 15635313 21017537)) (.spT (.lf 13301419 17920857) (.lf 15620015 20971641))) (.lf 24843919 33390974))) (.spC (.spT (.spC (.spT (.lf 13294924 17770159) (.lf 15612388 20941426)) (.spT (.lf 13281902 17727392) (.lf 15597097 20895552))) (.lf 24831789 33308820)) (.spT (.spC (.spT (.lf 13281902 17800744) (.lf 15597097 20847052)) (.spT (.lf 13255860 17639230) (.lf 15566514 20801179))) (.lf 24831789 33229738))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13262427 17607743) (.lf 15574227 20771258)) (.spT (.lf 13249412 17564996) (.lf 15558943 20725406))) (.lf 24819711 33147921)) (.spT (.spC (.spT (.lf 13250830 17528209) (.lf 15560608 20688957)) (.spT (.lf 13237953 17501036) (.lf 15545486 20658713))) (.lf 24965608 33223917))) (.spC (.spT (.spC (.spT (.lf 13212198 17453172) (.lf 15515242 20604706)) (.spT (.lf 13212198 17422928) (.lf 15515242 20574462))) (.lf 24965608 33154788)) (.spT (.spC (.spT (.lf 13151591 17384043) (.lf 15515242 20535576)) (.spT (.lf 13138773 17402296) (.lf 15500119 20490210))) (.lf 24965608 33085658)))) (.spC (.spC (.spT (.spC (.spT (.lf 13132364 17315441) (.lf 15492558 20462367)) (.spT (.lf 13125955 17279172) (.lf 15484997 20424562))) (.lf 24965608 32937610)) (.spT (.spC (.spT (.lf 13119549 17244902) (.lf 15477440 20388757)) (.spT (.lf 13106737 17202628) (.lf 15462325 20343413))) (.lf 24953424 32865469))) (.spC (.spT (.spC (.spT (.lf 13076537 17171319) (.lf 15462325 20312104)) (.spT (.lf 13093925 17136602) (.lf 15447211 20274317))) (.lf 24953424 32796373)) (.spT (.spC (.spT (.lf 13063754 17105293) (.lf 15447211 20243008)) (.spT (.lf 13050972 17070577) (.lf 15432096 20205221))) (.lf 24953424 32727277)))))) = true) :=
  ⟨c4_B13_sub_69, c4_B13_sub_70⟩
