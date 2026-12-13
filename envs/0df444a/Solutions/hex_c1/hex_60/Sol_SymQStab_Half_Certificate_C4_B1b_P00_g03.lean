-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:24.593963+00:00
-- url     : https://prove2.me/submissions/30f3c1cd-18a9-44ae-bf09-16a070ce3e07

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_8_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 51871435 59568477) (.lf 51871435 59568477)) (.lf 59547477 68407556)) (.spT (.lf 55220659 55220659) (.lf 59199585 67943700))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 54843143 54843143) (.lf 58853720 67540191)) (.spT (.lf 54492437 54492437) (.lf 58567188 67139046))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 54166114 54166114) (.lf 58284518 66800174)) (.spT (.lf 53862028 53862028) (.lf 58000757 66459661))) (.spC (.spT (.lf 53578274 53578274) (.lf 57774631 66148849)) (.spT (.lf 53313155 53313155) (.lf 57549389 65839141)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53065155 53065155) (.lf 57327162 65563418)) (.spT (.lf 52832917 52832917) (.lf 57103665 65284046))) (.spC (.spT (.lf 52615218 52615218) (.lf 56936572 65061310)) (.spT (.lf 52410959 52410959) (.lf 56797770 64839227)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52219144 52219144) (.lf 56605075 64646693)) (.spT (.lf 52038875 52038875) (.lf 56494626 64425795))) (.spC (.spT (.lf 51869334 51869334) (.lf 56329222 64232940)) (.spT (.lf 51709777 51709777) (.lf 56219312 64068074)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51559525 51559525) (.lf 56071127 63894810)) (.spT (.lf 51417961 51417961) (.lf 55961720 63730700))) (.spC (.spT (.lf 51284516 51284516) (.lf 55852526 63621506)) (.spT (.lf 51158671 51158671) (.lf 55770791 63458035)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51039948 51039948) (.lf 55662367 63322551)) (.spT (.lf 50927908 50927908) (.lf 55580870 63213889))) (.spC (.spT (.lf 50822146 50822146) (.lf 55499453 63105279)) (.spT (.lf 50722287 50722287) (.lf 55418194 62996935)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50627987 50627987) (.lf 55363648 62888321)) (.spT (.lf 50538925 50538925) (.lf 55282628 62780294))) (.spC (.spT (.lf 50454804 50454804) (.lf 55228668 62699354)) (.spT (.lf 50375349 50375349) (.lf 55174760 62618492)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_8_p8 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50300304 50300304) (.lf 55120904 62537656)) (.spT (.lf 50229430 50229430) (.lf 55067101 62456952))) (.spC (.spT (.lf 50162506 50162506) (.lf 55013377 62376366)) (.spT (.lf 50099324 50099324) (.lf 54986515 62322642)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_8 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 51871435 59568477) (.lf 51871435 59568477)) (.lf 59547477 68407556)) (.spT (.lf 55220659 55220659) (.lf 59199585 67943700))) (.spC (.spT (.lf 54843143 54843143) (.lf 58853720 67540191)) (.spT (.lf 54492437 54492437) (.lf 58567188 67139046)))) (.spC (.spC (.spT (.lf 54166114 54166114) (.lf 58284518 66800174)) (.spT (.lf 53862028 53862028) (.lf 58000757 66459661))) (.spC (.spT (.lf 53578274 53578274) (.lf 57774631 66148849)) (.spT (.lf 53313155 53313155) (.lf 57549389 65839141))))) (.spC (.spC (.spC (.spT (.lf 53065155 53065155) (.lf 57327162 65563418)) (.spT (.lf 52832917 52832917) (.lf 57103665 65284046))) (.spC (.spT (.lf 52615218 52615218) (.lf 56936572 65061310)) (.spT (.lf 52410959 52410959) (.lf 56797770 64839227)))) (.spC (.spC (.spT (.lf 52219144 52219144) (.lf 56605075 64646693)) (.spT (.lf 52038875 52038875) (.lf 56494626 64425795))) (.spC (.spT (.lf 51869334 51869334) (.lf 56329222 64232940)) (.spT (.lf 51709777 51709777) (.lf 56219312 64068074)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51559525 51559525) (.lf 56071127 63894810)) (.spT (.lf 51417961 51417961) (.lf 55961720 63730700))) (.spC (.spT (.lf 51284516 51284516) (.lf 55852526 63621506)) (.spT (.lf 51158671 51158671) (.lf 55770791 63458035)))) (.spC (.spC (.spT (.lf 51039948 51039948) (.lf 55662367 63322551)) (.spT (.lf 50927908 50927908) (.lf 55580870 63213889))) (.spC (.spT (.lf 50822146 50822146) (.lf 55499453 63105279)) (.spT (.lf 50722287 50722287) (.lf 55418194 62996935))))) (.spC (.spC (.spC (.spT (.lf 50627987 50627987) (.lf 55363648 62888321)) (.spT (.lf 50538925 50538925) (.lf 55282628 62780294))) (.spC (.spT (.lf 50454804 50454804) (.lf 55228668 62699354)) (.spT (.lf 50375349 50375349) (.lf 55174760 62618492)))) (.spC (.spC (.spT (.lf 50300304 50300304) (.lf 55120904 62537656)) (.spT (.lf 50229430 50229430) (.lf 55067101 62456952))) (.spC (.spT (.lf 50162506 50162506) (.lf 55013377 62376366)) (.spT (.lf 50099324 50099324) (.lf 54986515 62322642))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B1b_sub_8_p0 c4_B1b_sub_8_p1) c4_B1b_sub_8_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B1b_sub_8_p3 c4_B1b_sub_8_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B1b_sub_8_p5 c4_B1b_sub_8_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B1b_sub_8_p7 c4_B1b_sub_8_p8)))

private theorem c4_B1b_sub_9_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 89920963 104416612) (.lf 89920963 104416612)) (.lf 105113089 122482924)) (.spT (.lf 96204047 96204047) (.lf 104498991 121561777))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_9_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 95597390 95597390) (.lf 103991218 120850696)) (.spT (.lf 95086181 95086181) (.lf 103585794 120242560))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_9_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 94654704 94654704) (.lf 103285160 119741274)) (.spT (.lf 94290415 94290415) (.lf 103083628 119338210))) (.spC (.spT (.lf 93983191 93983191) (.lf 102832694 118987001)) (.spT (.lf 93724774 93724774) (.lf 102682134 118635693)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_9_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 93508367 93508367) (.lf 102536011 118441767)) (.spT (.lf 93328328 93328328) (.lf 102485969 118241599))) (.spC (.spT (.lf 93179937 93179937) (.lf 102385983 118041724)) (.spT (.lf 93059219 93059219) (.lf 102335990 117891744)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_9_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 92962801 92962801) (.lf 102335990 117791709)) (.spT (.lf 92887810 92887810) (.lf 102335990 117741740))) (.spC (.spT (.lf 92831779 92831779) (.lf 102335990 117641803)) (.spT (.lf 92792583 92792583) (.lf 102385958 117591834)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_9 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 89920963 104416612) (.lf 89920963 104416612)) (.lf 105113089 122482924)) (.spT (.lf 96204047 96204047) (.lf 104498991 121561777))) (.spC (.spT (.lf 95597390 95597390) (.lf 103991218 120850696)) (.spT (.lf 95086181 95086181) (.lf 103585794 120242560)))) (.spC (.spC (.spT (.lf 94654704 94654704) (.lf 103285160 119741274)) (.spT (.lf 94290415 94290415) (.lf 103083628 119338210))) (.spC (.spT (.lf 93983191 93983191) (.lf 102832694 118987001)) (.spT (.lf 93724774 93724774) (.lf 102682134 118635693))))) (.spC (.spC (.spC (.spT (.lf 93508367 93508367) (.lf 102536011 118441767)) (.spT (.lf 93328328 93328328) (.lf 102485969 118241599))) (.spC (.spT (.lf 93179937 93179937) (.lf 102385983 118041724)) (.spT (.lf 93059219 93059219) (.lf 102335990 117891744)))) (.spC (.spC (.spT (.lf 92962801 92962801) (.lf 102335990 117791709)) (.spT (.lf 92887810 92887810) (.lf 102335990 117741740))) (.spC (.spT (.lf 92831779 92831779) (.lf 102335990 117641803)) (.spT (.lf 92792583 92792583) (.lf 102385958 117591834)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B1b_sub_9_p0 c4_B1b_sub_9_p1) c4_B1b_sub_9_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B1b_sub_9_p3 c4_B1b_sub_9_p4))

private theorem c4_B1b_sub_10_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 164943317 195811467) (.lf 164943317 195811467)) (.spC (.lf 223471590 271062105) (.lf 223471590 271062105))) (.spT (.lf 178557326 178557326) (.lf 194018538 231634309))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_10_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 177949886 177949886) (.lf 193734977 230783489)) (.spT (.lf 177639385 177639385) (.lf 193734977 230310503))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_10_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 177541833 177541833) (.lf 193922694 230120939)) (.spT (.lf 177600494 177600494) (.lf 194301820 230120939))) (.spC (.spT (.lf 177775842 177775842) (.lf 194680945 230215813)) (.spT (.lf 178039618 178039618) (.lf 195252416 230501548)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_10 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 164943317 195811467) (.lf 164943317 195811467)) (.spC (.lf 223471590 271062105) (.lf 223471590 271062105))) (.spT (.lf 178557326 178557326) (.lf 194018538 231634309))) (.spC (.spT (.lf 177949886 177949886) (.lf 193734977 230783489)) (.spT (.lf 177639385 177639385) (.lf 193734977 230310503)))) (.spC (.spC (.spT (.lf 177541833 177541833) (.lf 193922694 230120939)) (.spT (.lf 177600494 177600494) (.lf 194301820 230120939))) (.spC (.spT (.lf 177775842 177775842) (.lf 194680945 230215813)) (.spT (.lf 178039618 178039618) (.lf 195252416 230501548))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B1b_sub_10_p0 c4_B1b_sub_10_p1) c4_B1b_sub_10_p2)

private theorem c4_B1b_sub_11_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 311020642 386273716) (.lf 311020642 386273716)) (.lf 367765747 465285888)) (.spT (.spC (.lf 311213217 384061909) (.lf 311213217 384061909)) (.lf 368845294 464026417))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_11_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 313188402 384816145) (.lf 371186254 464563192)) (.spT (.lf 315490129 385866841) (.lf 373914227 466199976))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_11 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 311020642 386273716) (.lf 311020642 386273716)) (.lf 367765747 465285888)) (.spT (.spC (.lf 311213217 384061909) (.lf 311213217 384061909)) (.lf 368845294 464026417))) (.spC (.spT (.lf 313188402 384816145) (.lf 371186254 464563192)) (.spT (.lf 315490129 385866841) (.lf 373914227 466199976)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B1b_sub_11_p0 c4_B1b_sub_11_p1)

theorem c4_B1b_sub_12 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 586462041 799664927) (.lf 586462041 799664927)) (.lf 695066123 978861662)) (.spT (.spC (.lf 599035422 804215930) (.lf 599035422 804215930)) (.lf 706696166 983650503))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_13 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1108465390 1781802905) (.lf 1108465390 1781802905)) (.lf 1289850636 2235266019)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 51871435 59568477) (.lf 51871435 59568477)) (.lf 59547477 68407556)) (.spT (.lf 55220659 55220659) (.lf 59199585 67943700))) (.spC (.spT (.lf 54843143 54843143) (.lf 58853720 67540191)) (.spT (.lf 54492437 54492437) (.lf 58567188 67139046)))) (.spC (.spC (.spT (.lf 54166114 54166114) (.lf 58284518 66800174)) (.spT (.lf 53862028 53862028) (.lf 58000757 66459661))) (.spC (.spT (.lf 53578274 53578274) (.lf 57774631 66148849)) (.spT (.lf 53313155 53313155) (.lf 57549389 65839141))))) (.spC (.spC (.spC (.spT (.lf 53065155 53065155) (.lf 57327162 65563418)) (.spT (.lf 52832917 52832917) (.lf 57103665 65284046))) (.spC (.spT (.lf 52615218 52615218) (.lf 56936572 65061310)) (.spT (.lf 52410959 52410959) (.lf 56797770 64839227)))) (.spC (.spC (.spT (.lf 52219144 52219144) (.lf 56605075 64646693)) (.spT (.lf 52038875 52038875) (.lf 56494626 64425795))) (.spC (.spT (.lf 51869334 51869334) (.lf 56329222 64232940)) (.spT (.lf 51709777 51709777) (.lf 56219312 64068074)))))) (.spC (.spC (.spC (.spC (.spT (.lf 51559525 51559525) (.lf 56071127 63894810)) (.spT (.lf 51417961 51417961) (.lf 55961720 63730700))) (.spC (.spT (.lf 51284516 51284516) (.lf 55852526 63621506)) (.spT (.lf 51158671 51158671) (.lf 55770791 63458035)))) (.spC (.spC (.spT (.lf 51039948 51039948) (.lf 55662367 63322551)) (.spT (.lf 50927908 50927908) (.lf 55580870 63213889))) (.spC (.spT (.lf 50822146 50822146) (.lf 55499453 63105279)) (.spT (.lf 50722287 50722287) (.lf 55418194 62996935))))) (.spC (.spC (.spC (.spT (.lf 50627987 50627987) (.lf 55363648 62888321)) (.spT (.lf 50538925 50538925) (.lf 55282628 62780294))) (.spC (.spT (.lf 50454804 50454804) (.lf 55228668 62699354)) (.spT (.lf 50375349 50375349) (.lf 55174760 62618492)))) (.spC (.spC (.spT (.lf 50300304 50300304) (.lf 55120904 62537656)) (.spT (.lf 50229430 50229430) (.lf 55067101 62456952))) (.spC (.spT (.lf 50162506 50162506) (.lf 55013377 62376366)) (.spT (.lf 50099324 50099324) (.lf 54986515 62322642))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 89920963 104416612) (.lf 89920963 104416612)) (.lf 105113089 122482924)) (.spT (.lf 96204047 96204047) (.lf 104498991 121561777))) (.spC (.spT (.lf 95597390 95597390) (.lf 103991218 120850696)) (.spT (.lf 95086181 95086181) (.lf 103585794 120242560)))) (.spC (.spC (.spT (.lf 94654704 94654704) (.lf 103285160 119741274)) (.spT (.lf 94290415 94290415) (.lf 103083628 119338210))) (.spC (.spT (.lf 93983191 93983191) (.lf 102832694 118987001)) (.spT (.lf 93724774 93724774) (.lf 102682134 118635693))))) (.spC (.spC (.spC (.spT (.lf 93508367 93508367) (.lf 102536011 118441767)) (.spT (.lf 93328328 93328328) (.lf 102485969 118241599))) (.spC (.spT (.lf 93179937 93179937) (.lf 102385983 118041724)) (.spT (.lf 93059219 93059219) (.lf 102335990 117891744)))) (.spC (.spC (.spT (.lf 92962801 92962801) (.lf 102335990 117791709)) (.spT (.lf 92887810 92887810) (.lf 102335990 117741740))) (.spC (.spT (.lf 92831779 92831779) (.lf 102335990 117641803)) (.spT (.lf 92792583 92792583) (.lf 102385958 117591834)))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 164943317 195811467) (.lf 164943317 195811467)) (.spC (.lf 223471590 271062105) (.lf 223471590 271062105))) (.spT (.lf 178557326 178557326) (.lf 194018538 231634309))) (.spC (.spT (.lf 177949886 177949886) (.lf 193734977 230783489)) (.spT (.lf 177639385 177639385) (.lf 193734977 230310503)))) (.spC (.spC (.spT (.lf 177541833 177541833) (.lf 193922694 230120939)) (.spT (.lf 177600494 177600494) (.lf 194301820 230120939))) (.spC (.spT (.lf 177775842 177775842) (.lf 194680945 230215813)) (.spT (.lf 178039618 178039618) (.lf 195252416 230501548))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 311020642 386273716) (.lf 311020642 386273716)) (.lf 367765747 465285888)) (.spT (.spC (.lf 311213217 384061909) (.lf 311213217 384061909)) (.lf 368845294 464026417))) (.spC (.spT (.lf 313188402 384816145) (.lf 371186254 464563192)) (.spT (.lf 315490129 385866841) (.lf 373914227 466199976)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 586462041 799664927) (.lf 586462041 799664927)) (.lf 695066123 978861662)) (.spT (.spC (.lf 599035422 804215930) (.lf 599035422 804215930)) (.lf 706696166 983650503))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1108465390 1781802905) (.lf 1108465390 1781802905)) (.lf 1289850636 2235266019)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B1b_sub_8, c4_B1b_sub_9, c4_B1b_sub_10, c4_B1b_sub_11, c4_B1b_sub_12, c4_B1b_sub_13, c4_B1b_bot_s0_2⟩
