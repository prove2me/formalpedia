-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:09.659728+00:00
-- url     : https://prove2.me/submissions/dae5dccd-b8a8-445f-ae64-09c0b8251e84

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

private theorem c4_B1b_sub_41_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 34002482 34002482) (.lf 36864667 40673289)) (.spT (.lf 33949889 33949889) (.lf 36810718 40619341))) (.spC (.spT (.lf 33898868 33898868) (.lf 36774788 40565463)) (.spT (.lf 33849370 33849370) (.lf 36738892 40511620)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33801346 33801346) (.lf 36703015 40475689)) (.spT (.lf 33754753 33754753) (.lf 36667189 40421951))) (.spC (.spT (.lf 33709546 33709546) (.lf 36649277 40386135)) (.spT (.lf 33665684 33665684) (.lf 36613504 40332476)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33623126 33623126) (.lf 36577939 40296928)) (.spT (.lf 33581834 33581834) (.lf 36560088 40261225))) (.spC (.spT (.lf 33541771 33541771) (.lf 36524411 40225557)) (.spT (.lf 33502900 33502900) (.lf 36506585 40189906)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33465189 33465189) (.lf 36470925 40136421)) (.spT (.lf 33428602 33428602) (.lf 36453126 40100822))) (.spC (.spT (.lf 33393109 33393109) (.lf 36417545 40065249)) (.spT (.lf 33358679 33358679) (.lf 36399763 40047467)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33325283 33325283) (.lf 36382446 40012645)) (.spT (.lf 33292890 33292890) (.lf 36364690 39977133))) (.spC (.spT (.lf 33261475 33261475) (.lf 36329195 39941647)) (.spT (.lf 33231011 33231011) (.lf 36329195 39923899)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33201471 33201471) (.lf 36293735 39888439)) (.spT (.lf 33172832 33172832) (.lf 36293735 39870726))) (.spC (.spT (.lf 33145069 33145069) (.lf 36258309 39835291)) (.spT (.lf 33118159 33118159) (.lf 36258309 39817587)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 33092080 33092080) (.lf 36240674 39782299)) (.spT (.lf 33066811 33066811) (.lf 36222987 39764612))) (.spC (.spT (.lf 33042330 33042330) (.lf 36205308 39746943)) (.spT (.lf 33018618 33018618) (.lf 36187630 39711586)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_41_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 32995655 32995655) (.lf 36187613 39693873)) (.spT (.lf 32973422 32973422) (.lf 36169952 39676212))) (.spC (.spT (.lf 32951900 32951900) (.lf 36152291 39658551)) (.spT (.lf 32931074 32931074) (.lf 36152291 39640898)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_41 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34002482 34002482) (.lf 36864667 40673289)) (.spT (.lf 33949889 33949889) (.lf 36810718 40619341))) (.spC (.spT (.lf 33898868 33898868) (.lf 36774788 40565463)) (.spT (.lf 33849370 33849370) (.lf 36738892 40511620)))) (.spC (.spC (.spT (.lf 33801346 33801346) (.lf 36703015 40475689)) (.spT (.lf 33754753 33754753) (.lf 36667189 40421951))) (.spC (.spT (.lf 33709546 33709546) (.lf 36649277 40386135)) (.spT (.lf 33665684 33665684) (.lf 36613504 40332476))))) (.spC (.spC (.spC (.spT (.lf 33623126 33623126) (.lf 36577939 40296928)) (.spT (.lf 33581834 33581834) (.lf 36560088 40261225))) (.spC (.spT (.lf 33541771 33541771) (.lf 36524411 40225557)) (.spT (.lf 33502900 33502900) (.lf 36506585 40189906)))) (.spC (.spC (.spT (.lf 33465189 33465189) (.lf 36470925 40136421)) (.spT (.lf 33428602 33428602) (.lf 36453126 40100822))) (.spC (.spT (.lf 33393109 33393109) (.lf 36417545 40065249)) (.spT (.lf 33358679 33358679) (.lf 36399763 40047467)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33325283 33325283) (.lf 36382446 40012645)) (.spT (.lf 33292890 33292890) (.lf 36364690 39977133))) (.spC (.spT (.lf 33261475 33261475) (.lf 36329195 39941647)) (.spT (.lf 33231011 33231011) (.lf 36329195 39923899)))) (.spC (.spC (.spT (.lf 33201471 33201471) (.lf 36293735 39888439)) (.spT (.lf 33172832 33172832) (.lf 36293735 39870726))) (.spC (.spT (.lf 33145069 33145069) (.lf 36258309 39835291)) (.spT (.lf 33118159 33118159) (.lf 36258309 39817587))))) (.spC (.spC (.spC (.spT (.lf 33092080 33092080) (.lf 36240674 39782299)) (.spT (.lf 33066811 33066811) (.lf 36222987 39764612))) (.spC (.spT (.lf 33042330 33042330) (.lf 36205308 39746943)) (.spT (.lf 33018618 33018618) (.lf 36187630 39711586)))) (.spC (.spC (.spT (.lf 32995655 32995655) (.lf 36187613 39693873)) (.spT (.lf 32973422 32973422) (.lf 36169952 39676212))) (.spC (.spT (.lf 32951900 32951900) (.lf 36152291 39658551)) (.spT (.lf 32931074 32931074) (.lf 36152291 39640898))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) c4_B1b_sub_41_p0 c4_B1b_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) c4_B1b_sub_41_p2 c4_B1b_sub_41_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) c4_B1b_sub_41_p4 c4_B1b_sub_41_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) c4_B1b_sub_41_p6 c4_B1b_sub_41_p7)))

private theorem c4_B1b_sub_42_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59642489 59642489) (.lf 64821052 72633982)) (.spT (.lf 59438398 59438398) (.lf 64694572 72444262))) (.spC (.spT (.lf 59253353 59253353) (.lf 64568339 72254788)) (.spT (.lf 59085644 59085644) (.lf 64473848 72065808)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58933753 58933753) (.lf 64379542 71908537)) (.spT (.lf 58796330 58796330) (.lf 64285328 71782919))) (.spC (.spT (.lf 58672170 58672170) (.lf 64222580 71657392)) (.spT (.lf 58560193 58560193) (.lf 64159893 71563362)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58459430 58459430) (.lf 64129480 71470796)) (.spT (.lf 58369008 58369008) (.lf 64066884 71376902))) (.spC (.spT (.lf 58288140 58288140) (.lf 64035617 71314337)) (.spT (.lf 58216114 58216114) (.lf 64035617 71251802)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58152282 58152282) (.lf 64004395 71189344)) (.spT (.lf 58096058 58096058) (.lf 64004395 71158091))) (.spC (.spT (.lf 58046906 58046906) (.lf 63973143 71095587)) (.spT (.lf 58004339 58004339) (.lf 64004395 71064335)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57967911 57967911) (.lf 64004228 71064883)) (.spT (.lf 57937212 57937212) (.lf 64004228 71033631))) (.spC (.spT (.lf 57911868 57911868) (.lf 64035495 71002364)) (.spT (.lf 57891534 57891534) (.lf 64035495 71002364)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57875892 57875892) (.lf 64066732 71002349)) (.spT (.lf 57864652 57864652) (.lf 64098030 71002349))) (.spC (.spT (.lf 57857542 57857542) (.lf 64129328 71002333)) (.spT (.lf 57854313 57854313) (.lf 64160656 71033662)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57854734 57854734) (.lf 64223099 71033570)) (.spT (.lf 57858591 57858591) (.lf 64254458 71064929))) (.spC (.spT (.lf 57865685 57865685) (.lf 64285817 71064914)) (.spT (.lf 57875831 57875831) (.lf 64348627 71096319)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_42_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 57888858 57888858) (.lf 64380170 71127785)) (.spT (.lf 57904605 57904605) (.lf 64443072 71159236))) (.spC (.spT (.lf 54930908 60607699) (.lf 64506020 71190718)) (.spT (.lf 54957729 60634029) (.lf 64537517 71222215)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_42 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59642489 59642489) (.lf 64821052 72633982)) (.spT (.lf 59438398 59438398) (.lf 64694572 72444262))) (.spC (.spT (.lf 59253353 59253353) (.lf 64568339 72254788)) (.spT (.lf 59085644 59085644) (.lf 64473848 72065808)))) (.spC (.spC (.spT (.lf 58933753 58933753) (.lf 64379542 71908537)) (.spT (.lf 58796330 58796330) (.lf 64285328 71782919))) (.spC (.spT (.lf 58672170 58672170) (.lf 64222580 71657392)) (.spT (.lf 58560193 58560193) (.lf 64159893 71563362))))) (.spC (.spC (.spC (.spT (.lf 58459430 58459430) (.lf 64129480 71470796)) (.spT (.lf 58369008 58369008) (.lf 64066884 71376902))) (.spC (.spT (.lf 58288140 58288140) (.lf 64035617 71314337)) (.spT (.lf 58216114 58216114) (.lf 64035617 71251802)))) (.spC (.spC (.spT (.lf 58152282 58152282) (.lf 64004395 71189344)) (.spT (.lf 58096058 58096058) (.lf 64004395 71158091))) (.spC (.spT (.lf 58046906 58046906) (.lf 63973143 71095587)) (.spT (.lf 58004339 58004339) (.lf 64004395 71064335)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57967911 57967911) (.lf 64004228 71064883)) (.spT (.lf 57937212 57937212) (.lf 64004228 71033631))) (.spC (.spT (.lf 57911868 57911868) (.lf 64035495 71002364)) (.spT (.lf 57891534 57891534) (.lf 64035495 71002364)))) (.spC (.spC (.spT (.lf 57875892 57875892) (.lf 64066732 71002349)) (.spT (.lf 57864652 57864652) (.lf 64098030 71002349))) (.spC (.spT (.lf 57857542 57857542) (.lf 64129328 71002333)) (.spT (.lf 57854313 57854313) (.lf 64160656 71033662))))) (.spC (.spC (.spC (.spT (.lf 57854734 57854734) (.lf 64223099 71033570)) (.spT (.lf 57858591 57858591) (.lf 64254458 71064929))) (.spC (.spT (.lf 57865685 57865685) (.lf 64285817 71064914)) (.spT (.lf 57875831 57875831) (.lf 64348627 71096319)))) (.spC (.spC (.spT (.lf 57888858 57888858) (.lf 64380170 71127785)) (.spT (.lf 57904605 57904605) (.lf 64443072 71159236))) (.spC (.spT (.lf 54930908 60607699) (.lf 64506020 71190718)) (.spT (.lf 54957729 60634029) (.lf 64537517 71222215))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B1b_sub_42_p0 c4_B1b_sub_42_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B1b_sub_42_p2 c4_B1b_sub_42_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B1b_sub_42_p4 c4_B1b_sub_42_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B1b_sub_42_p6 c4_B1b_sub_42_p7)))

private theorem c4_B1b_sub_43_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 98455374 111253609) (.lf 98455374 111253609)) (.lf 115617320 131125336)) (.spT (.spC (.lf 98599737 111224472) (.lf 98599737 111224472)) (.lf 115786847 131125336))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 98792221 111298667) (.lf 98792221 111298667)) (.lf 116012883 131238382)) (.spT (.spC (.lf 99033767 111363375) (.lf 99033767 111363375)) (.lf 116296533 131351842))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99274774 111484038) (.lf 99274774 111484038)) (.lf 116579551 131521148)) (.spT (.spC (.lf 99565902 111653195) (.lf 99565902 111653195)) (.lf 116921426 131749065))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99400106 111364727) (.lf 99400106 111364727)) (.lf 117264641 131977652)) (.spT (.spC (.lf 99643019 111543609) (.lf 99643019 111543609)) (.lf 117551212 132206908))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 99981044 111755722) (.lf 99981044 111755722)) (.lf 117949987 132489118)) (.spT (.spC (.lf 100225496 111993416) (.lf 100225496 111993416)) (.lf 144909911 144909911))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 101081542 112723032) (.lf 101081542 112723032)) (.lf 145378858 145378858)) (.spT (.lf 100497015 112070937) (.lf 145856508 145856508))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 100792512 112299325) (.lf 146341307 146341307)) (.spT (.spC (.lf 101137691 112576474) (.lf 101137691 112576474)) (.lf 146831951 146831951))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_43_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 101533197 112902607) (.lf 101533197 112902607)) (.lf 147327340 147327340)) (.spT (.spC (.lf 101880743 113181656) (.lf 101880743 113181656)) (.lf 147826547 147826547))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_43 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 98455374 111253609) (.lf 98455374 111253609)) (.lf 115617320 131125336)) (.spT (.spC (.lf 98599737 111224472) (.lf 98599737 111224472)) (.lf 115786847 131125336))) (.spC (.spT (.spC (.lf 98792221 111298667) (.lf 98792221 111298667)) (.lf 116012883 131238382)) (.spT (.spC (.lf 99033767 111363375) (.lf 99033767 111363375)) (.lf 116296533 131351842)))) (.spC (.spC (.spT (.spC (.lf 99274774 111484038) (.lf 99274774 111484038)) (.lf 116579551 131521148)) (.spT (.spC (.lf 99565902 111653195) (.lf 99565902 111653195)) (.lf 116921426 131749065))) (.spC (.spT (.spC (.lf 99400106 111364727) (.lf 99400106 111364727)) (.lf 117264641 131977652)) (.spT (.spC (.lf 99643019 111543609) (.lf 99643019 111543609)) (.lf 117551212 132206908))))) (.spC (.spC (.spC (.spT (.spC (.lf 99981044 111755722) (.lf 99981044 111755722)) (.lf 117949987 132489118)) (.spT (.spC (.lf 100225496 111993416) (.lf 100225496 111993416)) (.lf 144909911 144909911))) (.spC (.spT (.spC (.lf 101081542 112723032) (.lf 101081542 112723032)) (.lf 145378858 145378858)) (.spT (.lf 100497015 112070937) (.lf 145856508 145856508)))) (.spC (.spC (.spT (.lf 100792512 112299325) (.lf 146341307 146341307)) (.spT (.spC (.lf 101137691 112576474) (.lf 101137691 112576474)) (.lf 146831951 146831951))) (.spC (.spT (.spC (.lf 101533197 112902607) (.lf 101533197 112902607)) (.lf 147327340 147327340)) (.spT (.spC (.lf 101880743 113181656) (.lf 101880743 113181656)) (.lf 147826547 147826547)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) c4_B1b_sub_43_p0 c4_B1b_sub_43_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) c4_B1b_sub_43_p2 c4_B1b_sub_43_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) c4_B1b_sub_43_p4 c4_B1b_sub_43_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) c4_B1b_sub_43_p6 c4_B1b_sub_43_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 34002482 34002482) (.lf 36864667 40673289)) (.spT (.lf 33949889 33949889) (.lf 36810718 40619341))) (.spC (.spT (.lf 33898868 33898868) (.lf 36774788 40565463)) (.spT (.lf 33849370 33849370) (.lf 36738892 40511620)))) (.spC (.spC (.spT (.lf 33801346 33801346) (.lf 36703015 40475689)) (.spT (.lf 33754753 33754753) (.lf 36667189 40421951))) (.spC (.spT (.lf 33709546 33709546) (.lf 36649277 40386135)) (.spT (.lf 33665684 33665684) (.lf 36613504 40332476))))) (.spC (.spC (.spC (.spT (.lf 33623126 33623126) (.lf 36577939 40296928)) (.spT (.lf 33581834 33581834) (.lf 36560088 40261225))) (.spC (.spT (.lf 33541771 33541771) (.lf 36524411 40225557)) (.spT (.lf 33502900 33502900) (.lf 36506585 40189906)))) (.spC (.spC (.spT (.lf 33465189 33465189) (.lf 36470925 40136421)) (.spT (.lf 33428602 33428602) (.lf 36453126 40100822))) (.spC (.spT (.lf 33393109 33393109) (.lf 36417545 40065249)) (.spT (.lf 33358679 33358679) (.lf 36399763 40047467)))))) (.spC (.spC (.spC (.spC (.spT (.lf 33325283 33325283) (.lf 36382446 40012645)) (.spT (.lf 33292890 33292890) (.lf 36364690 39977133))) (.spC (.spT (.lf 33261475 33261475) (.lf 36329195 39941647)) (.spT (.lf 33231011 33231011) (.lf 36329195 39923899)))) (.spC (.spC (.spT (.lf 33201471 33201471) (.lf 36293735 39888439)) (.spT (.lf 33172832 33172832) (.lf 36293735 39870726))) (.spC (.spT (.lf 33145069 33145069) (.lf 36258309 39835291)) (.spT (.lf 33118159 33118159) (.lf 36258309 39817587))))) (.spC (.spC (.spC (.spT (.lf 33092080 33092080) (.lf 36240674 39782299)) (.spT (.lf 33066811 33066811) (.lf 36222987 39764612))) (.spC (.spT (.lf 33042330 33042330) (.lf 36205308 39746943)) (.spT (.lf 33018618 33018618) (.lf 36187630 39711586)))) (.spC (.spC (.spT (.lf 32995655 32995655) (.lf 36187613 39693873)) (.spT (.lf 32973422 32973422) (.lf 36169952 39676212))) (.spC (.spT (.lf 32951900 32951900) (.lf 36152291 39658551)) (.spT (.lf 32931074 32931074) (.lf 36152291 39640898))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 59642489 59642489) (.lf 64821052 72633982)) (.spT (.lf 59438398 59438398) (.lf 64694572 72444262))) (.spC (.spT (.lf 59253353 59253353) (.lf 64568339 72254788)) (.spT (.lf 59085644 59085644) (.lf 64473848 72065808)))) (.spC (.spC (.spT (.lf 58933753 58933753) (.lf 64379542 71908537)) (.spT (.lf 58796330 58796330) (.lf 64285328 71782919))) (.spC (.spT (.lf 58672170 58672170) (.lf 64222580 71657392)) (.spT (.lf 58560193 58560193) (.lf 64159893 71563362))))) (.spC (.spC (.spC (.spT (.lf 58459430 58459430) (.lf 64129480 71470796)) (.spT (.lf 58369008 58369008) (.lf 64066884 71376902))) (.spC (.spT (.lf 58288140 58288140) (.lf 64035617 71314337)) (.spT (.lf 58216114 58216114) (.lf 64035617 71251802)))) (.spC (.spC (.spT (.lf 58152282 58152282) (.lf 64004395 71189344)) (.spT (.lf 58096058 58096058) (.lf 64004395 71158091))) (.spC (.spT (.lf 58046906 58046906) (.lf 63973143 71095587)) (.spT (.lf 58004339 58004339) (.lf 64004395 71064335)))))) (.spC (.spC (.spC (.spC (.spT (.lf 57967911 57967911) (.lf 64004228 71064883)) (.spT (.lf 57937212 57937212) (.lf 64004228 71033631))) (.spC (.spT (.lf 57911868 57911868) (.lf 64035495 71002364)) (.spT (.lf 57891534 57891534) (.lf 64035495 71002364)))) (.spC (.spC (.spT (.lf 57875892 57875892) (.lf 64066732 71002349)) (.spT (.lf 57864652 57864652) (.lf 64098030 71002349))) (.spC (.spT (.lf 57857542 57857542) (.lf 64129328 71002333)) (.spT (.lf 57854313 57854313) (.lf 64160656 71033662))))) (.spC (.spC (.spC (.spT (.lf 57854734 57854734) (.lf 64223099 71033570)) (.spT (.lf 57858591 57858591) (.lf 64254458 71064929))) (.spC (.spT (.lf 57865685 57865685) (.lf 64285817 71064914)) (.spT (.lf 57875831 57875831) (.lf 64348627 71096319)))) (.spC (.spC (.spT (.lf 57888858 57888858) (.lf 64380170 71127785)) (.spT (.lf 57904605 57904605) (.lf 64443072 71159236))) (.spC (.spT (.lf 54930908 60607699) (.lf 64506020 71190718)) (.spT (.lf 54957729 60634029) (.lf 64537517 71222215))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 98455374 111253609) (.lf 98455374 111253609)) (.lf 115617320 131125336)) (.spT (.spC (.lf 98599737 111224472) (.lf 98599737 111224472)) (.lf 115786847 131125336))) (.spC (.spT (.spC (.lf 98792221 111298667) (.lf 98792221 111298667)) (.lf 116012883 131238382)) (.spT (.spC (.lf 99033767 111363375) (.lf 99033767 111363375)) (.lf 116296533 131351842)))) (.spC (.spC (.spT (.spC (.lf 99274774 111484038) (.lf 99274774 111484038)) (.lf 116579551 131521148)) (.spT (.spC (.lf 99565902 111653195) (.lf 99565902 111653195)) (.lf 116921426 131749065))) (.spC (.spT (.spC (.lf 99400106 111364727) (.lf 99400106 111364727)) (.lf 117264641 131977652)) (.spT (.spC (.lf 99643019 111543609) (.lf 99643019 111543609)) (.lf 117551212 132206908))))) (.spC (.spC (.spC (.spT (.spC (.lf 99981044 111755722) (.lf 99981044 111755722)) (.lf 117949987 132489118)) (.spT (.spC (.lf 100225496 111993416) (.lf 100225496 111993416)) (.lf 144909911 144909911))) (.spC (.spT (.spC (.lf 101081542 112723032) (.lf 101081542 112723032)) (.lf 145378858 145378858)) (.spT (.lf 100497015 112070937) (.lf 145856508 145856508)))) (.spC (.spC (.spT (.lf 100792512 112299325) (.lf 146341307 146341307)) (.spT (.spC (.lf 101137691 112576474) (.lf 101137691 112576474)) (.lf 146831951 146831951))) (.spC (.spT (.spC (.lf 101533197 112902607) (.lf 101533197 112902607)) (.lf 147327340 147327340)) (.spT (.spC (.lf 101880743 113181656) (.lf 101880743 113181656)) (.lf 147826547 147826547)))))) = true) :=
  ⟨c4_B1b_sub_41, c4_B1b_sub_42, c4_B1b_sub_43⟩
