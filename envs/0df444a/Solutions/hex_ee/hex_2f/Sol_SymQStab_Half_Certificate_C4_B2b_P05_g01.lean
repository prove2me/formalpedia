-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:45.30299+00:00
-- url     : https://prove2.me/submissions/fb8a0b6e-1387-47f3-8b0c-dbc780bd689a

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_100_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 113292666 126257551) (.lf 113292666 126257551)) (.lf 163688019 163688019)) (.spT (.spC (.lf 113846935 125758708) (.lf 113846935 125758708)) (.lf 164251788 164251788))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_100_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 114403598 125910412) (.lf 114403598 125910412)) (.lf 164916131 164916131)) (.spT (.spC (.lf 115075901 126700419) (.lf 115075901 126700419)) (.lf 165672997 165672997))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_100_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 115861795 127074124) (.lf 115861795 127074124)) (.lf 166515590 166515590)) (.spT (.spC (.lf 116599407 127465053) (.lf 116599407 127465053)) (.lf 167438163 167438163))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_100_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 116767303 127376700) (.lf 117455519 127835511)) (.lf 168435850 168435850)) (.spT (.spC (.lf 117568647 127894379) (.lf 118261586 128356338)) (.lf 169504531 169504531))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_100 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 113292666 126257551) (.lf 113292666 126257551)) (.lf 163688019 163688019)) (.spT (.spC (.lf 113846935 125758708) (.lf 113846935 125758708)) (.lf 164251788 164251788))) (.spC (.spT (.spC (.lf 114403598 125910412) (.lf 114403598 125910412)) (.lf 164916131 164916131)) (.spT (.spC (.lf 115075901 126700419) (.lf 115075901 126700419)) (.lf 165672997 165672997)))) (.spC (.spC (.spT (.spC (.lf 115861795 127074124) (.lf 115861795 127074124)) (.lf 166515590 166515590)) (.spT (.spC (.lf 116599407 127465053) (.lf 116599407 127465053)) (.lf 167438163 167438163))) (.spC (.spT (.spC (.lf 116767303 127376700) (.lf 117455519 127835511)) (.lf 168435850 168435850)) (.spT (.spC (.lf 117568647 127894379) (.lf 118261586 128356338)) (.lf 169504531 169504531))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B2b_sub_100_p0 c4_B2b_sub_100_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B2b_sub_100_p2 c4_B2b_sub_100_p3))

private theorem c4_B2b_sub_101_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206294332 206294332) (.lf 211535908 237268578)) (.spT (.lf 207119304 207119304) (.lf 212777802 237786034))) (.lf 290449826 327440032)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_101_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208065821 208065821) (.lf 214238075 238482563)) (.spT (.lf 209124328 209124328) (.lf 215706897 239321889))) (.lf 294448152 329790400)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_101_p2 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 210286772 210286772) (.lf 217179133 240272870)) (.spT (.lf 211546356 211546356) (.lf 218882499 241124553))) (.lf 298782970 332712006)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_101_p3 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 212897342 212897342) (.lf 220593409 242416018)) (.spT (.lf 214334886 214334886) (.lf 222543646 243716175))) (.lf 304076370 336332342)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_101 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 206294332 206294332) (.lf 211535908 237268578)) (.spT (.lf 207119304 207119304) (.lf 212777802 237786034))) (.lf 290449826 327440032)) (.spT (.spC (.spT (.lf 208065821 208065821) (.lf 214238075 238482563)) (.spT (.lf 209124328 209124328) (.lf 215706897 239321889))) (.lf 294448152 329790400))) (.spC (.spT (.spC (.spT (.lf 210286772 210286772) (.lf 217179133 240272870)) (.spT (.lf 211546356 211546356) (.lf 218882499 241124553))) (.lf 298782970 332712006)) (.spT (.spC (.spT (.lf 212897342 212897342) (.lf 220593409 242416018)) (.spT (.lf 214334886 214334886) (.lf 222543646 243716175))) (.lf 304076370 336332342)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B2b_sub_101_p0 c4_B2b_sub_101_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B2b_sub_101_p2 c4_B2b_sub_101_p3))

private theorem c4_B2b_sub_102_p0 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 366472943 417217687) (.lf 405257337 462334226)) (.spT (.lf 372232832 419693319) (.lf 411626804 465518960))) (.spC (.lf 558976147 644726721) (.lf 558976147 644726721))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_102_p1 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 378221103 423074188) (.lf 418248822 469637045)) (.spT (.lf 384935087 427616238) (.lf 425673358 474174261))) (.spC (.lf 578808217 655922608) (.lf 578808217 655922608))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_102 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 366472943 417217687) (.lf 405257337 462334226)) (.spT (.lf 372232832 419693319) (.lf 411626804 465518960))) (.spC (.lf 558976147 644726721) (.lf 558976147 644726721))) (.spT (.spC (.spT (.lf 378221103 423074188) (.lf 418248822 469637045)) (.spT (.lf 384935087 427616238) (.lf 425673358 474174261))) (.spC (.lf 578808217 655922608) (.lf 578808217 655922608)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B2b_sub_102_p0 c4_B2b_sub_102_p1)

theorem c4_B2b_sub_103 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 705875885 826471287) (.lf 778897529 916227057)) (.spT (.lf 731135857 840320115) (.lf 806770601 931712097))) (.spC (.lf 1074162281 1284128780) (.lf 1074162281 1284128780))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_104 :
    evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1338712665 1641553383) (.lf 1338712665 1641553383)) (.lf 1578994426 1990534035)) (.spT (.lf 1810830909 2334325576) (.lf 2024531451 2660500088))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_106_p0 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17550140 17550140) (.lf 19379735 20862133)) (.spT (.lf 17522843 17522843) (.lf 19360828 20833773))) (.lf 30031011 32410834)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p1 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17495823 17495823) (.lf 19341931 20811656)) (.spT (.lf 17469076 17469076) (.lf 19323042 20783323))) (.lf 30049932 32368985)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p2 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17442599 17442599) (.lf 19303099 20759618)) (.spT (.lf 17416390 17416390) (.lf 19293687 20731383))) (.lf 30020601 32315125)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p3 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17390446 17390446) (.lf 19265452 20698284)) (.spT (.lf 17364765 17364765) (.lf 19246648 20670077))) (.lf 30039438 32309457)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p4 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17339343 17339343) (.lf 19227861 20647943)) (.spT (.lf 17314179 17314179) (.lf 19209075 20619763))) (.lf 30010117 32267695)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p5 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17289269 17289269) (.lf 19187777 20585241)) (.spT (.lf 17264612 17264612) (.lf 19169093 20566558))) (.lf 29995471 32228803)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p6 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17240205 17240205) (.lf 19150387 20542922)) (.spT (.lf 17216046 17216046) (.lf 19150387 20524257))) (.lf 30062245 32223145)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p7 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17192132 17192132) (.lf 19122371 20493958)) (.spT (.lf 17168460 17168460) (.lf 19113048 20475311))) (.lf 30032902 32181426)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p8 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17145030 17145030) (.lf 19094523 20445294)) (.spT (.lf 17121838 17121838) (.lf 19075895 20426665))) (.lf 30003794 32140063)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p9 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17098882 17098882) (.lf 19057270 20402892)) (.spT (.lf 17076160 17076160) (.lf 19047961 20374963))) (.lf 29989144 32101261)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p10 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17053669 17053669) (.lf 19029364 20351243)) (.spT (.lf 17031409 17031409) (.lf 19020058 20332632))) (.lf 30070280 32158281)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p11 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17009376 17009376) (.lf 18998503 20308791)) (.spT (.lf 16987569 16987569) (.lf 18980004 20290292))) (.lf 30040929 32116591)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p12 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16965985 16965985) (.lf 18970741 20269245)) (.spT (.lf 16944623 16944623) (.lf 18961496 20241510))) (.lf 30026268 32089772)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p13 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16923481 16923481) (.lf 18942997 20217782)) (.spT (.lf 16902556 16902556) (.lf 18924516 20199301))) (.lf 30011606 32051018)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p14 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16881847 16881847) (.lf 18915271 20178290)) (.spT (.lf 16861352 16861352) (.lf 18906035 20159818))) (.lf 29996945 32024217)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_106_p15 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16841069 16841069) (.lf 18887577 20136142)) (.spT (.lf 16820996 16820996) (.lf 18878345 20117679))) (.lf 29982305 31985519)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_106 :
    evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17550140 17550140) (.lf 19379735 20862133)) (.spT (.lf 17522843 17522843) (.lf 19360828 20833773))) (.lf 30031011 32410834)) (.spT (.spC (.spT (.lf 17495823 17495823) (.lf 19341931 20811656)) (.spT (.lf 17469076 17469076) (.lf 19323042 20783323))) (.lf 30049932 32368985))) (.spC (.spT (.spC (.spT (.lf 17442599 17442599) (.lf 19303099 20759618)) (.spT (.lf 17416390 17416390) (.lf 19293687 20731383))) (.lf 30020601 32315125)) (.spT (.spC (.spT (.lf 17390446 17390446) (.lf 19265452 20698284)) (.spT (.lf 17364765 17364765) (.lf 19246648 20670077))) (.lf 30039438 32309457)))) (.spC (.spC (.spT (.spC (.spT (.lf 17339343 17339343) (.lf 19227861 20647943)) (.spT (.lf 17314179 17314179) (.lf 19209075 20619763))) (.lf 30010117 32267695)) (.spT (.spC (.spT (.lf 17289269 17289269) (.lf 19187777 20585241)) (.spT (.lf 17264612 17264612) (.lf 19169093 20566558))) (.lf 29995471 32228803))) (.spC (.spT (.spC (.spT (.lf 17240205 17240205) (.lf 19150387 20542922)) (.spT (.lf 17216046 17216046) (.lf 19150387 20524257))) (.lf 30062245 32223145)) (.spT (.spC (.spT (.lf 17192132 17192132) (.lf 19122371 20493958)) (.spT (.lf 17168460 17168460) (.lf 19113048 20475311))) (.lf 30032902 32181426))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17145030 17145030) (.lf 19094523 20445294)) (.spT (.lf 17121838 17121838) (.lf 19075895 20426665))) (.lf 30003794 32140063)) (.spT (.spC (.spT (.lf 17098882 17098882) (.lf 19057270 20402892)) (.spT (.lf 17076160 17076160) (.lf 19047961 20374963))) (.lf 29989144 32101261))) (.spC (.spT (.spC (.spT (.lf 17053669 17053669) (.lf 19029364 20351243)) (.spT (.lf 17031409 17031409) (.lf 19020058 20332632))) (.lf 30070280 32158281)) (.spT (.spC (.spT (.lf 17009376 17009376) (.lf 18998503 20308791)) (.spT (.lf 16987569 16987569) (.lf 18980004 20290292))) (.lf 30040929 32116591)))) (.spC (.spC (.spT (.spC (.spT (.lf 16965985 16965985) (.lf 18970741 20269245)) (.spT (.lf 16944623 16944623) (.lf 18961496 20241510))) (.lf 30026268 32089772)) (.spT (.spC (.spT (.lf 16923481 16923481) (.lf 18942997 20217782)) (.spT (.lf 16902556 16902556) (.lf 18924516 20199301))) (.lf 30011606 32051018))) (.spC (.spT (.spC (.spT (.lf 16881847 16881847) (.lf 18915271 20178290)) (.spT (.lf 16861352 16861352) (.lf 18906035 20159818))) (.lf 29996945 32024217)) (.spT (.spC (.spT (.lf 16841069 16841069) (.lf 18887577 20136142)) (.spT (.lf 16820996 16820996) (.lf 18878345 20117679))) (.lf 29982305 31985519)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p0 c4_B2b_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p2 c4_B2b_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p4 c4_B2b_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p6 c4_B2b_sub_106_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p8 c4_B2b_sub_106_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p10 c4_B2b_sub_106_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p12 c4_B2b_sub_106_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B2b_sub_106_p14 c4_B2b_sub_106_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 113292666 126257551) (.lf 113292666 126257551)) (.lf 163688019 163688019)) (.spT (.spC (.lf 113846935 125758708) (.lf 113846935 125758708)) (.lf 164251788 164251788))) (.spC (.spT (.spC (.lf 114403598 125910412) (.lf 114403598 125910412)) (.lf 164916131 164916131)) (.spT (.spC (.lf 115075901 126700419) (.lf 115075901 126700419)) (.lf 165672997 165672997)))) (.spC (.spC (.spT (.spC (.lf 115861795 127074124) (.lf 115861795 127074124)) (.lf 166515590 166515590)) (.spT (.spC (.lf 116599407 127465053) (.lf 116599407 127465053)) (.lf 167438163 167438163))) (.spC (.spT (.spC (.lf 116767303 127376700) (.lf 117455519 127835511)) (.lf 168435850 168435850)) (.spT (.spC (.lf 117568647 127894379) (.lf 118261586 128356338)) (.lf 169504531 169504531))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 206294332 206294332) (.lf 211535908 237268578)) (.spT (.lf 207119304 207119304) (.lf 212777802 237786034))) (.lf 290449826 327440032)) (.spT (.spC (.spT (.lf 208065821 208065821) (.lf 214238075 238482563)) (.spT (.lf 209124328 209124328) (.lf 215706897 239321889))) (.lf 294448152 329790400))) (.spC (.spT (.spC (.spT (.lf 210286772 210286772) (.lf 217179133 240272870)) (.spT (.lf 211546356 211546356) (.lf 218882499 241124553))) (.lf 298782970 332712006)) (.spT (.spC (.spT (.lf 212897342 212897342) (.lf 220593409 242416018)) (.spT (.lf 214334886 214334886) (.lf 222543646 243716175))) (.lf 304076370 336332342)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 366472943 417217687) (.lf 405257337 462334226)) (.spT (.lf 372232832 419693319) (.lf 411626804 465518960))) (.spC (.lf 558976147 644726721) (.lf 558976147 644726721))) (.spT (.spC (.spT (.lf 378221103 423074188) (.lf 418248822 469637045)) (.spT (.lf 384935087 427616238) (.lf 425673358 474174261))) (.spC (.lf 578808217 655922608) (.lf 578808217 655922608)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 705875885 826471287) (.lf 778897529 916227057)) (.spT (.lf 731135857 840320115) (.lf 806770601 931712097))) (.spC (.lf 1074162281 1284128780) (.lf 1074162281 1284128780))) = true) ∧
    (evalC4Tree fn4_B2b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1338712665 1641553383) (.lf 1338712665 1641553383)) (.lf 1578994426 1990534035)) (.spT (.lf 1810830909 2334325576) (.lf 2024531451 2660500088))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B2b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17550140 17550140) (.lf 19379735 20862133)) (.spT (.lf 17522843 17522843) (.lf 19360828 20833773))) (.lf 30031011 32410834)) (.spT (.spC (.spT (.lf 17495823 17495823) (.lf 19341931 20811656)) (.spT (.lf 17469076 17469076) (.lf 19323042 20783323))) (.lf 30049932 32368985))) (.spC (.spT (.spC (.spT (.lf 17442599 17442599) (.lf 19303099 20759618)) (.spT (.lf 17416390 17416390) (.lf 19293687 20731383))) (.lf 30020601 32315125)) (.spT (.spC (.spT (.lf 17390446 17390446) (.lf 19265452 20698284)) (.spT (.lf 17364765 17364765) (.lf 19246648 20670077))) (.lf 30039438 32309457)))) (.spC (.spC (.spT (.spC (.spT (.lf 17339343 17339343) (.lf 19227861 20647943)) (.spT (.lf 17314179 17314179) (.lf 19209075 20619763))) (.lf 30010117 32267695)) (.spT (.spC (.spT (.lf 17289269 17289269) (.lf 19187777 20585241)) (.spT (.lf 17264612 17264612) (.lf 19169093 20566558))) (.lf 29995471 32228803))) (.spC (.spT (.spC (.spT (.lf 17240205 17240205) (.lf 19150387 20542922)) (.spT (.lf 17216046 17216046) (.lf 19150387 20524257))) (.lf 30062245 32223145)) (.spT (.spC (.spT (.lf 17192132 17192132) (.lf 19122371 20493958)) (.spT (.lf 17168460 17168460) (.lf 19113048 20475311))) (.lf 30032902 32181426))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17145030 17145030) (.lf 19094523 20445294)) (.spT (.lf 17121838 17121838) (.lf 19075895 20426665))) (.lf 30003794 32140063)) (.spT (.spC (.spT (.lf 17098882 17098882) (.lf 19057270 20402892)) (.spT (.lf 17076160 17076160) (.lf 19047961 20374963))) (.lf 29989144 32101261))) (.spC (.spT (.spC (.spT (.lf 17053669 17053669) (.lf 19029364 20351243)) (.spT (.lf 17031409 17031409) (.lf 19020058 20332632))) (.lf 30070280 32158281)) (.spT (.spC (.spT (.lf 17009376 17009376) (.lf 18998503 20308791)) (.spT (.lf 16987569 16987569) (.lf 18980004 20290292))) (.lf 30040929 32116591)))) (.spC (.spC (.spT (.spC (.spT (.lf 16965985 16965985) (.lf 18970741 20269245)) (.spT (.lf 16944623 16944623) (.lf 18961496 20241510))) (.lf 30026268 32089772)) (.spT (.spC (.spT (.lf 16923481 16923481) (.lf 18942997 20217782)) (.spT (.lf 16902556 16902556) (.lf 18924516 20199301))) (.lf 30011606 32051018))) (.spC (.spT (.spC (.spT (.lf 16881847 16881847) (.lf 18915271 20178290)) (.spT (.lf 16861352 16861352) (.lf 18906035 20159818))) (.lf 29996945 32024217)) (.spT (.spC (.spT (.lf 16841069 16841069) (.lf 18887577 20136142)) (.spT (.lf 16820996 16820996) (.lf 18878345 20117679))) (.lf 29982305 31985519)))))) = true) :=
  ⟨c4_B2b_sub_100, c4_B2b_sub_101, c4_B2b_sub_102, c4_B2b_sub_103, c4_B2b_sub_104, c4_B2b_bot_s1_3, c4_B2b_sub_106⟩
