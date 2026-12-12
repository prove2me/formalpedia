-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P11_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:10:21.285472+00:00
-- url     : https://prove2.me/submissions/e0923633-525b-457e-9196-bdda97a5bda2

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_200_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 67681601 68536338) (.lf 67648554 68470243)) (.lf 89862520 89862520)) (.spT (.spC (.lf 67516605 68295264) (.lf 67450670 68262297)) (.lf 89578436 89578436))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 67318994 68098324) (.lf 67253253 68032583)) (.lf 89305500 89305500)) (.spT (.spC (.lf 67122155 67901930) (.lf 67089381 67836381)) (.lf 89043496 89043496))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 66925312 67666974) (.lf 66925312 67666974)) (.lf 88792219 88792219)) (.spT (.spC (.lf 66794726 67423233) (.lf 66794726 67423233)) (.lf 88551476 88551476))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 66599166 67228262) (.lf 66599166 67228262)) (.lf 88321081 88321081)) (.spT (.spC (.lf 66469216 67060974) (.lf 66469216 67060974)) (.lf 88100861 88100861))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 66310282 66901882) (.lf 66310282 66901882)) (.lf 87890650 87890650)) (.spT (.spC (.lf 66180833 66735238) (.lf 66180833 66735238)) (.lf 87690292 87690292))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 66052014 66569296) (.lf 66052014 66569296)) (.lf 87499638 87499638)) (.spT (.spC (.lf 65923069 66403301) (.lf 65923069 66403301)) (.lf 87318549 87318549))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 65826736 66270136) (.lf 65826736 66270136)) (.lf 87146894 87146894)) (.spT (.spC (.lf 65698294 66141984) (.lf 65698294 66141984)) (.lf 86984549 86984549))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 65602244 65971868) (.lf 86831397 86831397)) (.spT (.spC (.lf 65506194 65987152) (.lf 65506194 65987152)) (.lf 86687329 86687329))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 65416079 65749956) (.lf 86552245 86552245)) (.spT (.spC (.lf 65320348 65765261) (.lf 65320348 65765261)) (.lf 86426048 86426048))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 65256652 65664691) (.lf 65256652 65664691)) (.lf 86308651 86308651)) (.spT (.spC (.lf 65192956 65564103) (.lf 65192956 65564103)) (.lf 86199971 86199971))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 65129229 65463466) (.lf 65129229 65463466)) (.lf 86099935 86099935)) (.spT (.spC (.lf 65065657 65399894) (.lf 65065657 65399894)) (.lf 86008473 86008473))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 65033871 65294505) (.lf 85925521 85925521)) (.spT (.lf 64970393 65231026) (.lf 85851025 85851025))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p12 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64939287 65163369) (.lf 85784932 85784932)) (.spT (.lf 64907594 65094964) (.lf 85727198 85727198))) (.spC (.spT (.lf 64875916 65063304) (.lf 85677783 85677783)) (.spT (.lf 64875916 64989915) (.lf 85636656 85636656)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_200_p13 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64844239 64958219) (.lf 85603786 85603786)) (.spT (.lf 64844239 64921543) (.lf 85579154 85579154))) (.spC (.spT (.lf 64844239 64884848) (.lf 85562741 85562741)) (.spT (.lf 64844239 64884848) (.lf 85554538 85554538)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_200 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67681601 68536338) (.lf 67648554 68470243)) (.lf 89862520 89862520)) (.spT (.spC (.lf 67516605 68295264) (.lf 67450670 68262297)) (.lf 89578436 89578436))) (.spC (.spT (.spC (.lf 67318994 68098324) (.lf 67253253 68032583)) (.lf 89305500 89305500)) (.spT (.spC (.lf 67122155 67901930) (.lf 67089381 67836381)) (.lf 89043496 89043496)))) (.spC (.spC (.spT (.spC (.lf 66925312 67666974) (.lf 66925312 67666974)) (.lf 88792219 88792219)) (.spT (.spC (.lf 66794726 67423233) (.lf 66794726 67423233)) (.lf 88551476 88551476))) (.spC (.spT (.spC (.lf 66599166 67228262) (.lf 66599166 67228262)) (.lf 88321081 88321081)) (.spT (.spC (.lf 66469216 67060974) (.lf 66469216 67060974)) (.lf 88100861 88100861))))) (.spC (.spC (.spC (.spT (.spC (.lf 66310282 66901882) (.lf 66310282 66901882)) (.lf 87890650 87890650)) (.spT (.spC (.lf 66180833 66735238) (.lf 66180833 66735238)) (.lf 87690292 87690292))) (.spC (.spT (.spC (.lf 66052014 66569296) (.lf 66052014 66569296)) (.lf 87499638 87499638)) (.spT (.spC (.lf 65923069 66403301) (.lf 65923069 66403301)) (.lf 87318549 87318549)))) (.spC (.spC (.spT (.spC (.lf 65826736 66270136) (.lf 65826736 66270136)) (.lf 87146894 87146894)) (.spT (.spC (.lf 65698294 66141984) (.lf 65698294 66141984)) (.lf 86984549 86984549))) (.spC (.spT (.lf 65602244 65971868) (.lf 86831397 86831397)) (.spT (.spC (.lf 65506194 65987152) (.lf 65506194 65987152)) (.lf 86687329 86687329)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65416079 65749956) (.lf 86552245 86552245)) (.spT (.spC (.lf 65320348 65765261) (.lf 65320348 65765261)) (.lf 86426048 86426048))) (.spC (.spT (.spC (.lf 65256652 65664691) (.lf 65256652 65664691)) (.lf 86308651 86308651)) (.spT (.spC (.lf 65192956 65564103) (.lf 65192956 65564103)) (.lf 86199971 86199971)))) (.spC (.spC (.spT (.spC (.lf 65129229 65463466) (.lf 65129229 65463466)) (.lf 86099935 86099935)) (.spT (.spC (.lf 65065657 65399894) (.lf 65065657 65399894)) (.lf 86008473 86008473))) (.spC (.spT (.lf 65033871 65294505) (.lf 85925521 85925521)) (.spT (.lf 64970393 65231026) (.lf 85851025 85851025))))) (.spC (.spC (.spC (.spT (.lf 64939287 65163369) (.lf 85784932 85784932)) (.spT (.lf 64907594 65094964) (.lf 85727198 85727198))) (.spC (.spT (.lf 64875916 65063304) (.lf 85677783 85677783)) (.spT (.lf 64875916 64989915) (.lf 85636656 85636656)))) (.spC (.spC (.spT (.lf 64844239 64958219) (.lf 85603786 85603786)) (.spT (.lf 64844239 64921543) (.lf 85579154 85579154))) (.spC (.spT (.lf 64844239 64884848) (.lf 85562741 85562741)) (.spT (.lf 64844239 64884848) (.lf 85554538 85554538))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p0 c4_B0d_sub_200_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p2 c4_B0d_sub_200_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p4 c4_B0d_sub_200_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p6 c4_B0d_sub_200_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p8 c4_B0d_sub_200_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p10 c4_B0d_sub_200_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B0d_sub_200_p12 c4_B0d_sub_200_p13)))

private theorem c4_B0d_sub_201_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111504761 111504761) (.lf 121207090 122974152)) (.spT (.lf 111152259 111152259) (.lf 120852684 122560677))) (.lf 165345996 165345996)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110813589 110813589) (.lf 120498910 122129069)) (.spT (.lf 110488485 110488485) (.lf 120205154 121776562))) (.lf 164339892 164339892)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110176692 110176692) (.lf 119894676 121407292)) (.spT (.lf 109877968 109877968) (.lf 119660506 121056038))) (.lf 163413632 163413632)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109592086 109592086) (.lf 119310963 120688024)) (.spT (.lf 109318829 109318829) (.lf 119077933 120338480))) (.lf 162564350 162564350)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109057992 109057992) (.lf 118807947 120031144)) (.spT (.lf 108809380 108809380) (.lf 118518454 119741651))) (.lf 161789470 161789470)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108572809 108572809) (.lf 118287255 119480639)) (.spT (.lf 108348108 108348108) (.lf 118114152 119192133))) (.lf 161086682 161086682)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108135111 108135111) (.lf 117826487 118885046)) (.spT (.lf 107933667 107933667) (.lf 117711534 118655140))) (.lf 160453928 160453928)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107743631 107743631) (.lf 117497858 118395002)) (.spT (.lf 107564866 107564866) (.lf 117326244 118223389))) (.lf 159889381 159889381)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p8 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107397248 107397248) (.lf 117148466 118007200)) (.spT (.lf 107240658 107240658) (.lf 117034175 117778617))) (.lf 159391434 159391434)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p9 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107094988 107094988) (.lf 116878603 117576599)) (.spT (.lf 106960134 106960134) (.lf 116764797 117405890))) (.lf 158958686 158958686)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p10 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106836005 106836005) (.lf 116691691 117265580)) (.spT (.lf 106722515 106722515) (.lf 116634796 117151790))) (.lf 158589934 158589934)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p11 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106619586 106619586) (.lf 116520895 117007731)) (.spT (.lf 106527148 106527148) (.lf 116407216 116837213))) (.lf 158284162 158284162)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p12 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106445137 106445137) (.lf 116351457 116761916)) (.spT (.lf 106373499 106373499) (.lf 116294672 116648347))) (.lf 158040531 158040531)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p13 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106312184 106312184) (.lf 116237888 116524815)) (.spT (.lf 106261151 106261151) (.lf 116237888 116468086))) (.lf 157858382 157858382)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p14 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106220366 106220366) (.lf 116237915 116391334)) (.spT (.lf 106189801 106189801) (.lf 116181186 116334605))) (.lf 157737221 157737221)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_201_p15 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106169436 106169436) (.lf 116181186 116257792)) (.spT (.lf 106159257 106159257) (.lf 116237915 116257792))) (.lf 157676722 157676722)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_201 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 111504761 111504761) (.lf 121207090 122974152)) (.spT (.lf 111152259 111152259) (.lf 120852684 122560677))) (.lf 165345996 165345996)) (.spT (.spC (.spT (.lf 110813589 110813589) (.lf 120498910 122129069)) (.spT (.lf 110488485 110488485) (.lf 120205154 121776562))) (.lf 164339892 164339892))) (.spC (.spT (.spC (.spT (.lf 110176692 110176692) (.lf 119894676 121407292)) (.spT (.lf 109877968 109877968) (.lf 119660506 121056038))) (.lf 163413632 163413632)) (.spT (.spC (.spT (.lf 109592086 109592086) (.lf 119310963 120688024)) (.spT (.lf 109318829 109318829) (.lf 119077933 120338480))) (.lf 162564350 162564350)))) (.spC (.spC (.spT (.spC (.spT (.lf 109057992 109057992) (.lf 118807947 120031144)) (.spT (.lf 108809380 108809380) (.lf 118518454 119741651))) (.lf 161789470 161789470)) (.spT (.spC (.spT (.lf 108572809 108572809) (.lf 118287255 119480639)) (.spT (.lf 108348108 108348108) (.lf 118114152 119192133))) (.lf 161086682 161086682))) (.spC (.spT (.spC (.spT (.lf 108135111 108135111) (.lf 117826487 118885046)) (.spT (.lf 107933667 107933667) (.lf 117711534 118655140))) (.lf 160453928 160453928)) (.spT (.spC (.spT (.lf 107743631 107743631) (.lf 117497858 118395002)) (.spT (.lf 107564866 107564866) (.lf 117326244 118223389))) (.lf 159889381 159889381))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 107397248 107397248) (.lf 117148466 118007200)) (.spT (.lf 107240658 107240658) (.lf 117034175 117778617))) (.lf 159391434 159391434)) (.spT (.spC (.spT (.lf 107094988 107094988) (.lf 116878603 117576599)) (.spT (.lf 106960134 106960134) (.lf 116764797 117405890))) (.lf 158958686 158958686))) (.spC (.spT (.spC (.spT (.lf 106836005 106836005) (.lf 116691691 117265580)) (.spT (.lf 106722515 106722515) (.lf 116634796 117151790))) (.lf 158589934 158589934)) (.spT (.spC (.spT (.lf 106619586 106619586) (.lf 116520895 117007731)) (.spT (.lf 106527148 106527148) (.lf 116407216 116837213))) (.lf 158284162 158284162)))) (.spC (.spC (.spT (.spC (.spT (.lf 106445137 106445137) (.lf 116351457 116761916)) (.spT (.lf 106373499 106373499) (.lf 116294672 116648347))) (.lf 158040531 158040531)) (.spT (.spC (.spT (.lf 106312184 106312184) (.lf 116237888 116524815)) (.spT (.lf 106261151 106261151) (.lf 116237888 116468086))) (.lf 157858382 157858382))) (.spC (.spT (.spC (.spT (.lf 106220366 106220366) (.lf 116237915 116391334)) (.spT (.lf 106189801 106189801) (.lf 116181186 116334605))) (.lf 157737221 157737221)) (.spT (.spC (.spT (.lf 106169436 106169436) (.lf 116181186 116257792)) (.spT (.lf 106159257 106159257) (.lf 116237915 116257792))) (.lf 157676722 157676722)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p0 c4_B0d_sub_201_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p2 c4_B0d_sub_201_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p4 c4_B0d_sub_201_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p6 c4_B0d_sub_201_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p8 c4_B0d_sub_201_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p10 c4_B0d_sub_201_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p12 c4_B0d_sub_201_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0d_sub_201_p14 c4_B0d_sub_201_p15))))

private theorem c4_B0d_sub_202_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208561382 208561382) (.lf 227380319 231464285)) (.spT (.lf 207292319 207292319) (.lf 226272228 230023767))) (.lf 315617141 315617141)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206123969 206123969) (.lf 225168448 228586378)) (.spT (.lf 205052716 205052716) (.lf 224071136 227159872))) (.lf 312068617 312068617)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204075310 204075310) (.lf 223122130 226066002)) (.spT (.lf 203188839 203188839) (.lf 222253105 224762465))) (.lf 309100074 309100074)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202390706 202390706) (.lf 221575858 223929268)) (.spT (.lf 201678608 201678608) (.lf 220711172 222848410))) (.lf 306676041 306676041)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p4 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201050516 201050516) (.lf 220327939 222220502)) (.spT (.lf 200504664 200504664) (.lf 219791077 221361524))) (.lf 304768461 304768461)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p5 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200039533 200039533) (.lf 219468960 220853465)) (.spT (.lf 199653843 199653843) (.lf 219148099 220211743))) (.lf 303355823 303355823)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p6 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199346537 199346537) (.lf 218829322 219748282)) (.spT (.lf 199116780 199116780) (.lf 218829322 219321298))) (.lf 302422514 302422514)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_202_p7 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198963952 198963952) (.lf 218722576 219114245)) (.spT (.lf 198887641 198887641) (.lf 218722576 218900753))) (.lf 301958366 301958366)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_202 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 208561382 208561382) (.lf 227380319 231464285)) (.spT (.lf 207292319 207292319) (.lf 226272228 230023767))) (.lf 315617141 315617141)) (.spT (.spC (.spT (.lf 206123969 206123969) (.lf 225168448 228586378)) (.spT (.lf 205052716 205052716) (.lf 224071136 227159872))) (.lf 312068617 312068617))) (.spC (.spT (.spC (.spT (.lf 204075310 204075310) (.lf 223122130 226066002)) (.spT (.lf 203188839 203188839) (.lf 222253105 224762465))) (.lf 309100074 309100074)) (.spT (.spC (.spT (.lf 202390706 202390706) (.lf 221575858 223929268)) (.spT (.lf 201678608 201678608) (.lf 220711172 222848410))) (.lf 306676041 306676041)))) (.spC (.spC (.spT (.spC (.spT (.lf 201050516 201050516) (.lf 220327939 222220502)) (.spT (.lf 200504664 200504664) (.lf 219791077 221361524))) (.lf 304768461 304768461)) (.spT (.spC (.spT (.lf 200039533 200039533) (.lf 219468960 220853465)) (.spT (.lf 199653843 199653843) (.lf 219148099 220211743))) (.lf 303355823 303355823))) (.spC (.spT (.spC (.spT (.lf 199346537 199346537) (.lf 218829322 219748282)) (.spT (.lf 199116780 199116780) (.lf 218829322 219321298))) (.lf 302422514 302422514)) (.spT (.spC (.spT (.lf 198963952 198963952) (.lf 218722576 219114245)) (.spT (.lf 198887641 198887641) (.lf 218722576 218900753))) (.lf 301958366 301958366))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B0d_sub_202_p0 c4_B0d_sub_202_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B0d_sub_202_p2 c4_B0d_sub_202_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B0d_sub_202_p4 c4_B0d_sub_202_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B0d_sub_202_p6 c4_B0d_sub_202_p7)))

private theorem c4_B0d_sub_203_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 394795009 403742210) (.lf 436576770 447229349)) (.spT (.lf 391783951 399042428) (.lf 432313325 441260526))) (.spC (.lf 599282465 615303826) (.lf 599282465 615303826))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_203_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 388019980 394596110) (.lf 429084729 436498916)) (.spT (.lf 385375248 390703678) (.lf 426160101 432320875))) (.lf 591004192 601980400)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_203_p2 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383713355 387687900) (.lf 424322328 429125627)) (.spT (.lf 382777925 385099406) (.lf 423287900 426436115))) (.lf 585299518 590832209)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_203_p3 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 382031769 384043697) (.lf 422462777 424474705)) (.spT (.lf 382031769 382804804) (.lf 422462777 423235812))) (.lf 584158583 585757547)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_203 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 394795009 403742210) (.lf 436576770 447229349)) (.spT (.lf 391783951 399042428) (.lf 432313325 441260526))) (.spC (.lf 599282465 615303826) (.lf 599282465 615303826))) (.spT (.spC (.spT (.lf 388019980 394596110) (.lf 429084729 436498916)) (.spT (.lf 385375248 390703678) (.lf 426160101 432320875))) (.lf 591004192 601980400))) (.spC (.spT (.spC (.spT (.lf 383713355 387687900) (.lf 424322328 429125627)) (.spT (.lf 382777925 385099406) (.lf 423287900 426436115))) (.lf 585299518 590832209)) (.spT (.spC (.spT (.lf 382031769 384043697) (.lf 422462777 424474705)) (.spT (.lf 382031769 382804804) (.lf 422462777 423235812))) (.lf 584158583 585757547)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B0d_sub_203_p0 c4_B0d_sub_203_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B0d_sub_203_p2 c4_B0d_sub_203_p3))

private theorem c4_B0d_sub_204_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761287269 785995493) (.lf 918794979 953347435)) (.spT (.lf 750919543 766706033) (.lf 906282207 930160503))) (.spC (.lf 1138940322 1187728539) (.spT (.lf 1061230794 1092231758) (.lf 1136715829 1172157089)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_204_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 743732087 754046938) (.lf 822442395 834363578)) (.spT (.lf 743007202 746912378) (.lf 821640794 825545970))) (.spC (.lf 1128176659 1142312497) (.lf 1128176659 1142312497))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_204 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 761287269 785995493) (.lf 918794979 953347435)) (.spT (.lf 750919543 766706033) (.lf 906282207 930160503))) (.spC (.lf 1138940322 1187728539) (.spT (.lf 1061230794 1092231758) (.lf 1136715829 1172157089)))) (.spT (.spC (.spT (.lf 743732087 754046938) (.lf 822442395 834363578)) (.spT (.lf 743007202 746912378) (.lf 821640794 825545970))) (.spC (.lf 1128176659 1142312497) (.lf 1128176659 1142312497)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B0d_sub_204_p0 c4_B0d_sub_204_p1)

private theorem c4_B0d_sub_205_p0 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1434194060 1502853551) (.lf 1711184329 1807542847)) (.spT (.lf 1422795946 1445737728) (.lf 1704295359 1733356693))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_205_p1 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1972508819 2097457424) (.spC (.lf 2213956994 2371644335) (.lf 2213956994 2371644335))) (.spT (.lf 1968416477 2007808065) (.lf 2218049336 2265625608))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_205 :
    evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1434194060 1502853551) (.lf 1711184329 1807542847)) (.spT (.lf 1422795946 1445737728) (.lf 1704295359 1733356693))) (.spC (.spT (.lf 1972508819 2097457424) (.spC (.lf 2213956994 2371644335) (.lf 2213956994 2371644335))) (.spT (.lf 1968416477 2007808065) (.lf 2218049336 2265625608)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B0d_sub_205_p0 c4_B0d_sub_205_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 67681601 68536338) (.lf 67648554 68470243)) (.lf 89862520 89862520)) (.spT (.spC (.lf 67516605 68295264) (.lf 67450670 68262297)) (.lf 89578436 89578436))) (.spC (.spT (.spC (.lf 67318994 68098324) (.lf 67253253 68032583)) (.lf 89305500 89305500)) (.spT (.spC (.lf 67122155 67901930) (.lf 67089381 67836381)) (.lf 89043496 89043496)))) (.spC (.spC (.spT (.spC (.lf 66925312 67666974) (.lf 66925312 67666974)) (.lf 88792219 88792219)) (.spT (.spC (.lf 66794726 67423233) (.lf 66794726 67423233)) (.lf 88551476 88551476))) (.spC (.spT (.spC (.lf 66599166 67228262) (.lf 66599166 67228262)) (.lf 88321081 88321081)) (.spT (.spC (.lf 66469216 67060974) (.lf 66469216 67060974)) (.lf 88100861 88100861))))) (.spC (.spC (.spC (.spT (.spC (.lf 66310282 66901882) (.lf 66310282 66901882)) (.lf 87890650 87890650)) (.spT (.spC (.lf 66180833 66735238) (.lf 66180833 66735238)) (.lf 87690292 87690292))) (.spC (.spT (.spC (.lf 66052014 66569296) (.lf 66052014 66569296)) (.lf 87499638 87499638)) (.spT (.spC (.lf 65923069 66403301) (.lf 65923069 66403301)) (.lf 87318549 87318549)))) (.spC (.spC (.spT (.spC (.lf 65826736 66270136) (.lf 65826736 66270136)) (.lf 87146894 87146894)) (.spT (.spC (.lf 65698294 66141984) (.lf 65698294 66141984)) (.lf 86984549 86984549))) (.spC (.spT (.lf 65602244 65971868) (.lf 86831397 86831397)) (.spT (.spC (.lf 65506194 65987152) (.lf 65506194 65987152)) (.lf 86687329 86687329)))))) (.spC (.spC (.spC (.spC (.spT (.lf 65416079 65749956) (.lf 86552245 86552245)) (.spT (.spC (.lf 65320348 65765261) (.lf 65320348 65765261)) (.lf 86426048 86426048))) (.spC (.spT (.spC (.lf 65256652 65664691) (.lf 65256652 65664691)) (.lf 86308651 86308651)) (.spT (.spC (.lf 65192956 65564103) (.lf 65192956 65564103)) (.lf 86199971 86199971)))) (.spC (.spC (.spT (.spC (.lf 65129229 65463466) (.lf 65129229 65463466)) (.lf 86099935 86099935)) (.spT (.spC (.lf 65065657 65399894) (.lf 65065657 65399894)) (.lf 86008473 86008473))) (.spC (.spT (.lf 65033871 65294505) (.lf 85925521 85925521)) (.spT (.lf 64970393 65231026) (.lf 85851025 85851025))))) (.spC (.spC (.spC (.spT (.lf 64939287 65163369) (.lf 85784932 85784932)) (.spT (.lf 64907594 65094964) (.lf 85727198 85727198))) (.spC (.spT (.lf 64875916 65063304) (.lf 85677783 85677783)) (.spT (.lf 64875916 64989915) (.lf 85636656 85636656)))) (.spC (.spC (.spT (.lf 64844239 64958219) (.lf 85603786 85603786)) (.spT (.lf 64844239 64921543) (.lf 85579154 85579154))) (.spC (.spT (.lf 64844239 64884848) (.lf 85562741 85562741)) (.spT (.lf 64844239 64884848) (.lf 85554538 85554538))))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 111504761 111504761) (.lf 121207090 122974152)) (.spT (.lf 111152259 111152259) (.lf 120852684 122560677))) (.lf 165345996 165345996)) (.spT (.spC (.spT (.lf 110813589 110813589) (.lf 120498910 122129069)) (.spT (.lf 110488485 110488485) (.lf 120205154 121776562))) (.lf 164339892 164339892))) (.spC (.spT (.spC (.spT (.lf 110176692 110176692) (.lf 119894676 121407292)) (.spT (.lf 109877968 109877968) (.lf 119660506 121056038))) (.lf 163413632 163413632)) (.spT (.spC (.spT (.lf 109592086 109592086) (.lf 119310963 120688024)) (.spT (.lf 109318829 109318829) (.lf 119077933 120338480))) (.lf 162564350 162564350)))) (.spC (.spC (.spT (.spC (.spT (.lf 109057992 109057992) (.lf 118807947 120031144)) (.spT (.lf 108809380 108809380) (.lf 118518454 119741651))) (.lf 161789470 161789470)) (.spT (.spC (.spT (.lf 108572809 108572809) (.lf 118287255 119480639)) (.spT (.lf 108348108 108348108) (.lf 118114152 119192133))) (.lf 161086682 161086682))) (.spC (.spT (.spC (.spT (.lf 108135111 108135111) (.lf 117826487 118885046)) (.spT (.lf 107933667 107933667) (.lf 117711534 118655140))) (.lf 160453928 160453928)) (.spT (.spC (.spT (.lf 107743631 107743631) (.lf 117497858 118395002)) (.spT (.lf 107564866 107564866) (.lf 117326244 118223389))) (.lf 159889381 159889381))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 107397248 107397248) (.lf 117148466 118007200)) (.spT (.lf 107240658 107240658) (.lf 117034175 117778617))) (.lf 159391434 159391434)) (.spT (.spC (.spT (.lf 107094988 107094988) (.lf 116878603 117576599)) (.spT (.lf 106960134 106960134) (.lf 116764797 117405890))) (.lf 158958686 158958686))) (.spC (.spT (.spC (.spT (.lf 106836005 106836005) (.lf 116691691 117265580)) (.spT (.lf 106722515 106722515) (.lf 116634796 117151790))) (.lf 158589934 158589934)) (.spT (.spC (.spT (.lf 106619586 106619586) (.lf 116520895 117007731)) (.spT (.lf 106527148 106527148) (.lf 116407216 116837213))) (.lf 158284162 158284162)))) (.spC (.spC (.spT (.spC (.spT (.lf 106445137 106445137) (.lf 116351457 116761916)) (.spT (.lf 106373499 106373499) (.lf 116294672 116648347))) (.lf 158040531 158040531)) (.spT (.spC (.spT (.lf 106312184 106312184) (.lf 116237888 116524815)) (.spT (.lf 106261151 106261151) (.lf 116237888 116468086))) (.lf 157858382 157858382))) (.spC (.spT (.spC (.spT (.lf 106220366 106220366) (.lf 116237915 116391334)) (.spT (.lf 106189801 106189801) (.lf 116181186 116334605))) (.lf 157737221 157737221)) (.spT (.spC (.spT (.lf 106169436 106169436) (.lf 116181186 116257792)) (.spT (.lf 106159257 106159257) (.lf 116237915 116257792))) (.lf 157676722 157676722)))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 208561382 208561382) (.lf 227380319 231464285)) (.spT (.lf 207292319 207292319) (.lf 226272228 230023767))) (.lf 315617141 315617141)) (.spT (.spC (.spT (.lf 206123969 206123969) (.lf 225168448 228586378)) (.spT (.lf 205052716 205052716) (.lf 224071136 227159872))) (.lf 312068617 312068617))) (.spC (.spT (.spC (.spT (.lf 204075310 204075310) (.lf 223122130 226066002)) (.spT (.lf 203188839 203188839) (.lf 222253105 224762465))) (.lf 309100074 309100074)) (.spT (.spC (.spT (.lf 202390706 202390706) (.lf 221575858 223929268)) (.spT (.lf 201678608 201678608) (.lf 220711172 222848410))) (.lf 306676041 306676041)))) (.spC (.spC (.spT (.spC (.spT (.lf 201050516 201050516) (.lf 220327939 222220502)) (.spT (.lf 200504664 200504664) (.lf 219791077 221361524))) (.lf 304768461 304768461)) (.spT (.spC (.spT (.lf 200039533 200039533) (.lf 219468960 220853465)) (.spT (.lf 199653843 199653843) (.lf 219148099 220211743))) (.lf 303355823 303355823))) (.spC (.spT (.spC (.spT (.lf 199346537 199346537) (.lf 218829322 219748282)) (.spT (.lf 199116780 199116780) (.lf 218829322 219321298))) (.lf 302422514 302422514)) (.spT (.spC (.spT (.lf 198963952 198963952) (.lf 218722576 219114245)) (.spT (.lf 198887641 198887641) (.lf 218722576 218900753))) (.lf 301958366 301958366))))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 394795009 403742210) (.lf 436576770 447229349)) (.spT (.lf 391783951 399042428) (.lf 432313325 441260526))) (.spC (.lf 599282465 615303826) (.lf 599282465 615303826))) (.spT (.spC (.spT (.lf 388019980 394596110) (.lf 429084729 436498916)) (.spT (.lf 385375248 390703678) (.lf 426160101 432320875))) (.lf 591004192 601980400))) (.spC (.spT (.spC (.spT (.lf 383713355 387687900) (.lf 424322328 429125627)) (.spT (.lf 382777925 385099406) (.lf 423287900 426436115))) (.lf 585299518 590832209)) (.spT (.spC (.spT (.lf 382031769 384043697) (.lf 422462777 424474705)) (.spT (.lf 382031769 382804804) (.lf 422462777 423235812))) (.lf 584158583 585757547)))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 761287269 785995493) (.lf 918794979 953347435)) (.spT (.lf 750919543 766706033) (.lf 906282207 930160503))) (.spC (.lf 1138940322 1187728539) (.spT (.lf 1061230794 1092231758) (.lf 1136715829 1172157089)))) (.spT (.spC (.spT (.lf 743732087 754046938) (.lf 822442395 834363578)) (.spT (.lf 743007202 746912378) (.lf 821640794 825545970))) (.spC (.lf 1128176659 1142312497) (.lf 1128176659 1142312497)))) = true) ∧
    (evalC4Tree fn4_B0d_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1434194060 1502853551) (.lf 1711184329 1807542847)) (.spT (.lf 1422795946 1445737728) (.lf 1704295359 1733356693))) (.spC (.spT (.lf 1972508819 2097457424) (.spC (.lf 2213956994 2371644335) (.lf 2213956994 2371644335))) (.spT (.lf 1968416477 2007808065) (.lf 2218049336 2265625608)))) = true) :=
  ⟨c4_B0d_sub_200, c4_B0d_sub_201, c4_B0d_sub_202, c4_B0d_sub_203, c4_B0d_sub_204, c4_B0d_sub_205⟩
