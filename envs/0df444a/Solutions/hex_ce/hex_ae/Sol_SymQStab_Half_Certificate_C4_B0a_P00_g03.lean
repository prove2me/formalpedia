-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:24.918968+00:00
-- url     : https://prove2.me/submissions/c1785267-e9ad-433d-acb3-caffd69c727b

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_9_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 33778738 34139667) (.lf 33778738 34139667)) (.lf 37761384 38196066)) (.lf 37651078 38085760)) (.lf 37475581 37475581)) (.spC (.lf 36707733 37142415) (.spC (.lf 36564343 36963178) (.lf 36564343 36963178)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_9_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36227277 36626759) (.lf 36227277 36626759)) (.spC (.lf 35927587 36327068) (.lf 35927587 36327068))) (.spC (.spC (.lf 35649003 36030566) (.lf 35649003 36030566)) (.spC (.lf 35388918 35753142) (.lf 35388918 35753142)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_9_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 35139116 35503543) (.lf 35253680 35253680)) (.spC (.lf 34899609 35246928) (.spT (.lf 30968346 30968346) (.lf 34848486 35195806)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_9_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30854061 30854061) (.lf 34729659 35076929)) (.spT (.lf 30742927 30742927) (.lf 34628110 34958456))) (.spC (.spT (.lf 30634827 30634827) (.lf 34509933 34857302)) (.spT (.lf 30529649 30529649) (.lf 34425804 34756347)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_9_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30427286 30427286) (.lf 34325310 34655489)) (.spT (.lf 30327637 30327637) (.lf 34224943 34571850))) (.spC (.spT (.lf 30230605 30230605) (.lf 34124740 34454952)) (.spT (.lf 30136099 30136099) (.lf 34041509 34371721)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_9_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 30044030 30044030) (.lf 33942164 34272376)) (.spT (.lf 29954315 29954315) (.lf 33859378 34189590))) (.spC (.spT (.lf 29866873 29866873) (.lf 33760398 34090545)) (.spT (.lf 29781627 29781627) (.lf 33694460 34024607)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33778738 34139667) (.lf 33778738 34139667)) (.lf 37761384 38196066)) (.lf 37651078 38085760)) (.lf 37475581 37475581)) (.spC (.lf 36707733 37142415) (.spC (.lf 36564343 36963178) (.lf 36564343 36963178)))) (.spC (.spC (.spC (.lf 36227277 36626759) (.lf 36227277 36626759)) (.spC (.lf 35927587 36327068) (.lf 35927587 36327068))) (.spC (.spC (.lf 35649003 36030566) (.lf 35649003 36030566)) (.spC (.lf 35388918 35753142) (.lf 35388918 35753142))))) (.spC (.spC (.spC (.spC (.lf 35139116 35503543) (.lf 35253680 35253680)) (.spC (.lf 34899609 35246928) (.spT (.lf 30968346 30968346) (.lf 34848486 35195806)))) (.spC (.spC (.spT (.lf 30854061 30854061) (.lf 34729659 35076929)) (.spT (.lf 30742927 30742927) (.lf 34628110 34958456))) (.spC (.spT (.lf 30634827 30634827) (.lf 34509933 34857302)) (.spT (.lf 30529649 30529649) (.lf 34425804 34756347))))) (.spC (.spC (.spC (.spT (.lf 30427286 30427286) (.lf 34325310 34655489)) (.spT (.lf 30327637 30327637) (.lf 34224943 34571850))) (.spC (.spT (.lf 30230605 30230605) (.lf 34124740 34454952)) (.spT (.lf 30136099 30136099) (.lf 34041509 34371721)))) (.spC (.spC (.spT (.lf 30044030 30044030) (.lf 33942164 34272376)) (.spT (.lf 29954315 29954315) (.lf 33859378 34189590))) (.spC (.spT (.lf 29866873 29866873) (.lf 33760398 34090545)) (.spT (.lf 29781627 29781627) (.lf 33694460 34024607))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B0a_sub_9_p0 c4_B0a_sub_9_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B0a_sub_9_p2 c4_B0a_sub_9_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B0a_sub_9_p4 c4_B0a_sub_9_p5)))

private theorem c4_B0a_sub_10_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29698505 29698505) (.lf 33610309 33938933)) (.spT (.lf 29617436 29617436) (.lf 33544760 33856997))) (.spC (.spT (.lf 29538354 29538354) (.lf 33462951 33791512)) (.spT (.lf 29461194 29461194) (.lf 33381334 33693571)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29385895 29385895) (.lf 33316421 33628714)) (.spT (.lf 29312398 29312398) (.lf 33235161 33547454))) (.spC (.spT (.lf 29240646 29240646) (.lf 33170343 33482605)) (.spT (.lf 29170586 29170586) (.lf 33121778 33417851)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29102165 29102165) (.lf 33041126 33353483)) (.spT (.lf 29035333 29035333) (.lf 32976656 33289012))) (.spC (.spT (.lf 28970043 28970043) (.lf 32912311 33224668)) (.spT (.lf 28906249 28906249) (.lf 32864147 33160448)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28843905 28843905) (.lf 32799950 33096275)) (.spT (.lf 28782971 28782971) (.lf 32735950 33032275))) (.spC (.spT (.lf 28723405 28723405) (.lf 32688060 32984385)) (.spT (.lf 28665167 28665167) (.lf 32624278 32920603)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28608219 28608219) (.lf 32577918 32874141)) (.spT (.lf 28552526 28552526) (.lf 32514352 32810574))) (.spC (.spT (.lf 28498052 28498052) (.lf 32466731 32762954)) (.spT (.lf 28444763 28444763) (.lf 32419218 32715441)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28392627 28392627) (.lf 32371829 32652215)) (.spT (.lf 28341611 28341611) (.lf 32324456 32604841))) (.spC (.spT (.lf 28291687 28291687) (.lf 32277159 32557568)) (.spT (.lf 28242824 28242824) (.lf 32229901 32510310)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28194994 28194994) (.lf 32182948 32463303)) (.spT (.lf 28148170 28148170) (.lf 32135851 32416206))) (.spC (.spT (.lf 28102326 28102326) (.lf 32088830 32369223)) (.spT (.lf 28057436 28057436) (.lf 32057509 32337902)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_10_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28013475 28013475) (.lf 32010488 32290897)) (.spT (.lf 27970420 27970420) (.lf 31963621 32244029))) (.spC (.spT (.lf 27928249 27928249) (.lf 31932452 32212860)) (.spT (.lf 27886937 27886937) (.lf 31885699 32166107)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 29698505 29698505) (.lf 33610309 33938933)) (.spT (.lf 29617436 29617436) (.lf 33544760 33856997))) (.spC (.spT (.lf 29538354 29538354) (.lf 33462951 33791512)) (.spT (.lf 29461194 29461194) (.lf 33381334 33693571)))) (.spC (.spC (.spT (.lf 29385895 29385895) (.lf 33316421 33628714)) (.spT (.lf 29312398 29312398) (.lf 33235161 33547454))) (.spC (.spT (.lf 29240646 29240646) (.lf 33170343 33482605)) (.spT (.lf 29170586 29170586) (.lf 33121778 33417851))))) (.spC (.spC (.spC (.spT (.lf 29102165 29102165) (.lf 33041126 33353483)) (.spT (.lf 29035333 29035333) (.lf 32976656 33289012))) (.spC (.spT (.lf 28970043 28970043) (.lf 32912311 33224668)) (.spT (.lf 28906249 28906249) (.lf 32864147 33160448)))) (.spC (.spC (.spT (.lf 28843905 28843905) (.lf 32799950 33096275)) (.spT (.lf 28782971 28782971) (.lf 32735950 33032275))) (.spC (.spT (.lf 28723405 28723405) (.lf 32688060 32984385)) (.spT (.lf 28665167 28665167) (.lf 32624278 32920603)))))) (.spC (.spC (.spC (.spC (.spT (.lf 28608219 28608219) (.lf 32577918 32874141)) (.spT (.lf 28552526 28552526) (.lf 32514352 32810574))) (.spC (.spT (.lf 28498052 28498052) (.lf 32466731 32762954)) (.spT (.lf 28444763 28444763) (.lf 32419218 32715441)))) (.spC (.spC (.spT (.lf 28392627 28392627) (.lf 32371829 32652215)) (.spT (.lf 28341611 28341611) (.lf 32324456 32604841))) (.spC (.spT (.lf 28291687 28291687) (.lf 32277159 32557568)) (.spT (.lf 28242824 28242824) (.lf 32229901 32510310))))) (.spC (.spC (.spC (.spT (.lf 28194994 28194994) (.lf 32182948 32463303)) (.spT (.lf 28148170 28148170) (.lf 32135851 32416206))) (.spC (.spT (.lf 28102326 28102326) (.lf 32088830 32369223)) (.spT (.lf 28057436 28057436) (.lf 32057509 32337902)))) (.spC (.spC (.spT (.lf 28013475 28013475) (.lf 32010488 32290897)) (.spT (.lf 27970420 27970420) (.lf 31963621 32244029))) (.spC (.spT (.lf 27928249 27928249) (.lf 31932452 32212860)) (.spT (.lf 27886937 27886937) (.lf 31885699 32166107))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) c4_B0a_sub_10_p0 c4_B0a_sub_10_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B0a_sub_10_p2 c4_B0a_sub_10_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B0a_sub_10_p4 c4_B0a_sub_10_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B0a_sub_10_p6 c4_B0a_sub_10_p7)))

private theorem c4_B0a_sub_11_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 53542716 54443771) (.lf 53542716 54443771)) (.spC (.lf 69389439 70890748) (.lf 69389439 70890748))) (.spT (.lf 53590518 53590518) (.lf 61106977 62218208))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.lf 53224146 53224146) (.lf 60751069 61862387)) (.spT (.lf 52883793 52883793) (.lf 60425405 61507118))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52567104 52567104) (.lf 60101671 61184818)) (.spT (.lf 52271994 52271994) (.lf 59808777 60891924))) (.spC (.spT (.lf 51996617 51996617) (.lf 59575602 60600454)) (.spT (.lf 51739325 51739325) (.lf 59343564 60368417)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51498646 51498646) (.lf 59088903 60113122)) (.spT (.lf 51273263 51273263) (.lf 58858537 59882756))) (.spC (.spT (.lf 51061991 51061991) (.lf 58686350 59681872)) (.spT (.lf 50863762 50863762) (.lf 58486153 59481675)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50677610 50677610) (.lf 58314967 59282125)) (.spT (.lf 50502662 50502662) (.lf 58172805 59139963))) (.spC (.spT (.lf 50338126 50338126) (.lf 58002764 58941573)) (.spT (.lf 50183279 50183279) (.lf 57861294 58828397)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 50037463 50037463) (.lf 57708928 58647464)) (.spT (.lf 49900077 49900077) (.lf 57596325 58534861))) (.spC (.spT (.lf 49770572 49770572) (.lf 57483942 58422478)) (.spT (.lf 49648442 49648442) (.lf 57371778 58310314)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49533224 49533224) (.lf 57259982 58198422)) (.spT (.lf 49424491 49424491) (.lf 57176187 58086695))) (.spC (.spT (.lf 49321851 49321851) (.lf 57064623 57975172)) (.spT (.lf 49224941 49224941) (.lf 56981073 57891622)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 49133424 49133424) (.lf 56898453 57809192)) (.spT (.lf 49046991 49046991) (.lf 56842915 57725885))) (.spC (.spT (.lf 48965353 48965353) (.lf 56759676 57642673)) (.spT (.lf 48888244 48888244) (.lf 56704274 57587271)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_11_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 48815414 48815414) (.lf 56649074 57532152)) (.spT (.lf 48746633 48746633) (.lf 56566173 57449251))) (.spC (.spT (.lf 48681684 48681684) (.lf 56510959 57394037)) (.spT (.lf 48620367 48620367) (.lf 56483379 57338878)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 53542716 54443771) (.lf 53542716 54443771)) (.spC (.lf 69389439 70890748) (.lf 69389439 70890748))) (.spT (.lf 53590518 53590518) (.lf 61106977 62218208))) (.spC (.spT (.lf 53224146 53224146) (.lf 60751069 61862387)) (.spT (.lf 52883793 52883793) (.lf 60425405 61507118)))) (.spC (.spC (.spT (.lf 52567104 52567104) (.lf 60101671 61184818)) (.spT (.lf 52271994 52271994) (.lf 59808777 60891924))) (.spC (.spT (.lf 51996617 51996617) (.lf 59575602 60600454)) (.spT (.lf 51739325 51739325) (.lf 59343564 60368417))))) (.spC (.spC (.spC (.spT (.lf 51498646 51498646) (.lf 59088903 60113122)) (.spT (.lf 51273263 51273263) (.lf 58858537 59882756))) (.spC (.spT (.lf 51061991 51061991) (.lf 58686350 59681872)) (.spT (.lf 50863762 50863762) (.lf 58486153 59481675)))) (.spC (.spC (.spT (.lf 50677610 50677610) (.lf 58314967 59282125)) (.spT (.lf 50502662 50502662) (.lf 58172805 59139963))) (.spC (.spT (.lf 50338126 50338126) (.lf 58002764 58941573)) (.spT (.lf 50183279 50183279) (.lf 57861294 58828397)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50037463 50037463) (.lf 57708928 58647464)) (.spT (.lf 49900077 49900077) (.lf 57596325 58534861))) (.spC (.spT (.lf 49770572 49770572) (.lf 57483942 58422478)) (.spT (.lf 49648442 49648442) (.lf 57371778 58310314)))) (.spC (.spC (.spT (.lf 49533224 49533224) (.lf 57259982 58198422)) (.spT (.lf 49424491 49424491) (.lf 57176187 58086695))) (.spC (.spT (.lf 49321851 49321851) (.lf 57064623 57975172)) (.spT (.lf 49224941 49224941) (.lf 56981073 57891622))))) (.spC (.spC (.spC (.spT (.lf 49133424 49133424) (.lf 56898453 57809192)) (.spT (.lf 49046991 49046991) (.lf 56842915 57725885))) (.spC (.spT (.lf 48965353 48965353) (.lf 56759676 57642673)) (.spT (.lf 48888244 48888244) (.lf 56704274 57587271)))) (.spC (.spC (.spT (.lf 48815414 48815414) (.lf 56649074 57532152)) (.spT (.lf 48746633 48746633) (.lf 56566173 57449251))) (.spC (.spT (.lf 48681684 48681684) (.lf 56510959 57394037)) (.spT (.lf 48620367 48620367) (.lf 56483379 57338878))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B0a_sub_11_p0 c4_B0a_sub_11_p1) c4_B0a_sub_11_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B0a_sub_11_p3 c4_B0a_sub_11_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B0a_sub_11_p5 c4_B0a_sub_11_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B0a_sub_11_p7 c4_B0a_sub_11_p8)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 33778738 34139667) (.lf 33778738 34139667)) (.lf 37761384 38196066)) (.lf 37651078 38085760)) (.lf 37475581 37475581)) (.spC (.lf 36707733 37142415) (.spC (.lf 36564343 36963178) (.lf 36564343 36963178)))) (.spC (.spC (.spC (.lf 36227277 36626759) (.lf 36227277 36626759)) (.spC (.lf 35927587 36327068) (.lf 35927587 36327068))) (.spC (.spC (.lf 35649003 36030566) (.lf 35649003 36030566)) (.spC (.lf 35388918 35753142) (.lf 35388918 35753142))))) (.spC (.spC (.spC (.spC (.lf 35139116 35503543) (.lf 35253680 35253680)) (.spC (.lf 34899609 35246928) (.spT (.lf 30968346 30968346) (.lf 34848486 35195806)))) (.spC (.spC (.spT (.lf 30854061 30854061) (.lf 34729659 35076929)) (.spT (.lf 30742927 30742927) (.lf 34628110 34958456))) (.spC (.spT (.lf 30634827 30634827) (.lf 34509933 34857302)) (.spT (.lf 30529649 30529649) (.lf 34425804 34756347))))) (.spC (.spC (.spC (.spT (.lf 30427286 30427286) (.lf 34325310 34655489)) (.spT (.lf 30327637 30327637) (.lf 34224943 34571850))) (.spC (.spT (.lf 30230605 30230605) (.lf 34124740 34454952)) (.spT (.lf 30136099 30136099) (.lf 34041509 34371721)))) (.spC (.spC (.spT (.lf 30044030 30044030) (.lf 33942164 34272376)) (.spT (.lf 29954315 29954315) (.lf 33859378 34189590))) (.spC (.spT (.lf 29866873 29866873) (.lf 33760398 34090545)) (.spT (.lf 29781627 29781627) (.lf 33694460 34024607))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 29698505 29698505) (.lf 33610309 33938933)) (.spT (.lf 29617436 29617436) (.lf 33544760 33856997))) (.spC (.spT (.lf 29538354 29538354) (.lf 33462951 33791512)) (.spT (.lf 29461194 29461194) (.lf 33381334 33693571)))) (.spC (.spC (.spT (.lf 29385895 29385895) (.lf 33316421 33628714)) (.spT (.lf 29312398 29312398) (.lf 33235161 33547454))) (.spC (.spT (.lf 29240646 29240646) (.lf 33170343 33482605)) (.spT (.lf 29170586 29170586) (.lf 33121778 33417851))))) (.spC (.spC (.spC (.spT (.lf 29102165 29102165) (.lf 33041126 33353483)) (.spT (.lf 29035333 29035333) (.lf 32976656 33289012))) (.spC (.spT (.lf 28970043 28970043) (.lf 32912311 33224668)) (.spT (.lf 28906249 28906249) (.lf 32864147 33160448)))) (.spC (.spC (.spT (.lf 28843905 28843905) (.lf 32799950 33096275)) (.spT (.lf 28782971 28782971) (.lf 32735950 33032275))) (.spC (.spT (.lf 28723405 28723405) (.lf 32688060 32984385)) (.spT (.lf 28665167 28665167) (.lf 32624278 32920603)))))) (.spC (.spC (.spC (.spC (.spT (.lf 28608219 28608219) (.lf 32577918 32874141)) (.spT (.lf 28552526 28552526) (.lf 32514352 32810574))) (.spC (.spT (.lf 28498052 28498052) (.lf 32466731 32762954)) (.spT (.lf 28444763 28444763) (.lf 32419218 32715441)))) (.spC (.spC (.spT (.lf 28392627 28392627) (.lf 32371829 32652215)) (.spT (.lf 28341611 28341611) (.lf 32324456 32604841))) (.spC (.spT (.lf 28291687 28291687) (.lf 32277159 32557568)) (.spT (.lf 28242824 28242824) (.lf 32229901 32510310))))) (.spC (.spC (.spC (.spT (.lf 28194994 28194994) (.lf 32182948 32463303)) (.spT (.lf 28148170 28148170) (.lf 32135851 32416206))) (.spC (.spT (.lf 28102326 28102326) (.lf 32088830 32369223)) (.spT (.lf 28057436 28057436) (.lf 32057509 32337902)))) (.spC (.spC (.spT (.lf 28013475 28013475) (.lf 32010488 32290897)) (.spT (.lf 27970420 27970420) (.lf 31963621 32244029))) (.spC (.spT (.lf 27928249 27928249) (.lf 31932452 32212860)) (.spT (.lf 27886937 27886937) (.lf 31885699 32166107))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 53542716 54443771) (.lf 53542716 54443771)) (.spC (.lf 69389439 70890748) (.lf 69389439 70890748))) (.spT (.lf 53590518 53590518) (.lf 61106977 62218208))) (.spC (.spT (.lf 53224146 53224146) (.lf 60751069 61862387)) (.spT (.lf 52883793 52883793) (.lf 60425405 61507118)))) (.spC (.spC (.spT (.lf 52567104 52567104) (.lf 60101671 61184818)) (.spT (.lf 52271994 52271994) (.lf 59808777 60891924))) (.spC (.spT (.lf 51996617 51996617) (.lf 59575602 60600454)) (.spT (.lf 51739325 51739325) (.lf 59343564 60368417))))) (.spC (.spC (.spC (.spT (.lf 51498646 51498646) (.lf 59088903 60113122)) (.spT (.lf 51273263 51273263) (.lf 58858537 59882756))) (.spC (.spT (.lf 51061991 51061991) (.lf 58686350 59681872)) (.spT (.lf 50863762 50863762) (.lf 58486153 59481675)))) (.spC (.spC (.spT (.lf 50677610 50677610) (.lf 58314967 59282125)) (.spT (.lf 50502662 50502662) (.lf 58172805 59139963))) (.spC (.spT (.lf 50338126 50338126) (.lf 58002764 58941573)) (.spT (.lf 50183279 50183279) (.lf 57861294 58828397)))))) (.spC (.spC (.spC (.spC (.spT (.lf 50037463 50037463) (.lf 57708928 58647464)) (.spT (.lf 49900077 49900077) (.lf 57596325 58534861))) (.spC (.spT (.lf 49770572 49770572) (.lf 57483942 58422478)) (.spT (.lf 49648442 49648442) (.lf 57371778 58310314)))) (.spC (.spC (.spT (.lf 49533224 49533224) (.lf 57259982 58198422)) (.spT (.lf 49424491 49424491) (.lf 57176187 58086695))) (.spC (.spT (.lf 49321851 49321851) (.lf 57064623 57975172)) (.spT (.lf 49224941 49224941) (.lf 56981073 57891622))))) (.spC (.spC (.spC (.spT (.lf 49133424 49133424) (.lf 56898453 57809192)) (.spT (.lf 49046991 49046991) (.lf 56842915 57725885))) (.spC (.spT (.lf 48965353 48965353) (.lf 56759676 57642673)) (.spT (.lf 48888244 48888244) (.lf 56704274 57587271)))) (.spC (.spC (.spT (.lf 48815414 48815414) (.lf 56649074 57532152)) (.spT (.lf 48746633 48746633) (.lf 56566173 57449251))) (.spC (.spT (.lf 48681684 48681684) (.lf 56510959 57394037)) (.spT (.lf 48620367 48620367) (.lf 56483379 57338878))))))) = true) :=
  ⟨c4_B0a_sub_9, c4_B0a_sub_10, c4_B0a_sub_11⟩
