-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P04_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:25.965954+00:00
-- url     : https://prove2.me/submissions/cff72cc1-a15f-4a61-852f-164e8eb52ea4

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

private theorem c4_B2b_sub_86_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40768354 40768354) (.lf 42563122 48439275)) (.spT (.lf 40682976 40682976) (.lf 42480072 48314700))) (.spC (.spT (.lf 40599420 40599420) (.lf 42417845 48231731)) (.spT (.lf 40517647 40517647) (.lf 42355740 48148924)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40437618 40437618) (.lf 42293916 48025216)) (.spT (.lf 40359296 40359296) (.lf 42232022 47942692))) (.spC (.spT (.lf 40282644 40282644) (.lf 42170230 47839727)) (.spT (.lf 40207629 40207629) (.lf 42108487 47736822)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40134216 40134216) (.lf 42047522 47655694)) (.spT (.lf 40062371 40062371) (.lf 41985959 47573610))) (.spC (.spT (.lf 39992064 39992064) (.lf 41944917 47471065)) (.spT (.lf 39923261 39923261) (.lf 41883534 47389222)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39855935 39855935) (.lf 41842811 47328028)) (.spT (.lf 39790054 39790054) (.lf 41781578 47225972))) (.spC (.spT (.lf 39725590 39725590) (.lf 41740756 47164729)) (.spT (.lf 39662516 39662516) (.lf 41679642 47083244)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39600804 39600804) (.lf 41638167 47001474)) (.spT (.lf 39540428 39540428) (.lf 41597525 46920189))) (.spC (.spT (.lf 39481363 39481363) (.lf 41556922 46859305)) (.spT (.lf 39423583 39423583) (.lf 41516359 46778178)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39367064 39367064) (.lf 41475993 46717590)) (.spT (.lf 39311783 39311783) (.lf 41415297 46636662))) (.spC (.spT (.lf 39257716 39257716) (.lf 41395064 46575995)) (.spT (.lf 39204842 39204842) (.lf 41354659 46515387)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39153138 39153138) (.lf 41314529 46455251)) (.spT (.lf 39102584 39102584) (.lf 41294366 46394761))) (.spC (.spT (.lf 39053157 39053157) (.lf 41233915 46314206)) (.spT (.lf 39004839 39004839) (.lf 41213792 46273958)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_86_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38957610 38957610) (.lf 41173514 46213469)) (.spT (.lf 38911450 38911450) (.lf 41133325 46153185))) (.spC (.spT (.lf 38866341 38866341) (.lf 41113231 46092922)) (.spT (.lf 38822265 38822265) (.lf 41073101 46032727)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_86 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40768354 40768354) (.lf 42563122 48439275)) (.spT (.lf 40682976 40682976) (.lf 42480072 48314700))) (.spC (.spT (.lf 40599420 40599420) (.lf 42417845 48231731)) (.spT (.lf 40517647 40517647) (.lf 42355740 48148924)))) (.spC (.spC (.spT (.lf 40437618 40437618) (.lf 42293916 48025216)) (.spT (.lf 40359296 40359296) (.lf 42232022 47942692))) (.spC (.spT (.lf 40282644 40282644) (.lf 42170230 47839727)) (.spT (.lf 40207629 40207629) (.lf 42108487 47736822))))) (.spC (.spC (.spC (.spT (.lf 40134216 40134216) (.lf 42047522 47655694)) (.spT (.lf 40062371 40062371) (.lf 41985959 47573610))) (.spC (.spT (.lf 39992064 39992064) (.lf 41944917 47471065)) (.spT (.lf 39923261 39923261) (.lf 41883534 47389222)))) (.spC (.spC (.spT (.lf 39855935 39855935) (.lf 41842811 47328028)) (.spT (.lf 39790054 39790054) (.lf 41781578 47225972))) (.spC (.spT (.lf 39725590 39725590) (.lf 41740756 47164729)) (.spT (.lf 39662516 39662516) (.lf 41679642 47083244)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39600804 39600804) (.lf 41638167 47001474)) (.spT (.lf 39540428 39540428) (.lf 41597525 46920189))) (.spC (.spT (.lf 39481363 39481363) (.lf 41556922 46859305)) (.spT (.lf 39423583 39423583) (.lf 41516359 46778178)))) (.spC (.spC (.spT (.lf 39367064 39367064) (.lf 41475993 46717590)) (.spT (.lf 39311783 39311783) (.lf 41415297 46636662))) (.spC (.spT (.lf 39257716 39257716) (.lf 41395064 46575995)) (.spT (.lf 39204842 39204842) (.lf 41354659 46515387))))) (.spC (.spC (.spC (.spT (.lf 39153138 39153138) (.lf 41314529 46455251)) (.spT (.lf 39102584 39102584) (.lf 41294366 46394761))) (.spC (.spT (.lf 39053157 39053157) (.lf 41233915 46314206)) (.spT (.lf 39004839 39004839) (.lf 41213792 46273958)))) (.spC (.spC (.spT (.lf 38957610 38957610) (.lf 41173514 46213469)) (.spT (.lf 38911450 38911450) (.lf 41133325 46153185))) (.spC (.spT (.lf 38866341 38866341) (.lf 41113231 46092922)) (.spT (.lf 38822265 38822265) (.lf 41073101 46032727))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B2b_sub_86_p0 c4_B2b_sub_86_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B2b_sub_86_p2 c4_B2b_sub_86_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B2b_sub_86_p4 c4_B2b_sub_86_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B2b_sub_86_p6 c4_B2b_sub_86_p7)))

private theorem c4_B2b_sub_87_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38779204 38779204) (.lf 41058561 45980634)) (.spT (.lf 38737140 38737140) (.lf 41018484 45920519))) (.spC (.spT (.lf 38696057 38696057) (.lf 40998446 45880462)) (.spT (.lf 38655938 38655938) (.lf 40978437 45840444)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38616767 38616767) (.lf 40938497 45780573)) (.spT (.lf 38578529 38578529) (.lf 40918507 45740594))) (.spC (.spT (.lf 38541207 38541207) (.lf 40898557 45680703)) (.spT (.lf 38504788 38504788) (.lf 40878587 45640763)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38469257 38469257) (.lf 40858626 45600881)) (.spT (.lf 38434599 38434599) (.lf 40838686 45561000))) (.spC (.spT (.lf 38400800 38400800) (.lf 40818745 45501197)) (.spT (.lf 38367848 38367848) (.lf 40798824 45461354)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38335727 38335727) (.lf 40778902 45421531)) (.spT (.lf 38304427 38304427) (.lf 40759000 45381727))) (.spC (.spT (.lf 38273934 38273934) (.lf 40739099 45341943)) (.spT (.lf 38244235 38244235) (.lf 40719216 45302178)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38215318 38215318) (.lf 40699527 45262529)) (.spT (.lf 38187173 38187173) (.lf 40699527 45242656))) (.spC (.spT (.lf 38159786 38159786) (.lf 40679664 45202930)) (.spT (.lf 38133148 38133148) (.lf 40659801 45163204)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38107246 38107246) (.lf 40659801 45143350)) (.spT (.lf 38082070 38082070) (.lf 40639957 45103663))) (.spC (.spT (.lf 38057610 38057610) (.lf 40620114 45063965)) (.spT (.lf 38033855 38033855) (.lf 40620114 45044131)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38010795 38010795) (.lf 40600212 45004269)) (.spT (.lf 37988420 37988420) (.lf 40600212 44984445))) (.spC (.spT (.lf 37966721 37966721) (.lf 40580388 44944787)) (.spT (.lf 37945688 37945688) (.lf 40580388 44924972)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_87_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37925312 37925312) (.lf 40580388 44905158)) (.spT (.lf 37905583 37905583) (.lf 40560573 44865528))) (.spC (.spT (.lf 37886494 37886494) (.lf 40560583 44845733)) (.spT (.lf 37868035 37868035) (.lf 40560583 44825928)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_87 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38779204 38779204) (.lf 41058561 45980634)) (.spT (.lf 38737140 38737140) (.lf 41018484 45920519))) (.spC (.spT (.lf 38696057 38696057) (.lf 40998446 45880462)) (.spT (.lf 38655938 38655938) (.lf 40978437 45840444)))) (.spC (.spC (.spT (.lf 38616767 38616767) (.lf 40938497 45780573)) (.spT (.lf 38578529 38578529) (.lf 40918507 45740594))) (.spC (.spT (.lf 38541207 38541207) (.lf 40898557 45680703)) (.spT (.lf 38504788 38504788) (.lf 40878587 45640763))))) (.spC (.spC (.spC (.spT (.lf 38469257 38469257) (.lf 40858626 45600881)) (.spT (.lf 38434599 38434599) (.lf 40838686 45561000))) (.spC (.spT (.lf 38400800 38400800) (.lf 40818745 45501197)) (.spT (.lf 38367848 38367848) (.lf 40798824 45461354)))) (.spC (.spC (.spT (.lf 38335727 38335727) (.lf 40778902 45421531)) (.spT (.lf 38304427 38304427) (.lf 40759000 45381727))) (.spC (.spT (.lf 38273934 38273934) (.lf 40739099 45341943)) (.spT (.lf 38244235 38244235) (.lf 40719216 45302178)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38215318 38215318) (.lf 40699527 45262529)) (.spT (.lf 38187173 38187173) (.lf 40699527 45242656))) (.spC (.spT (.lf 38159786 38159786) (.lf 40679664 45202930)) (.spT (.lf 38133148 38133148) (.lf 40659801 45163204)))) (.spC (.spC (.spT (.lf 38107246 38107246) (.lf 40659801 45143350)) (.spT (.lf 38082070 38082070) (.lf 40639957 45103663))) (.spC (.spT (.lf 38057610 38057610) (.lf 40620114 45063965)) (.spT (.lf 38033855 38033855) (.lf 40620114 45044131))))) (.spC (.spC (.spC (.spT (.lf 38010795 38010795) (.lf 40600212 45004269)) (.spT (.lf 37988420 37988420) (.lf 40600212 44984445))) (.spC (.spT (.lf 37966721 37966721) (.lf 40580388 44944787)) (.spT (.lf 37945688 37945688) (.lf 40580388 44924972)))) (.spC (.spC (.spT (.lf 37925312 37925312) (.lf 40580388 44905158)) (.spT (.lf 37905583 37905583) (.lf 40560573 44865528))) (.spC (.spT (.lf 37886494 37886494) (.lf 40560583 44845733)) (.spT (.lf 37868035 37868035) (.lf 40560583 44825928))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B2b_sub_87_p0 c4_B2b_sub_87_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B2b_sub_87_p2 c4_B2b_sub_87_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B2b_sub_87_p4 c4_B2b_sub_87_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B2b_sub_87_p6 c4_B2b_sub_87_p7)))

private theorem c4_B2b_sub_88_p0 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66778809 66778809) (.lf 71259661 81428714)) (.spT (.lf 66601529 66601529) (.lf 71155379 81185388))) (.spC (.spT (.lf 66433784 66433784) (.lf 71051096 80942266)) (.spT (.lf 66275174 66275174) (.lf 70947119 80768971)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p1 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66125322 66125322) (.lf 70843749 80527368)) (.spT (.lf 65983872 65983872) (.lf 70740075 80354578))) (.spC (.spT (.lf 65850489 65850489) (.lf 70671027 80181991)) (.spT (.lf 65724857 65724857) (.lf 70567555 79975048)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p2 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65606676 65606676) (.lf 70498757 79837804)) (.spT (.lf 65495665 65495665) (.lf 70429944 79700178))) (.spC (.spT (.lf 65391555 65391555) (.lf 70361232 79528314)) (.spT (.lf 65294093 65294093) (.lf 70326876 79390890)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p3 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65203039 65203039) (.lf 70292586 79288023)) (.spT (.lf 65118166 65118166) (.lf 70258281 79150799))) (.spC (.spT (.lf 65039257 65039257) (.lf 70223975 79047932)) (.spT (.lf 64966107 64966107) (.lf 70189703 78945115)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p4 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64898522 64898522) (.lf 70157200 78812211)) (.spT (.lf 64836317 64836317) (.lf 70157200 78743732))) (.spC (.spT (.lf 64779316 64779316) (.lf 70122960 78641013)) (.spT (.lf 64727351 64727351) (.lf 70122960 78572533)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p5 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64680262 64680262) (.lf 70122960 78504054)) (.spT (.lf 64637898 64637898) (.lf 70122960 78401335))) (.spC (.spT (.lf 64600115 64600115) (.lf 70122960 78367095)) (.spT (.lf 64566773 64566773) (.lf 70122960 78298615)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p6 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64537742 64537742) (.lf 70157150 78230052)) (.spT (.lf 64512896 64512896) (.lf 70157150 78195796))) (.spC (.spT (.lf 64492114 64492114) (.lf 70191406 78161556)) (.spT (.lf 64475283 64475283) (.lf 70225679 78127283)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_88_p7 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64462292 64462292) (.lf 70259986 78093043)) (.spT (.lf 64453038 64453038) (.lf 70294293 78058737))) (.spC (.spT (.lf 64447420 64447420) (.lf 70328633 78024430)) (.spT (.lf 64445342 64445342) (.lf 70362973 77990090)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_88 :
    evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66778809 66778809) (.lf 71259661 81428714)) (.spT (.lf 66601529 66601529) (.lf 71155379 81185388))) (.spC (.spT (.lf 66433784 66433784) (.lf 71051096 80942266)) (.spT (.lf 66275174 66275174) (.lf 70947119 80768971)))) (.spC (.spC (.spT (.lf 66125322 66125322) (.lf 70843749 80527368)) (.spT (.lf 65983872 65983872) (.lf 70740075 80354578))) (.spC (.spT (.lf 65850489 65850489) (.lf 70671027 80181991)) (.spT (.lf 65724857 65724857) (.lf 70567555 79975048))))) (.spC (.spC (.spC (.spT (.lf 65606676 65606676) (.lf 70498757 79837804)) (.spT (.lf 65495665 65495665) (.lf 70429944 79700178))) (.spC (.spT (.lf 65391555 65391555) (.lf 70361232 79528314)) (.spT (.lf 65294093 65294093) (.lf 70326876 79390890)))) (.spC (.spC (.spT (.lf 65203039 65203039) (.lf 70292586 79288023)) (.spT (.lf 65118166 65118166) (.lf 70258281 79150799))) (.spC (.spT (.lf 65039257 65039257) (.lf 70223975 79047932)) (.spT (.lf 64966107 64966107) (.lf 70189703 78945115)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64898522 64898522) (.lf 70157200 78812211)) (.spT (.lf 64836317 64836317) (.lf 70157200 78743732))) (.spC (.spT (.lf 64779316 64779316) (.lf 70122960 78641013)) (.spT (.lf 64727351 64727351) (.lf 70122960 78572533)))) (.spC (.spC (.spT (.lf 64680262 64680262) (.lf 70122960 78504054)) (.spT (.lf 64637898 64637898) (.lf 70122960 78401335))) (.spC (.spT (.lf 64600115 64600115) (.lf 70122960 78367095)) (.spT (.lf 64566773 64566773) (.lf 70122960 78298615))))) (.spC (.spC (.spC (.spT (.lf 64537742 64537742) (.lf 70157150 78230052)) (.spT (.lf 64512896 64512896) (.lf 70157150 78195796))) (.spC (.spT (.lf 64492114 64492114) (.lf 70191406 78161556)) (.spT (.lf 64475283 64475283) (.lf 70225679 78127283)))) (.spC (.spC (.spT (.lf 64462292 64462292) (.lf 70259986 78093043)) (.spT (.lf 64453038 64453038) (.lf 70294293 78058737))) (.spC (.spT (.lf 64447420 64447420) (.lf 70328633 78024430)) (.spT (.lf 64445342 64445342) (.lf 70362973 77990090))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B2b_sub_88_p0 c4_B2b_sub_88_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B2b_sub_88_p2 c4_B2b_sub_88_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B2b_sub_88_p4 c4_B2b_sub_88_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B2b_sub_88_p6 c4_B2b_sub_88_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40768354 40768354) (.lf 42563122 48439275)) (.spT (.lf 40682976 40682976) (.lf 42480072 48314700))) (.spC (.spT (.lf 40599420 40599420) (.lf 42417845 48231731)) (.spT (.lf 40517647 40517647) (.lf 42355740 48148924)))) (.spC (.spC (.spT (.lf 40437618 40437618) (.lf 42293916 48025216)) (.spT (.lf 40359296 40359296) (.lf 42232022 47942692))) (.spC (.spT (.lf 40282644 40282644) (.lf 42170230 47839727)) (.spT (.lf 40207629 40207629) (.lf 42108487 47736822))))) (.spC (.spC (.spC (.spT (.lf 40134216 40134216) (.lf 42047522 47655694)) (.spT (.lf 40062371 40062371) (.lf 41985959 47573610))) (.spC (.spT (.lf 39992064 39992064) (.lf 41944917 47471065)) (.spT (.lf 39923261 39923261) (.lf 41883534 47389222)))) (.spC (.spC (.spT (.lf 39855935 39855935) (.lf 41842811 47328028)) (.spT (.lf 39790054 39790054) (.lf 41781578 47225972))) (.spC (.spT (.lf 39725590 39725590) (.lf 41740756 47164729)) (.spT (.lf 39662516 39662516) (.lf 41679642 47083244)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39600804 39600804) (.lf 41638167 47001474)) (.spT (.lf 39540428 39540428) (.lf 41597525 46920189))) (.spC (.spT (.lf 39481363 39481363) (.lf 41556922 46859305)) (.spT (.lf 39423583 39423583) (.lf 41516359 46778178)))) (.spC (.spC (.spT (.lf 39367064 39367064) (.lf 41475993 46717590)) (.spT (.lf 39311783 39311783) (.lf 41415297 46636662))) (.spC (.spT (.lf 39257716 39257716) (.lf 41395064 46575995)) (.spT (.lf 39204842 39204842) (.lf 41354659 46515387))))) (.spC (.spC (.spC (.spT (.lf 39153138 39153138) (.lf 41314529 46455251)) (.spT (.lf 39102584 39102584) (.lf 41294366 46394761))) (.spC (.spT (.lf 39053157 39053157) (.lf 41233915 46314206)) (.spT (.lf 39004839 39004839) (.lf 41213792 46273958)))) (.spC (.spC (.spT (.lf 38957610 38957610) (.lf 41173514 46213469)) (.spT (.lf 38911450 38911450) (.lf 41133325 46153185))) (.spC (.spT (.lf 38866341 38866341) (.lf 41113231 46092922)) (.spT (.lf 38822265 38822265) (.lf 41073101 46032727))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38779204 38779204) (.lf 41058561 45980634)) (.spT (.lf 38737140 38737140) (.lf 41018484 45920519))) (.spC (.spT (.lf 38696057 38696057) (.lf 40998446 45880462)) (.spT (.lf 38655938 38655938) (.lf 40978437 45840444)))) (.spC (.spC (.spT (.lf 38616767 38616767) (.lf 40938497 45780573)) (.spT (.lf 38578529 38578529) (.lf 40918507 45740594))) (.spC (.spT (.lf 38541207 38541207) (.lf 40898557 45680703)) (.spT (.lf 38504788 38504788) (.lf 40878587 45640763))))) (.spC (.spC (.spC (.spT (.lf 38469257 38469257) (.lf 40858626 45600881)) (.spT (.lf 38434599 38434599) (.lf 40838686 45561000))) (.spC (.spT (.lf 38400800 38400800) (.lf 40818745 45501197)) (.spT (.lf 38367848 38367848) (.lf 40798824 45461354)))) (.spC (.spC (.spT (.lf 38335727 38335727) (.lf 40778902 45421531)) (.spT (.lf 38304427 38304427) (.lf 40759000 45381727))) (.spC (.spT (.lf 38273934 38273934) (.lf 40739099 45341943)) (.spT (.lf 38244235 38244235) (.lf 40719216 45302178)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38215318 38215318) (.lf 40699527 45262529)) (.spT (.lf 38187173 38187173) (.lf 40699527 45242656))) (.spC (.spT (.lf 38159786 38159786) (.lf 40679664 45202930)) (.spT (.lf 38133148 38133148) (.lf 40659801 45163204)))) (.spC (.spC (.spT (.lf 38107246 38107246) (.lf 40659801 45143350)) (.spT (.lf 38082070 38082070) (.lf 40639957 45103663))) (.spC (.spT (.lf 38057610 38057610) (.lf 40620114 45063965)) (.spT (.lf 38033855 38033855) (.lf 40620114 45044131))))) (.spC (.spC (.spC (.spT (.lf 38010795 38010795) (.lf 40600212 45004269)) (.spT (.lf 37988420 37988420) (.lf 40600212 44984445))) (.spC (.spT (.lf 37966721 37966721) (.lf 40580388 44944787)) (.spT (.lf 37945688 37945688) (.lf 40580388 44924972)))) (.spC (.spC (.spT (.lf 37925312 37925312) (.lf 40580388 44905158)) (.spT (.lf 37905583 37905583) (.lf 40560573 44865528))) (.spC (.spT (.lf 37886494 37886494) (.lf 40560583 44845733)) (.spT (.lf 37868035 37868035) (.lf 40560583 44825928))))))) = true) ∧
    (evalC4Tree fn4_B2b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 66778809 66778809) (.lf 71259661 81428714)) (.spT (.lf 66601529 66601529) (.lf 71155379 81185388))) (.spC (.spT (.lf 66433784 66433784) (.lf 71051096 80942266)) (.spT (.lf 66275174 66275174) (.lf 70947119 80768971)))) (.spC (.spC (.spT (.lf 66125322 66125322) (.lf 70843749 80527368)) (.spT (.lf 65983872 65983872) (.lf 70740075 80354578))) (.spC (.spT (.lf 65850489 65850489) (.lf 70671027 80181991)) (.spT (.lf 65724857 65724857) (.lf 70567555 79975048))))) (.spC (.spC (.spC (.spT (.lf 65606676 65606676) (.lf 70498757 79837804)) (.spT (.lf 65495665 65495665) (.lf 70429944 79700178))) (.spC (.spT (.lf 65391555 65391555) (.lf 70361232 79528314)) (.spT (.lf 65294093 65294093) (.lf 70326876 79390890)))) (.spC (.spC (.spT (.lf 65203039 65203039) (.lf 70292586 79288023)) (.spT (.lf 65118166 65118166) (.lf 70258281 79150799))) (.spC (.spT (.lf 65039257 65039257) (.lf 70223975 79047932)) (.spT (.lf 64966107 64966107) (.lf 70189703 78945115)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64898522 64898522) (.lf 70157200 78812211)) (.spT (.lf 64836317 64836317) (.lf 70157200 78743732))) (.spC (.spT (.lf 64779316 64779316) (.lf 70122960 78641013)) (.spT (.lf 64727351 64727351) (.lf 70122960 78572533)))) (.spC (.spC (.spT (.lf 64680262 64680262) (.lf 70122960 78504054)) (.spT (.lf 64637898 64637898) (.lf 70122960 78401335))) (.spC (.spT (.lf 64600115 64600115) (.lf 70122960 78367095)) (.spT (.lf 64566773 64566773) (.lf 70122960 78298615))))) (.spC (.spC (.spC (.spT (.lf 64537742 64537742) (.lf 70157150 78230052)) (.spT (.lf 64512896 64512896) (.lf 70157150 78195796))) (.spC (.spT (.lf 64492114 64492114) (.lf 70191406 78161556)) (.spT (.lf 64475283 64475283) (.lf 70225679 78127283)))) (.spC (.spC (.spT (.lf 64462292 64462292) (.lf 70259986 78093043)) (.spT (.lf 64453038 64453038) (.lf 70294293 78058737))) (.spC (.spT (.lf 64447420 64447420) (.lf 70328633 78024430)) (.spT (.lf 64445342 64445342) (.lf 70362973 77990090))))))) = true) :=
  ⟨c4_B2b_sub_86, c4_B2b_sub_87, c4_B2b_sub_88⟩
