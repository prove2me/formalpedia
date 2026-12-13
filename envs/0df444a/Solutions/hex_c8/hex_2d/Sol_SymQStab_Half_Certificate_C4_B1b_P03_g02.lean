-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P03_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:48:54.383885+00:00
-- url     : https://prove2.me/submissions/375895ed-9160-4cfc-9e02-6cc22a0829a9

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

private theorem c4_B1b_sub_63_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39257860 39257860) (.lf 42152266 46280250)) (.spT (.lf 39138540 39138540) (.lf 42049506 46156938))) (.spC (.spT (.lf 39024064 39024064) (.lf 41967458 46033906)) (.spT (.lf 38914215 38914215) (.lf 41885570 45911075)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38808786 38808786) (.lf 41803841 45829425)) (.spT (.lf 38707581 38707581) (.lf 41722273 45707072))) (.spC (.spT (.lf 38610418 38610418) (.lf 41640913 45625762)) (.spT (.lf 38517123 38517123) (.lf 41579945 45524149)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38427533 38427533) (.lf 41519702 45443789)) (.spT (.lf 38341494 38341494) (.lf 41458942 45362775))) (.spC (.spT (.lf 38258859 38258859) (.lf 41398280 45281899)) (.spT (.lf 38179490 38179490) (.lf 41337668 45201083)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38103257 38103257) (.lf 41277321 45120659)) (.spT (.lf 38030034 38030034) (.lf 41216915 45060254))) (.spC (.spT (.lf 37959705 37959705) (.lf 41156587 44979791)) (.spT (.lf 37892156 37892156) (.lf 41116395 44919503)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37827283 37827283) (.lf 41077432 44861093)) (.spT (.lf 37764984 37764984) (.lf 41037337 44800951))) (.spC (.spT (.lf 37705164 37705164) (.lf 40997281 44740847)) (.spT (.lf 37647730 37647730) (.lf 40957264 44680822)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37592596 37592596) (.lf 40917364 44640971)) (.spT (.lf 37539679 37539679) (.lf 40897385 44581033))) (.spC (.spT (.lf 37488901 37488901) (.lf 40857456 44541114)) (.spT (.lf 37440184 37440184) (.lf 40837506 44501214)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37393459 37393459) (.lf 40797819 44441675)) (.spT (.lf 37348656 37348656) (.lf 40777908 44421764))) (.spC (.spT (.lf 37305710 37305710) (.lf 40757997 44381951)) (.spT (.lf 37264557 37264557) (.lf 40718214 44322276)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_63_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37225139 37225139) (.lf 40698341 44302385)) (.spT (.lf 37187397 37187397) (.lf 40678469 44262640))) (.spC (.spT (.lf 37151277 37151277) (.lf 40658616 44222925)) (.spT (.lf 37116726 37116726) (.lf 40638764 44203072)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_63 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39257860 39257860) (.lf 42152266 46280250)) (.spT (.lf 39138540 39138540) (.lf 42049506 46156938))) (.spC (.spT (.lf 39024064 39024064) (.lf 41967458 46033906)) (.spT (.lf 38914215 38914215) (.lf 41885570 45911075)))) (.spC (.spC (.spT (.lf 38808786 38808786) (.lf 41803841 45829425)) (.spT (.lf 38707581 38707581) (.lf 41722273 45707072))) (.spC (.spT (.lf 38610418 38610418) (.lf 41640913 45625762)) (.spT (.lf 38517123 38517123) (.lf 41579945 45524149))))) (.spC (.spC (.spC (.spT (.lf 38427533 38427533) (.lf 41519702 45443789)) (.spT (.lf 38341494 38341494) (.lf 41458942 45362775))) (.spC (.spT (.lf 38258859 38258859) (.lf 41398280 45281899)) (.spT (.lf 38179490 38179490) (.lf 41337668 45201083)))) (.spC (.spC (.spT (.lf 38103257 38103257) (.lf 41277321 45120659)) (.spT (.lf 38030034 38030034) (.lf 41216915 45060254))) (.spC (.spT (.lf 37959705 37959705) (.lf 41156587 44979791)) (.spT (.lf 37892156 37892156) (.lf 41116395 44919503)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37827283 37827283) (.lf 41077432 44861093)) (.spT (.lf 37764984 37764984) (.lf 41037337 44800951))) (.spC (.spT (.lf 37705164 37705164) (.lf 40997281 44740847)) (.spT (.lf 37647730 37647730) (.lf 40957264 44680822)))) (.spC (.spC (.spT (.lf 37592596 37592596) (.lf 40917364 44640971)) (.spT (.lf 37539679 37539679) (.lf 40897385 44581033))) (.spC (.spT (.lf 37488901 37488901) (.lf 40857456 44541114)) (.spT (.lf 37440184 37440184) (.lf 40837506 44501214))))) (.spC (.spC (.spC (.spT (.lf 37393459 37393459) (.lf 40797819 44441675)) (.spT (.lf 37348656 37348656) (.lf 40777908 44421764))) (.spC (.spT (.lf 37305710 37305710) (.lf 40757997 44381951)) (.spT (.lf 37264557 37264557) (.lf 40718214 44322276)))) (.spC (.spC (.spT (.lf 37225139 37225139) (.lf 40698341 44302385)) (.spT (.lf 37187397 37187397) (.lf 40678469 44262640))) (.spC (.spT (.lf 37151277 37151277) (.lf 40658616 44222925)) (.spT (.lf 37116726 37116726) (.lf 40638764 44203072))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B1b_sub_63_p0 c4_B1b_sub_63_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B1b_sub_63_p2 c4_B1b_sub_63_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B1b_sub_63_p4 c4_B1b_sub_63_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B1b_sub_63_p6 c4_B1b_sub_63_p7)))

private theorem c4_B1b_sub_64_p0 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37083695 37083695) (.lf 40622827 44168285)) (.spT (.lf 37052134 37052134) (.lf 40622827 44148450))) (.spC (.spT (.lf 37021997 37021997) (.lf 40603002 44128634)) (.spT (.lf 36993241 36993241) (.lf 40583176 44088983)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p1 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36965822 36965822) (.lf 40583195 44069234)) (.spT (.lf 36939700 36939700) (.lf 40563379 44049418))) (.spC (.spT (.lf 36914835 36914835) (.lf 40563389 44029622)) (.spT (.lf 36891191 36891191) (.lf 40543583 44009815)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p2 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36868729 36868729) (.lf 40543602 43990096)) (.spT (.lf 36847417 36847417) (.lf 40543602 43970299))) (.spC (.spT (.lf 36827219 36827219) (.lf 40543592 43970290)) (.spT (.lf 36808105 36808105) (.lf 40523805 43950503)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p3 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36790042 36790042) (.lf 40523815 43930725)) (.spT (.lf 36773001 36773001) (.lf 40523815 43930725))) (.spC (.spT (.lf 36756954 36756954) (.lf 40523815 43910938)) (.spT (.lf 36741872 36741872) (.lf 40523815 43891151)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p4 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36727729 36727729) (.lf 40523776 43891151)) (.spT (.lf 36714499 36714499) (.lf 40523776 43891151))) (.spC (.spT (.lf 36702157 36702157) (.lf 40523776 43871364)) (.spT (.lf 36690679 36690679) (.lf 40523776 43871364)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p5 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36680043 36680043) (.lf 40543563 43871374)) (.spT (.lf 36670225 36670225) (.lf 40543563 43871374))) (.spC (.spT (.lf 36661205 36661205) (.lf 40543563 43851577)) (.spT (.lf 36652961 36652961) (.lf 40543563 43851577)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p6 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36645473 36645473) (.lf 40563379 43851558)) (.spT (.lf 36638722 36638722) (.lf 40563379 43851558))) (.spC (.spT (.lf 36632689 36632689) (.lf 40563370 43851558)) (.spT (.lf 36627356 36627356) (.lf 40583186 43851558)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_64_p7 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36622706 36622706) (.lf 40583186 43851558)) (.spT (.lf 36618721 36618721) (.lf 40603002 43851558))) (.spC (.spT (.lf 36615385 36615385) (.lf 40603011 43851558)) (.spT (.lf 36612682 36612682) (.lf 40603011 43871383)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_64 :
    evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37083695 37083695) (.lf 40622827 44168285)) (.spT (.lf 37052134 37052134) (.lf 40622827 44148450))) (.spC (.spT (.lf 37021997 37021997) (.lf 40603002 44128634)) (.spT (.lf 36993241 36993241) (.lf 40583176 44088983)))) (.spC (.spC (.spT (.lf 36965822 36965822) (.lf 40583195 44069234)) (.spT (.lf 36939700 36939700) (.lf 40563379 44049418))) (.spC (.spT (.lf 36914835 36914835) (.lf 40563389 44029622)) (.spT (.lf 36891191 36891191) (.lf 40543583 44009815))))) (.spC (.spC (.spC (.spT (.lf 36868729 36868729) (.lf 40543602 43990096)) (.spT (.lf 36847417 36847417) (.lf 40543602 43970299))) (.spC (.spT (.lf 36827219 36827219) (.lf 40543592 43970290)) (.spT (.lf 36808105 36808105) (.lf 40523805 43950503)))) (.spC (.spC (.spT (.lf 36790042 36790042) (.lf 40523815 43930725)) (.spT (.lf 36773001 36773001) (.lf 40523815 43930725))) (.spC (.spT (.lf 36756954 36756954) (.lf 40523815 43910938)) (.spT (.lf 36741872 36741872) (.lf 40523815 43891151)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36727729 36727729) (.lf 40523776 43891151)) (.spT (.lf 36714499 36714499) (.lf 40523776 43891151))) (.spC (.spT (.lf 36702157 36702157) (.lf 40523776 43871364)) (.spT (.lf 36690679 36690679) (.lf 40523776 43871364)))) (.spC (.spC (.spT (.lf 36680043 36680043) (.lf 40543563 43871374)) (.spT (.lf 36670225 36670225) (.lf 40543563 43871374))) (.spC (.spT (.lf 36661205 36661205) (.lf 40543563 43851577)) (.spT (.lf 36652961 36652961) (.lf 40543563 43851577))))) (.spC (.spC (.spC (.spT (.lf 36645473 36645473) (.lf 40563379 43851558)) (.spT (.lf 36638722 36638722) (.lf 40563379 43851558))) (.spC (.spT (.lf 36632689 36632689) (.lf 40563370 43851558)) (.spT (.lf 36627356 36627356) (.lf 40583186 43851558)))) (.spC (.spC (.spT (.lf 36622706 36622706) (.lf 40583186 43851558)) (.spT (.lf 36618721 36618721) (.lf 40603002 43851558))) (.spC (.spT (.lf 36615385 36615385) (.lf 40603011 43851558)) (.spT (.lf 36612682 36612682) (.lf 40603011 43871383))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B1b_sub_64_p0 c4_B1b_sub_64_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B1b_sub_64_p2 c4_B1b_sub_64_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B1b_sub_64_p4 c4_B1b_sub_64_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B1b_sub_64_p6 c4_B1b_sub_64_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39257860 39257860) (.lf 42152266 46280250)) (.spT (.lf 39138540 39138540) (.lf 42049506 46156938))) (.spC (.spT (.lf 39024064 39024064) (.lf 41967458 46033906)) (.spT (.lf 38914215 38914215) (.lf 41885570 45911075)))) (.spC (.spC (.spT (.lf 38808786 38808786) (.lf 41803841 45829425)) (.spT (.lf 38707581 38707581) (.lf 41722273 45707072))) (.spC (.spT (.lf 38610418 38610418) (.lf 41640913 45625762)) (.spT (.lf 38517123 38517123) (.lf 41579945 45524149))))) (.spC (.spC (.spC (.spT (.lf 38427533 38427533) (.lf 41519702 45443789)) (.spT (.lf 38341494 38341494) (.lf 41458942 45362775))) (.spC (.spT (.lf 38258859 38258859) (.lf 41398280 45281899)) (.spT (.lf 38179490 38179490) (.lf 41337668 45201083)))) (.spC (.spC (.spT (.lf 38103257 38103257) (.lf 41277321 45120659)) (.spT (.lf 38030034 38030034) (.lf 41216915 45060254))) (.spC (.spT (.lf 37959705 37959705) (.lf 41156587 44979791)) (.spT (.lf 37892156 37892156) (.lf 41116395 44919503)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37827283 37827283) (.lf 41077432 44861093)) (.spT (.lf 37764984 37764984) (.lf 41037337 44800951))) (.spC (.spT (.lf 37705164 37705164) (.lf 40997281 44740847)) (.spT (.lf 37647730 37647730) (.lf 40957264 44680822)))) (.spC (.spC (.spT (.lf 37592596 37592596) (.lf 40917364 44640971)) (.spT (.lf 37539679 37539679) (.lf 40897385 44581033))) (.spC (.spT (.lf 37488901 37488901) (.lf 40857456 44541114)) (.spT (.lf 37440184 37440184) (.lf 40837506 44501214))))) (.spC (.spC (.spC (.spT (.lf 37393459 37393459) (.lf 40797819 44441675)) (.spT (.lf 37348656 37348656) (.lf 40777908 44421764))) (.spC (.spT (.lf 37305710 37305710) (.lf 40757997 44381951)) (.spT (.lf 37264557 37264557) (.lf 40718214 44322276)))) (.spC (.spC (.spT (.lf 37225139 37225139) (.lf 40698341 44302385)) (.spT (.lf 37187397 37187397) (.lf 40678469 44262640))) (.spC (.spT (.lf 37151277 37151277) (.lf 40658616 44222925)) (.spT (.lf 37116726 37116726) (.lf 40638764 44203072))))))) = true) ∧
    (evalC4Tree fn4_B1b_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37083695 37083695) (.lf 40622827 44168285)) (.spT (.lf 37052134 37052134) (.lf 40622827 44148450))) (.spC (.spT (.lf 37021997 37021997) (.lf 40603002 44128634)) (.spT (.lf 36993241 36993241) (.lf 40583176 44088983)))) (.spC (.spC (.spT (.lf 36965822 36965822) (.lf 40583195 44069234)) (.spT (.lf 36939700 36939700) (.lf 40563379 44049418))) (.spC (.spT (.lf 36914835 36914835) (.lf 40563389 44029622)) (.spT (.lf 36891191 36891191) (.lf 40543583 44009815))))) (.spC (.spC (.spC (.spT (.lf 36868729 36868729) (.lf 40543602 43990096)) (.spT (.lf 36847417 36847417) (.lf 40543602 43970299))) (.spC (.spT (.lf 36827219 36827219) (.lf 40543592 43970290)) (.spT (.lf 36808105 36808105) (.lf 40523805 43950503)))) (.spC (.spC (.spT (.lf 36790042 36790042) (.lf 40523815 43930725)) (.spT (.lf 36773001 36773001) (.lf 40523815 43930725))) (.spC (.spT (.lf 36756954 36756954) (.lf 40523815 43910938)) (.spT (.lf 36741872 36741872) (.lf 40523815 43891151)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36727729 36727729) (.lf 40523776 43891151)) (.spT (.lf 36714499 36714499) (.lf 40523776 43891151))) (.spC (.spT (.lf 36702157 36702157) (.lf 40523776 43871364)) (.spT (.lf 36690679 36690679) (.lf 40523776 43871364)))) (.spC (.spC (.spT (.lf 36680043 36680043) (.lf 40543563 43871374)) (.spT (.lf 36670225 36670225) (.lf 40543563 43871374))) (.spC (.spT (.lf 36661205 36661205) (.lf 40543563 43851577)) (.spT (.lf 36652961 36652961) (.lf 40543563 43851577))))) (.spC (.spC (.spC (.spT (.lf 36645473 36645473) (.lf 40563379 43851558)) (.spT (.lf 36638722 36638722) (.lf 40563379 43851558))) (.spC (.spT (.lf 36632689 36632689) (.lf 40563370 43851558)) (.spT (.lf 36627356 36627356) (.lf 40583186 43851558)))) (.spC (.spC (.spT (.lf 36622706 36622706) (.lf 40583186 43851558)) (.spT (.lf 36618721 36618721) (.lf 40603002 43851558))) (.spC (.spT (.lf 36615385 36615385) (.lf 40603011 43851558)) (.spT (.lf 36612682 36612682) (.lf 40603011 43871383))))))) = true) :=
  ⟨c4_B1b_sub_63, c4_B1b_sub_64⟩
