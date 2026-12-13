-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:42.739692+00:00
-- url     : https://prove2.me/submissions/9434bd9f-a2dc-43b0-90df-569e7f3779c0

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_46_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40400440 40400440) (.lf 40685997 50764159)) (.spT (.lf 40366056 40366056) (.lf 40666131 50704561))) (.spC (.spT (.lf 40333224 40333224) (.lf 40666141 50664867)) (.spT (.lf 40301896 40301896) (.lf 40666141 50645011)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40272025 40272025) (.lf 40666141 50605365)) (.spT (.lf 40243566 40243566) (.lf 40666141 50565652))) (.spC (.spT (.lf 40216478 40216478) (.lf 40666141 50525939)) (.spT (.lf 40190718 40190718) (.lf 40666141 50506083)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40166248 40166248) (.lf 40666141 50466215)) (.spT (.lf 40143029 40143029) (.lf 40666141 50446358))) (.spC (.spT (.lf 40121025 40121025) (.lf 40666141 50406674)) (.spT (.lf 40100201 40100201) (.lf 40666141 50386818)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40080523 40080523) (.lf 40666160 50366913)) (.spT (.lf 40061958 40061958) (.lf 40686017 50347056))) (.spC (.spT (.lf 40044476 40044476) (.lf 40686026 50327190)) (.spT (.lf 40028045 40028045) (.lf 40686026 50287457)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40012637 40012637) (.lf 40705796 50287651)) (.spT (.lf 39998223 39998223) (.lf 40705796 50267775))) (.spC (.spT (.lf 39984778 39984778) (.lf 40725672 50247909)) (.spT (.lf 39972274 39972274) (.lf 40725672 50228024)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39960686 39960686) (.lf 40745547 50208148)) (.spT (.lf 39949990 39949990) (.lf 40745547 50188252))) (.spC (.spT (.lf 39940163 39940163) (.lf 40765452 50188243)) (.spT (.lf 39931181 39931181) (.lf 40765452 50168338)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39923024 39923024) (.lf 40765462 50148452)) (.spT (.lf 39915669 39915669) (.lf 40725652 50128547))) (.spC (.spT (.lf 39909097 39909097) (.lf 40725652 50148442)) (.spT (.lf 39903287 39903287) (.lf 40745528 50208070)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_46_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39898221 39898221) (.lf 40725681 50208128)) (.spT (.lf 39893879 39893879) (.lf 40705796 50208128))) (.spC (.spT (.lf 39890245 39890245) (.lf 40725681 50267785)) (.spT (.lf 39887300 39887300) (.lf 40705796 50267785)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_46 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40400440 40400440) (.lf 40685997 50764159)) (.spT (.lf 40366056 40366056) (.lf 40666131 50704561))) (.spC (.spT (.lf 40333224 40333224) (.lf 40666141 50664867)) (.spT (.lf 40301896 40301896) (.lf 40666141 50645011)))) (.spC (.spC (.spT (.lf 40272025 40272025) (.lf 40666141 50605365)) (.spT (.lf 40243566 40243566) (.lf 40666141 50565652))) (.spC (.spT (.lf 40216478 40216478) (.lf 40666141 50525939)) (.spT (.lf 40190718 40190718) (.lf 40666141 50506083))))) (.spC (.spC (.spC (.spT (.lf 40166248 40166248) (.lf 40666141 50466215)) (.spT (.lf 40143029 40143029) (.lf 40666141 50446358))) (.spC (.spT (.lf 40121025 40121025) (.lf 40666141 50406674)) (.spT (.lf 40100201 40100201) (.lf 40666141 50386818)))) (.spC (.spC (.spT (.lf 40080523 40080523) (.lf 40666160 50366913)) (.spT (.lf 40061958 40061958) (.lf 40686017 50347056))) (.spC (.spT (.lf 40044476 40044476) (.lf 40686026 50327190)) (.spT (.lf 40028045 40028045) (.lf 40686026 50287457)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40012637 40012637) (.lf 40705796 50287651)) (.spT (.lf 39998223 39998223) (.lf 40705796 50267775))) (.spC (.spT (.lf 39984778 39984778) (.lf 40725672 50247909)) (.spT (.lf 39972274 39972274) (.lf 40725672 50228024)))) (.spC (.spC (.spT (.lf 39960686 39960686) (.lf 40745547 50208148)) (.spT (.lf 39949990 39949990) (.lf 40745547 50188252))) (.spC (.spT (.lf 39940163 39940163) (.lf 40765452 50188243)) (.spT (.lf 39931181 39931181) (.lf 40765452 50168338))))) (.spC (.spC (.spC (.spT (.lf 39923024 39923024) (.lf 40765462 50148452)) (.spT (.lf 39915669 39915669) (.lf 40725652 50128547))) (.spC (.spT (.lf 39909097 39909097) (.lf 40725652 50148442)) (.spT (.lf 39903287 39903287) (.lf 40745528 50208070)))) (.spC (.spC (.spT (.lf 39898221 39898221) (.lf 40725681 50208128)) (.spT (.lf 39893879 39893879) (.lf 40705796 50208128))) (.spC (.spT (.lf 39890245 39890245) (.lf 40725681 50267785)) (.spT (.lf 39887300 39887300) (.lf 40705796 50267785))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B4_sub_46_p0 c4_B4_sub_46_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B4_sub_46_p2 c4_B4_sub_46_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B4_sub_46_p4 c4_B4_sub_46_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) c4_B4_sub_46_p6 c4_B4_sub_46_p7)))

private theorem c4_B4_sub_47_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60817443 78023786) (.lf 70131827 90077694)) (.spT (.lf 60817443 77852566) (.lf 70131827 89906473))) (.spC (.spT (.lf 60847139 77743898) (.lf 70166071 89803691)) (.spT (.lf 60602644 77360953) (.lf 70200348 89700858)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60661725 77246191) (.lf 70268786 89598126)) (.spT (.lf 60691345 77171538) (.lf 70303097 89529504))) (.spC (.spT (.lf 60750585 77090753) (.lf 70371719 89460782)) (.spT (.lf 60564370 76762928) (.lf 70474903 89426387)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60622840 76715768) (.lf 70542941 89391453)) (.spT (.lf 60711730 76697182) (.lf 70646376 89391453))) (.spC (.spT (.lf 60800692 76644069) (.lf 70749896 89356941)) (.spT (.lf 60889799 76625437) (.lf 70853584 89356941)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60978805 76641305) (.lf 70957155 89391419)) (.spT (.lf 61068217 76622610) (.lf 71061198 89391419))) (.spC (.spT (.lf 61187695 76632377) (.lf 71200227 89426168)) (.spT (.lf 61277370 76648410) (.lf 71304575 89460951)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61393625 76652932) (.lf 71439855 89489781)) (.spT (.lf 61513652 76697669) (.lf 71579522 89559615))) (.spC (.spT (.lf 61603774 76713776) (.lf 71684392 89594566)) (.spT (.lf 61724212 76758667) (.lf 71824537 89664638)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61844696 76768255) (.lf 71964737 89699419)) (.spT (.lf 61683942 76566832) (.lf 72105430 89804939))) (.spC (.spT (.lf 61552438 76322731) (.lf 72281762 89875561)) (.spT (.lf 61672775 76366891) (.lf 72423075 89946218)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61792971 76694289) (.lf 72564223 90016627)) (.spT (.lf 62197786 76739176) (.lf 72706088 90087560))) (.spC (.spT (.lf 62064935 76813056) (.lf 72883594 90194028)) (.spT (.lf 62186334 76858163) (.lf 73026153 90265308)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_47_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 62339213 76932821) (.lf 73205681 90372927)) (.spT (.lf 62400150 76991243) (.lf 73277241 90444487))) (.spC (.spT (.lf 62491587 77221989) (.lf 73384615 90694946)) (.spT (.lf 62552584 77387913) (.lf 73456245 90874020)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_47 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60817443 78023786) (.lf 70131827 90077694)) (.spT (.lf 60817443 77852566) (.lf 70131827 89906473))) (.spC (.spT (.lf 60847139 77743898) (.lf 70166071 89803691)) (.spT (.lf 60602644 77360953) (.lf 70200348 89700858)))) (.spC (.spC (.spT (.lf 60661725 77246191) (.lf 70268786 89598126)) (.spT (.lf 60691345 77171538) (.lf 70303097 89529504))) (.spC (.spT (.lf 60750585 77090753) (.lf 70371719 89460782)) (.spT (.lf 60564370 76762928) (.lf 70474903 89426387))))) (.spC (.spC (.spC (.spT (.lf 60622840 76715768) (.lf 70542941 89391453)) (.spT (.lf 60711730 76697182) (.lf 70646376 89391453))) (.spC (.spT (.lf 60800692 76644069) (.lf 70749896 89356941)) (.spT (.lf 60889799 76625437) (.lf 70853584 89356941)))) (.spC (.spC (.spT (.lf 60978805 76641305) (.lf 70957155 89391419)) (.spT (.lf 61068217 76622610) (.lf 71061198 89391419))) (.spC (.spT (.lf 61187695 76632377) (.lf 71200227 89426168)) (.spT (.lf 61277370 76648410) (.lf 71304575 89460951)))))) (.spC (.spC (.spC (.spC (.spT (.lf 61393625 76652932) (.lf 71439855 89489781)) (.spT (.lf 61513652 76697669) (.lf 71579522 89559615))) (.spC (.spT (.lf 61603774 76713776) (.lf 71684392 89594566)) (.spT (.lf 61724212 76758667) (.lf 71824537 89664638)))) (.spC (.spC (.spT (.lf 61844696 76768255) (.lf 71964737 89699419)) (.spT (.lf 61683942 76566832) (.lf 72105430 89804939))) (.spC (.spT (.lf 61552438 76322731) (.lf 72281762 89875561)) (.spT (.lf 61672775 76366891) (.lf 72423075 89946218))))) (.spC (.spC (.spC (.spT (.lf 61792971 76694289) (.lf 72564223 90016627)) (.spT (.lf 62197786 76739176) (.lf 72706088 90087560))) (.spC (.spT (.lf 62064935 76813056) (.lf 72883594 90194028)) (.spT (.lf 62186334 76858163) (.lf 73026153 90265308)))) (.spC (.spC (.spT (.lf 62339213 76932821) (.lf 73205681 90372927)) (.spT (.lf 62400150 76991243) (.lf 73277241 90444487))) (.spC (.spT (.lf 62491587 77221989) (.lf 73384615 90694946)) (.spT (.lf 62552584 77387913) (.lf 73456245 90874020))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) c4_B4_sub_47_p0 c4_B4_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) c4_B4_sub_47_p2 c4_B4_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) c4_B4_sub_47_p4 c4_B4_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) c4_B4_sub_47_p6 c4_B4_sub_47_p7)))

private theorem c4_B4_sub_48_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 107660911 139090846) (.lf 126427492 163783715)) (.spT (.lf 108293590 139317217) (.lf 127170454 164155197))) (.spC (.spT (.lf 108929998 139545653) (.lf 127917796 164529597)) (.spT (.lf 109570135 139774693) (.lf 128669517 164905458)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_48_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 110266493 140115457) (.lf 129487257 165405937)) (.spT (.lf 110968827 140461915) (.lf 130312017 165913481))) (.spC (.spT (.lf 111620957 140950514) (.lf 131077821 166551651)) (.spT (.lf 112276907 141313594) (.lf 131848111 167065178)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_48_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 112518926 141774151) (.lf 132741221 167700171)) (.spT (.lf 113180154 142141839) (.lf 133521287 168220215))) (.spC (.spT (.lf 113432072 142617576) (.lf 134438012 168875000)) (.spT (.lf 114098666 143121636) (.lf 135228049 169533364)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_48_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 114774546 143632979) (.lf 136029092 170201161)) (.spT (.lf 115449030 144009773) (.lf 136828479 170734086))) (.spC (.spT (.lf 116240233 144495529) (.lf 137766202 171402990)) (.spT (.lf 116923330 145012068) (.lf 138575798 172077654)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_48 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 107660911 139090846) (.lf 126427492 163783715)) (.spT (.lf 108293590 139317217) (.lf 127170454 164155197))) (.spC (.spT (.lf 108929998 139545653) (.lf 127917796 164529597)) (.spT (.lf 109570135 139774693) (.lf 128669517 164905458)))) (.spC (.spC (.spT (.lf 110266493 140115457) (.lf 129487257 165405937)) (.spT (.lf 110968827 140461915) (.lf 130312017 165913481))) (.spC (.spT (.lf 111620957 140950514) (.lf 131077821 166551651)) (.spT (.lf 112276907 141313594) (.lf 131848111 167065178))))) (.spC (.spC (.spC (.spT (.lf 112518926 141774151) (.lf 132741221 167700171)) (.spT (.lf 113180154 142141839) (.lf 133521287 168220215))) (.spC (.spT (.lf 113432072 142617576) (.lf 134438012 168875000)) (.spT (.lf 114098666 143121636) (.lf 135228049 169533364)))) (.spC (.spC (.spT (.lf 114774546 143632979) (.lf 136029092 170201161)) (.spT (.lf 115449030 144009773) (.lf 136828479 170734086))) (.spC (.spT (.lf 116240233 144495529) (.lf 137766202 171402990)) (.spT (.lf 116923330 145012068) (.lf 138575798 172077654)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B4_sub_48_p0 c4_B4_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B4_sub_48_p2 c4_B4_sub_48_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40400440 40400440) (.lf 40685997 50764159)) (.spT (.lf 40366056 40366056) (.lf 40666131 50704561))) (.spC (.spT (.lf 40333224 40333224) (.lf 40666141 50664867)) (.spT (.lf 40301896 40301896) (.lf 40666141 50645011)))) (.spC (.spC (.spT (.lf 40272025 40272025) (.lf 40666141 50605365)) (.spT (.lf 40243566 40243566) (.lf 40666141 50565652))) (.spC (.spT (.lf 40216478 40216478) (.lf 40666141 50525939)) (.spT (.lf 40190718 40190718) (.lf 40666141 50506083))))) (.spC (.spC (.spC (.spT (.lf 40166248 40166248) (.lf 40666141 50466215)) (.spT (.lf 40143029 40143029) (.lf 40666141 50446358))) (.spC (.spT (.lf 40121025 40121025) (.lf 40666141 50406674)) (.spT (.lf 40100201 40100201) (.lf 40666141 50386818)))) (.spC (.spC (.spT (.lf 40080523 40080523) (.lf 40666160 50366913)) (.spT (.lf 40061958 40061958) (.lf 40686017 50347056))) (.spC (.spT (.lf 40044476 40044476) (.lf 40686026 50327190)) (.spT (.lf 40028045 40028045) (.lf 40686026 50287457)))))) (.spC (.spC (.spC (.spC (.spT (.lf 40012637 40012637) (.lf 40705796 50287651)) (.spT (.lf 39998223 39998223) (.lf 40705796 50267775))) (.spC (.spT (.lf 39984778 39984778) (.lf 40725672 50247909)) (.spT (.lf 39972274 39972274) (.lf 40725672 50228024)))) (.spC (.spC (.spT (.lf 39960686 39960686) (.lf 40745547 50208148)) (.spT (.lf 39949990 39949990) (.lf 40745547 50188252))) (.spC (.spT (.lf 39940163 39940163) (.lf 40765452 50188243)) (.spT (.lf 39931181 39931181) (.lf 40765452 50168338))))) (.spC (.spC (.spC (.spT (.lf 39923024 39923024) (.lf 40765462 50148452)) (.spT (.lf 39915669 39915669) (.lf 40725652 50128547))) (.spC (.spT (.lf 39909097 39909097) (.lf 40725652 50148442)) (.spT (.lf 39903287 39903287) (.lf 40745528 50208070)))) (.spC (.spC (.spT (.lf 39898221 39898221) (.lf 40725681 50208128)) (.spT (.lf 39893879 39893879) (.lf 40705796 50208128))) (.spC (.spT (.lf 39890245 39890245) (.lf 40725681 50267785)) (.spT (.lf 39887300 39887300) (.lf 40705796 50267785))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 60817443 78023786) (.lf 70131827 90077694)) (.spT (.lf 60817443 77852566) (.lf 70131827 89906473))) (.spC (.spT (.lf 60847139 77743898) (.lf 70166071 89803691)) (.spT (.lf 60602644 77360953) (.lf 70200348 89700858)))) (.spC (.spC (.spT (.lf 60661725 77246191) (.lf 70268786 89598126)) (.spT (.lf 60691345 77171538) (.lf 70303097 89529504))) (.spC (.spT (.lf 60750585 77090753) (.lf 70371719 89460782)) (.spT (.lf 60564370 76762928) (.lf 70474903 89426387))))) (.spC (.spC (.spC (.spT (.lf 60622840 76715768) (.lf 70542941 89391453)) (.spT (.lf 60711730 76697182) (.lf 70646376 89391453))) (.spC (.spT (.lf 60800692 76644069) (.lf 70749896 89356941)) (.spT (.lf 60889799 76625437) (.lf 70853584 89356941)))) (.spC (.spC (.spT (.lf 60978805 76641305) (.lf 70957155 89391419)) (.spT (.lf 61068217 76622610) (.lf 71061198 89391419))) (.spC (.spT (.lf 61187695 76632377) (.lf 71200227 89426168)) (.spT (.lf 61277370 76648410) (.lf 71304575 89460951)))))) (.spC (.spC (.spC (.spC (.spT (.lf 61393625 76652932) (.lf 71439855 89489781)) (.spT (.lf 61513652 76697669) (.lf 71579522 89559615))) (.spC (.spT (.lf 61603774 76713776) (.lf 71684392 89594566)) (.spT (.lf 61724212 76758667) (.lf 71824537 89664638)))) (.spC (.spC (.spT (.lf 61844696 76768255) (.lf 71964737 89699419)) (.spT (.lf 61683942 76566832) (.lf 72105430 89804939))) (.spC (.spT (.lf 61552438 76322731) (.lf 72281762 89875561)) (.spT (.lf 61672775 76366891) (.lf 72423075 89946218))))) (.spC (.spC (.spC (.spT (.lf 61792971 76694289) (.lf 72564223 90016627)) (.spT (.lf 62197786 76739176) (.lf 72706088 90087560))) (.spC (.spT (.lf 62064935 76813056) (.lf 72883594 90194028)) (.spT (.lf 62186334 76858163) (.lf 73026153 90265308)))) (.spC (.spC (.spT (.lf 62339213 76932821) (.lf 73205681 90372927)) (.spT (.lf 62400150 76991243) (.lf 73277241 90444487))) (.spC (.spT (.lf 62491587 77221989) (.lf 73384615 90694946)) (.spT (.lf 62552584 77387913) (.lf 73456245 90874020))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 107660911 139090846) (.lf 126427492 163783715)) (.spT (.lf 108293590 139317217) (.lf 127170454 164155197))) (.spC (.spT (.lf 108929998 139545653) (.lf 127917796 164529597)) (.spT (.lf 109570135 139774693) (.lf 128669517 164905458)))) (.spC (.spC (.spT (.lf 110266493 140115457) (.lf 129487257 165405937)) (.spT (.lf 110968827 140461915) (.lf 130312017 165913481))) (.spC (.spT (.lf 111620957 140950514) (.lf 131077821 166551651)) (.spT (.lf 112276907 141313594) (.lf 131848111 167065178))))) (.spC (.spC (.spC (.spT (.lf 112518926 141774151) (.lf 132741221 167700171)) (.spT (.lf 113180154 142141839) (.lf 133521287 168220215))) (.spC (.spT (.lf 113432072 142617576) (.lf 134438012 168875000)) (.spT (.lf 114098666 143121636) (.lf 135228049 169533364)))) (.spC (.spC (.spT (.lf 114774546 143632979) (.lf 136029092 170201161)) (.spT (.lf 115449030 144009773) (.lf 136828479 170734086))) (.spC (.spT (.lf 116240233 144495529) (.lf 137766202 171402990)) (.spT (.lf 116923330 145012068) (.lf 138575798 172077654)))))) = true) :=
  ⟨c4_B4_sub_46, c4_B4_sub_47, c4_B4_sub_48⟩
