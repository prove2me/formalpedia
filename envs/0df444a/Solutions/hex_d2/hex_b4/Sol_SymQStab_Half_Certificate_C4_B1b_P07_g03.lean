-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P07_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:41:23.09051+00:00
-- url     : https://prove2.me/submissions/aea9c58e-5904-4209-a80b-eab70f7501b0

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

private theorem c4_B1b_sub_140_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41694273 41694273) (.lf 45877340 48050280)) (.spT (.lf 41694784 41694784) (.lf 45899752 48050280))) (.spC (.spT (.lf 41696840 41696840) (.lf 45922164 48050280)) (.spT (.lf 41700418 41700418) (.lf 45944598 48050280)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41705492 41705492) (.lf 45967032 48050269)) (.spT (.lf 41712040 41712040) (.lf 46011944 48072725))) (.spC (.spT (.lf 41720040 41720040) (.lf 46034399 48095191)) (.spT (.lf 41729471 41729471) (.lf 46056888 48095191)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41740311 41740311) (.lf 46101998 48117680)) (.spT (.lf 41752541 41752541) (.lf 46124509 48117680))) (.spC (.spT (.lf 41766142 41766142) (.lf 46169596 48140213)) (.spT (.lf 41781094 41781094) (.lf 46192140 48162757)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41797379 41797379) (.lf 46237205 48185278)) (.spT (.lf 41814981 41814981) (.lf 46282381 48207866))) (.spC (.spT (.lf 41833881 41833881) (.lf 46327590 48230476)) (.spT (.lf 41854065 41854065) (.lf 46350210 48253097)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41875516 41875516) (.lf 46393870 48274773)) (.spT (.lf 41898219 41898219) (.lf 46439198 48297437))) (.spC (.spT (.lf 41922159 41922159) (.lf 46484571 48320123)) (.spT (.lf 41947322 41947322) (.lf 46529988 48365541)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41973694 41973694) (.lf 46575273 48388150)) (.spT (.lf 42001263 42001263) (.lf 46643565 48433678))) (.spC (.spT (.lf 42030015 42030015) (.lf 46689093 48456431)) (.spT (.lf 42059938 42059938) (.lf 46734710 48502048)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42091019 42091019) (.lf 46780944 48525216)) (.spT (.lf 42123249 42123249) (.lf 46849538 48570945))) (.spC (.spT (.lf 42156615 42156615) (.lf 46895312 48593832)) (.spT (.lf 42191107 42191107) (.lf 46964040 48639650)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_140_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 42226714 42226714) (.lf 47009814 48685402)) (.spT (.lf 42263427 42263427) (.lf 47078743 48731355))) (.spC (.spT (.lf 42301236 42301236) (.lf 47124741 48777353)) (.spT (.lf 42340132 42340132) (.lf 47193805 48823395)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_140 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41694273 41694273) (.lf 45877340 48050280)) (.spT (.lf 41694784 41694784) (.lf 45899752 48050280))) (.spC (.spT (.lf 41696840 41696840) (.lf 45922164 48050280)) (.spT (.lf 41700418 41700418) (.lf 45944598 48050280)))) (.spC (.spC (.spT (.lf 41705492 41705492) (.lf 45967032 48050269)) (.spT (.lf 41712040 41712040) (.lf 46011944 48072725))) (.spC (.spT (.lf 41720040 41720040) (.lf 46034399 48095191)) (.spT (.lf 41729471 41729471) (.lf 46056888 48095191))))) (.spC (.spC (.spC (.spT (.lf 41740311 41740311) (.lf 46101998 48117680)) (.spT (.lf 41752541 41752541) (.lf 46124509 48117680))) (.spC (.spT (.lf 41766142 41766142) (.lf 46169596 48140213)) (.spT (.lf 41781094 41781094) (.lf 46192140 48162757)))) (.spC (.spC (.spT (.lf 41797379 41797379) (.lf 46237205 48185278)) (.spT (.lf 41814981 41814981) (.lf 46282381 48207866))) (.spC (.spT (.lf 41833881 41833881) (.lf 46327590 48230476)) (.spT (.lf 41854065 41854065) (.lf 46350210 48253097)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41875516 41875516) (.lf 46393870 48274773)) (.spT (.lf 41898219 41898219) (.lf 46439198 48297437))) (.spC (.spT (.lf 41922159 41922159) (.lf 46484571 48320123)) (.spT (.lf 41947322 41947322) (.lf 46529988 48365541)))) (.spC (.spC (.spT (.lf 41973694 41973694) (.lf 46575273 48388150)) (.spT (.lf 42001263 42001263) (.lf 46643565 48433678))) (.spC (.spT (.lf 42030015 42030015) (.lf 46689093 48456431)) (.spT (.lf 42059938 42059938) (.lf 46734710 48502048))))) (.spC (.spC (.spC (.spT (.lf 42091019 42091019) (.lf 46780944 48525216)) (.spT (.lf 42123249 42123249) (.lf 46849538 48570945))) (.spC (.spT (.lf 42156615 42156615) (.lf 46895312 48593832)) (.spT (.lf 42191107 42191107) (.lf 46964040 48639650)))) (.spC (.spC (.spT (.lf 42226714 42226714) (.lf 47009814 48685402)) (.spT (.lf 42263427 42263427) (.lf 47078743 48731355))) (.spC (.spT (.lf 42301236 42301236) (.lf 47124741 48777353)) (.spT (.lf 42340132 42340132) (.lf 47193805 48823395))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B1b_sub_140_p0 c4_B1b_sub_140_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B1b_sub_140_p2 c4_B1b_sub_140_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B1b_sub_140_p4 c4_B1b_sub_140_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B1b_sub_140_p6 c4_B1b_sub_140_p7)))

private theorem c4_B1b_sub_141_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67117146 70357052) (.lf 91022964 91022964)) (.spT (.lf 69222259 69222259) (.lf 91241313 91241313))) (.spC (.spT (.lf 69353570 69353570) (.lf 91469560 91469560)) (.spT (.lf 69492850 69492850) (.lf 91707468 91707468)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_141_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69639901 69639901) (.lf 91954819 91954819)) (.spT (.lf 69794541 69794541) (.lf 92211414 92211414))) (.spC (.spT (.lf 69956600 69956600) (.lf 92477066 92477066)) (.spT (.lf 70125920 70125920) (.lf 92751605 92751605)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_141_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70302358 70302358) (.lf 93034875 93034875)) (.spT (.lf 70485778 70485778) (.lf 93326730 93326730))) (.spC (.spT (.lf 70676058 70676058) (.lf 93627041 93627041)) (.spT (.lf 70873083 70873083) (.lf 93935686 93935686)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_141_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71076750 71076750) (.lf 94252556 94252556)) (.spT (.lf 71286961 71286961) (.lf 94577554 94577554))) (.spC (.spT (.lf 71503631 71503631) (.lf 94910590 94910590)) (.spT (.lf 71726679 71726679) (.lf 95251583 95251583)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_141 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67117146 70357052) (.lf 91022964 91022964)) (.spT (.lf 69222259 69222259) (.lf 91241313 91241313))) (.spC (.spT (.lf 69353570 69353570) (.lf 91469560 91469560)) (.spT (.lf 69492850 69492850) (.lf 91707468 91707468)))) (.spC (.spC (.spT (.lf 69639901 69639901) (.lf 91954819 91954819)) (.spT (.lf 69794541 69794541) (.lf 92211414 92211414))) (.spC (.spT (.lf 69956600 69956600) (.lf 92477066 92477066)) (.spT (.lf 70125920 70125920) (.lf 92751605 92751605))))) (.spC (.spC (.spC (.spT (.lf 70302358 70302358) (.lf 93034875 93034875)) (.spT (.lf 70485778 70485778) (.lf 93326730 93326730))) (.spC (.spT (.lf 70676058 70676058) (.lf 93627041 93627041)) (.spT (.lf 70873083 70873083) (.lf 93935686 93935686)))) (.spC (.spC (.spT (.lf 71076750 71076750) (.lf 94252556 94252556)) (.spT (.lf 71286961 71286961) (.lf 94577554 94577554))) (.spC (.spT (.lf 71503631 71503631) (.lf 94910590 94910590)) (.spT (.lf 71726679 71726679) (.lf 95251583 95251583)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B1b_sub_141_p0 c4_B1b_sub_141_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B1b_sub_141_p2 c4_B1b_sub_141_p3))

private theorem c4_B1b_sub_142_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112946799 112946799) (.lf 120064939 126400268)) (.spT (.lf 113260368 113260368) (.lf 120535321 126753054))) (.lf 168030187 168030187)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113585549 113585549) (.lf 120888539 127065555)) (.spT (.lf 113922085 113922085) (.lf 121303150 127420935))) (.lf 169165146 169165146)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114269737 114269737) (.lf 121752526 127723942)) (.spT (.lf 114628287 114628287) (.lf 122168469 128080465))) (.lf 170361887 170361887)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114997533 114997533) (.lf 122707447 128468965)) (.spT (.lf 115377290 115377290) (.lf 123126653 128888171))) (.lf 171618292 171618292)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p4 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115767391 115767391) (.lf 123665169 129255099)) (.spT (.lf 116167682 116167682) (.lf 124088059 129677989))) (.lf 172932608 172932608)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p5 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116578023 116578023) (.lf 124634796 130061489)) (.spT (.lf 116998288 116998288) (.lf 125122126 130487904))) (.lf 174303407 174303407)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p6 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117428363 117428363) (.lf 125673431 130936556)) (.spT (.lf 117868147 117868147) (.lf 126164823 131366524))) (.lf 175729552 175729552)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_142_p7 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 118317548 118317548) (.lf 126845068 131800648)) (.spT (.lf 118776487 118776487) (.lf 127341041 132296621))) (.lf 177210165 177210165)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_142 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 112946799 112946799) (.lf 120064939 126400268)) (.spT (.lf 113260368 113260368) (.lf 120535321 126753054))) (.lf 168030187 168030187)) (.spT (.spC (.spT (.lf 113585549 113585549) (.lf 120888539 127065555)) (.spT (.lf 113922085 113922085) (.lf 121303150 127420935))) (.lf 169165146 169165146))) (.spC (.spT (.spC (.spT (.lf 114269737 114269737) (.lf 121752526 127723942)) (.spT (.lf 114628287 114628287) (.lf 122168469 128080465))) (.lf 170361887 170361887)) (.spT (.spC (.spT (.lf 114997533 114997533) (.lf 122707447 128468965)) (.spT (.lf 115377290 115377290) (.lf 123126653 128888171))) (.lf 171618292 171618292)))) (.spC (.spC (.spT (.spC (.spT (.lf 115767391 115767391) (.lf 123665169 129255099)) (.spT (.lf 116167682 116167682) (.lf 124088059 129677989))) (.lf 172932608 172932608)) (.spT (.spC (.spT (.lf 116578023 116578023) (.lf 124634796 130061489)) (.spT (.lf 116998288 116998288) (.lf 125122126 130487904))) (.lf 174303407 174303407))) (.spC (.spT (.spC (.spT (.lf 117428363 117428363) (.lf 125673431 130936556)) (.spT (.lf 117868147 117868147) (.lf 126164823 131366524))) (.lf 175729552 175729552)) (.spT (.spC (.spT (.lf 118317548 118317548) (.lf 126845068 131800648)) (.spT (.lf 118776487 118776487) (.lf 127341041 132296621))) (.lf 177210165 177210165))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B1b_sub_142_p0 c4_B1b_sub_142_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B1b_sub_142_p2 c4_B1b_sub_142_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B1b_sub_142_p4 c4_B1b_sub_142_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B1b_sub_142_p6 c4_B1b_sub_142_p7)))

private theorem c4_B1b_sub_143_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 211972645 211972645) (.lf 225465678 239180429)) (.spT (.lf 213495332 213495332) (.lf 227455081 240727743))) (.lf 310183137 330406430)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_143_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 215093267 215093267) (.lf 229240007 242411261)) (.spT (.lf 216764039 216764039) (.lf 231491873 243987568))) (.lf 328262010 328262010)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_143_p2 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 218505677 218505677) (.lf 233523485 245844326)) (.spT (.lf 220316596 220316596) (.lf 235588035 247450086))) (.lf 333881402 333881402)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_143_p3 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 222195557 222195557) (.lf 237895552 249340776)) (.spT (.lf 224141632 224141632) (.lf 240234742 251329087))) (.lf 339903142 339903142)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_143 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 211972645 211972645) (.lf 225465678 239180429)) (.spT (.lf 213495332 213495332) (.lf 227455081 240727743))) (.lf 310183137 330406430)) (.spT (.spC (.spT (.lf 215093267 215093267) (.lf 229240007 242411261)) (.spT (.lf 216764039 216764039) (.lf 231491873 243987568))) (.lf 328262010 328262010))) (.spC (.spT (.spC (.spT (.lf 218505677 218505677) (.lf 233523485 245844326)) (.spT (.lf 220316596 220316596) (.lf 235588035 247450086))) (.lf 333881402 333881402)) (.spT (.spC (.spT (.lf 222195557 222195557) (.lf 237895552 249340776)) (.spT (.lf 224141632 224141632) (.lf 240234742 251329087))) (.lf 339903142 339903142)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B1b_sub_143_p0 c4_B1b_sub_143_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B1b_sub_143_p2 c4_B1b_sub_143_p3))

private theorem c4_B1b_sub_144_p0 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393116350 420880693) (.lf 433783558 466631303)) (.spT (.lf 400885447 426834769) (.lf 442356356 473489541))) (.spC (.lf 601492880 654978841) (.lf 601492880 654978841))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_144_p1 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 408778355 433080183) (.lf 451065772 480653526)) (.spT (.lf 416361641 440569450) (.lf 460425832 488230717))) (.spC (.lf 625456740 673170325) (.lf 625456740 673170325))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_144 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393116350 420880693) (.lf 433783558 466631303)) (.spT (.lf 400885447 426834769) (.lf 442356356 473489541))) (.spC (.lf 601492880 654978841) (.lf 601492880 654978841))) (.spT (.spC (.spT (.lf 408778355 433080183) (.lf 451065772 480653526)) (.spT (.lf 416361641 440569450) (.lf 460425832 488230717))) (.spC (.lf 625456740 673170325) (.lf 625456740 673170325)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) c4_B1b_sub_144_p0 c4_B1b_sub_144_p1)

theorem c4_B1b_sub_145 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761285371 836353019) (.lf 840039030 928232288)) (.spT (.lf 793195536 861071607) (.lf 875250247 953383157))) (.spC (.spT (.lf 1068701881 1200482372) (.lf 1142328524 1291957899)) (.lf 1165084072 1305611227))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_146 :
    evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1452316832 1664887831) (.lf 1452316832 1664887831)) (.spC (.lf 1725402048 2012450833) (.lf 1725402048 2012450833))) (.spT (.spC (.lf 1968964157 2344116778) (.lf 1968964157 2344116778)) (.spC (.lf 2201326387 2666162675) (.lf 2243269427 2682939891)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s2_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41694273 41694273) (.lf 45877340 48050280)) (.spT (.lf 41694784 41694784) (.lf 45899752 48050280))) (.spC (.spT (.lf 41696840 41696840) (.lf 45922164 48050280)) (.spT (.lf 41700418 41700418) (.lf 45944598 48050280)))) (.spC (.spC (.spT (.lf 41705492 41705492) (.lf 45967032 48050269)) (.spT (.lf 41712040 41712040) (.lf 46011944 48072725))) (.spC (.spT (.lf 41720040 41720040) (.lf 46034399 48095191)) (.spT (.lf 41729471 41729471) (.lf 46056888 48095191))))) (.spC (.spC (.spC (.spT (.lf 41740311 41740311) (.lf 46101998 48117680)) (.spT (.lf 41752541 41752541) (.lf 46124509 48117680))) (.spC (.spT (.lf 41766142 41766142) (.lf 46169596 48140213)) (.spT (.lf 41781094 41781094) (.lf 46192140 48162757)))) (.spC (.spC (.spT (.lf 41797379 41797379) (.lf 46237205 48185278)) (.spT (.lf 41814981 41814981) (.lf 46282381 48207866))) (.spC (.spT (.lf 41833881 41833881) (.lf 46327590 48230476)) (.spT (.lf 41854065 41854065) (.lf 46350210 48253097)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41875516 41875516) (.lf 46393870 48274773)) (.spT (.lf 41898219 41898219) (.lf 46439198 48297437))) (.spC (.spT (.lf 41922159 41922159) (.lf 46484571 48320123)) (.spT (.lf 41947322 41947322) (.lf 46529988 48365541)))) (.spC (.spC (.spT (.lf 41973694 41973694) (.lf 46575273 48388150)) (.spT (.lf 42001263 42001263) (.lf 46643565 48433678))) (.spC (.spT (.lf 42030015 42030015) (.lf 46689093 48456431)) (.spT (.lf 42059938 42059938) (.lf 46734710 48502048))))) (.spC (.spC (.spC (.spT (.lf 42091019 42091019) (.lf 46780944 48525216)) (.spT (.lf 42123249 42123249) (.lf 46849538 48570945))) (.spC (.spT (.lf 42156615 42156615) (.lf 46895312 48593832)) (.spT (.lf 42191107 42191107) (.lf 46964040 48639650)))) (.spC (.spC (.spT (.lf 42226714 42226714) (.lf 47009814 48685402)) (.spT (.lf 42263427 42263427) (.lf 47078743 48731355))) (.spC (.spT (.lf 42301236 42301236) (.lf 47124741 48777353)) (.spT (.lf 42340132 42340132) (.lf 47193805 48823395))))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 67117146 70357052) (.lf 91022964 91022964)) (.spT (.lf 69222259 69222259) (.lf 91241313 91241313))) (.spC (.spT (.lf 69353570 69353570) (.lf 91469560 91469560)) (.spT (.lf 69492850 69492850) (.lf 91707468 91707468)))) (.spC (.spC (.spT (.lf 69639901 69639901) (.lf 91954819 91954819)) (.spT (.lf 69794541 69794541) (.lf 92211414 92211414))) (.spC (.spT (.lf 69956600 69956600) (.lf 92477066 92477066)) (.spT (.lf 70125920 70125920) (.lf 92751605 92751605))))) (.spC (.spC (.spC (.spT (.lf 70302358 70302358) (.lf 93034875 93034875)) (.spT (.lf 70485778 70485778) (.lf 93326730 93326730))) (.spC (.spT (.lf 70676058 70676058) (.lf 93627041 93627041)) (.spT (.lf 70873083 70873083) (.lf 93935686 93935686)))) (.spC (.spC (.spT (.lf 71076750 71076750) (.lf 94252556 94252556)) (.spT (.lf 71286961 71286961) (.lf 94577554 94577554))) (.spC (.spT (.lf 71503631 71503631) (.lf 94910590 94910590)) (.spT (.lf 71726679 71726679) (.lf 95251583 95251583)))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 112946799 112946799) (.lf 120064939 126400268)) (.spT (.lf 113260368 113260368) (.lf 120535321 126753054))) (.lf 168030187 168030187)) (.spT (.spC (.spT (.lf 113585549 113585549) (.lf 120888539 127065555)) (.spT (.lf 113922085 113922085) (.lf 121303150 127420935))) (.lf 169165146 169165146))) (.spC (.spT (.spC (.spT (.lf 114269737 114269737) (.lf 121752526 127723942)) (.spT (.lf 114628287 114628287) (.lf 122168469 128080465))) (.lf 170361887 170361887)) (.spT (.spC (.spT (.lf 114997533 114997533) (.lf 122707447 128468965)) (.spT (.lf 115377290 115377290) (.lf 123126653 128888171))) (.lf 171618292 171618292)))) (.spC (.spC (.spT (.spC (.spT (.lf 115767391 115767391) (.lf 123665169 129255099)) (.spT (.lf 116167682 116167682) (.lf 124088059 129677989))) (.lf 172932608 172932608)) (.spT (.spC (.spT (.lf 116578023 116578023) (.lf 124634796 130061489)) (.spT (.lf 116998288 116998288) (.lf 125122126 130487904))) (.lf 174303407 174303407))) (.spC (.spT (.spC (.spT (.lf 117428363 117428363) (.lf 125673431 130936556)) (.spT (.lf 117868147 117868147) (.lf 126164823 131366524))) (.lf 175729552 175729552)) (.spT (.spC (.spT (.lf 118317548 118317548) (.lf 126845068 131800648)) (.spT (.lf 118776487 118776487) (.lf 127341041 132296621))) (.lf 177210165 177210165))))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 211972645 211972645) (.lf 225465678 239180429)) (.spT (.lf 213495332 213495332) (.lf 227455081 240727743))) (.lf 310183137 330406430)) (.spT (.spC (.spT (.lf 215093267 215093267) (.lf 229240007 242411261)) (.spT (.lf 216764039 216764039) (.lf 231491873 243987568))) (.lf 328262010 328262010))) (.spC (.spT (.spC (.spT (.lf 218505677 218505677) (.lf 233523485 245844326)) (.spT (.lf 220316596 220316596) (.lf 235588035 247450086))) (.lf 333881402 333881402)) (.spT (.spC (.spT (.lf 222195557 222195557) (.lf 237895552 249340776)) (.spT (.lf 224141632 224141632) (.lf 240234742 251329087))) (.lf 339903142 339903142)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 393116350 420880693) (.lf 433783558 466631303)) (.spT (.lf 400885447 426834769) (.lf 442356356 473489541))) (.spC (.lf 601492880 654978841) (.lf 601492880 654978841))) (.spT (.spC (.spT (.lf 408778355 433080183) (.lf 451065772 480653526)) (.spT (.lf 416361641 440569450) (.lf 460425832 488230717))) (.spC (.lf 625456740 673170325) (.lf 625456740 673170325)))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761285371 836353019) (.lf 840039030 928232288)) (.spT (.lf 793195536 861071607) (.lf 875250247 953383157))) (.spC (.spT (.lf 1068701881 1200482372) (.lf 1142328524 1291957899)) (.lf 1165084072 1305611227))) = true) ∧
    (evalC4Tree fn4_B1b_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1452316832 1664887831) (.lf 1452316832 1664887831)) (.spC (.lf 1725402048 2012450833) (.lf 1725402048 2012450833))) (.spT (.spC (.lf 1968964157 2344116778) (.lf 1968964157 2344116778)) (.spC (.lf 2201326387 2666162675) (.lf 2243269427 2682939891)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 5 16)) (B.ofRat 3 8)))) = true) :=
  ⟨c4_B1b_sub_140, c4_B1b_sub_141, c4_B1b_sub_142, c4_B1b_sub_143, c4_B1b_sub_144, c4_B1b_sub_145, c4_B1b_sub_146, c4_B1b_bot_s2_0⟩
