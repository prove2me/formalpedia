-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:21:59.899598+00:00
-- url     : https://prove2.me/submissions/935f179e-ceaa-46fb-993e-4162245745b6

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_83_p0 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36751247 47718885) (.lf 41629731 53898298)) (.spT (.lf 36823097 47503176) (.lf 41711119 53857605))) (.spC (.spT (.lf 36877143 47514296) (.lf 41772339 53796464)) (.spT (.lf 36931189 47464276) (.lf 41833559 53755651)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p1 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36985287 47414147) (.lf 41894839 53714738)) (.spT (.lf 37039492 47363980) (.lf 41956238 53673805))) (.spC (.spT (.lf 37093855 47313686) (.lf 42017818 53632772)) (.spT (.lf 37148218 47263372) (.lf 42079397 53591719)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p2 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37220875 47230325) (.lf 42161699 53571049)) (.spT (.lf 37275451 47221048) (.lf 42223520 53529835))) (.spC (.spT (.lf 37265697 47146762) (.lf 42306068 53509198)) (.spT (.lf 37361687 47137478) (.lf 42368070 53467863)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p3 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37393124 47063054) (.lf 42450730 53447246)) (.spT (.lf 37447952 47032945) (.lf 42512975 53426498))) (.spC (.spT (.lf 37521111 47062154) (.lf 42596028 53385002)) (.spT (.lf 37594430 47049799) (.lf 42679264 53385002)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p4 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37666453 47014759) (.lf 42761029 53362099)) (.spT (.lf 37721656 46984567) (.lf 42823698 53341210))) (.spC (.spT (.lf 37711599 46951250) (.lf 42907420 53320320)) (.spT (.lf 37785327 46917827) (.lf 42991305 53299349)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p5 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37859200 46884297) (.lf 43075356 53278295)) (.spT (.lf 37933216 46871797) (.lf 43159570 53278295))) (.spC (.spT (.lf 38007377 46838136) (.lf 43243949 53257160)) (.spT (.lf 38081682 46825587) (.lf 43328492 53257160)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p6 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38174848 46809614) (.lf 43434493 53256921)) (.spT (.lf 38249481 46797009) (.lf 43519409 53256921))) (.spC (.spT (.lf 38324260 46763109) (.lf 43604491 53235651)) (.spT (.lf 38399185 46750455) (.lf 43689740 53235651)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_83_p7 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38474002 46737819) (.lf 43774864 53235651)) (.spT (.lf 38568070 46807639) (.lf 43881893 53235651))) (.spC (.spT (.lf 38643472 46795072) (.lf 43967684 53235651)) (.spT (.lf 38737909 46693248) (.lf 44075132 53235651)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_83 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36751247 47718885) (.lf 41629731 53898298)) (.spT (.lf 36823097 47503176) (.lf 41711119 53857605))) (.spC (.spT (.lf 36877143 47514296) (.lf 41772339 53796464)) (.spT (.lf 36931189 47464276) (.lf 41833559 53755651)))) (.spC (.spC (.spT (.lf 36985287 47414147) (.lf 41894839 53714738)) (.spT (.lf 37039492 47363980) (.lf 41956238 53673805))) (.spC (.spT (.lf 37093855 47313686) (.lf 42017818 53632772)) (.spT (.lf 37148218 47263372) (.lf 42079397 53591719))))) (.spC (.spC (.spC (.spT (.lf 37220875 47230325) (.lf 42161699 53571049)) (.spT (.lf 37275451 47221048) (.lf 42223520 53529835))) (.spC (.spT (.lf 37265697 47146762) (.lf 42306068 53509198)) (.spT (.lf 37361687 47137478) (.lf 42368070 53467863)))) (.spC (.spC (.spT (.lf 37393124 47063054) (.lf 42450730 53447246)) (.spT (.lf 37447952 47032945) (.lf 42512975 53426498))) (.spC (.spT (.lf 37521111 47062154) (.lf 42596028 53385002)) (.spT (.lf 37594430 47049799) (.lf 42679264 53385002)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37666453 47014759) (.lf 42761029 53362099)) (.spT (.lf 37721656 46984567) (.lf 42823698 53341210))) (.spC (.spT (.lf 37711599 46951250) (.lf 42907420 53320320)) (.spT (.lf 37785327 46917827) (.lf 42991305 53299349)))) (.spC (.spC (.spT (.lf 37859200 46884297) (.lf 43075356 53278295)) (.spT (.lf 37933216 46871797) (.lf 43159570 53278295))) (.spC (.spT (.lf 38007377 46838136) (.lf 43243949 53257160)) (.spT (.lf 38081682 46825587) (.lf 43328492 53257160))))) (.spC (.spC (.spC (.spT (.lf 38174848 46809614) (.lf 43434493 53256921)) (.spT (.lf 38249481 46797009) (.lf 43519409 53256921))) (.spC (.spT (.lf 38324260 46763109) (.lf 43604491 53235651)) (.spT (.lf 38399185 46750455) (.lf 43689740 53235651)))) (.spC (.spC (.spT (.lf 38474002 46737819) (.lf 43774864 53235651)) (.spT (.lf 38568070 46807639) (.lf 43881893 53235651))) (.spC (.spT (.lf 38643472 46795072) (.lf 43967684 53235651)) (.spT (.lf 38737909 46693248) (.lf 44075132 53235651))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) c4_B11_sub_83_p0 c4_B11_sub_83_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) c4_B11_sub_83_p2 c4_B11_sub_83_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) c4_B11_sub_83_p4 c4_B11_sub_83_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) c4_B11_sub_83_p6 c4_B11_sub_83_p7)))

private theorem c4_B11_sub_84_p0 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60973481 79014437) (.lf 70629915 91429851)) (.spT (.lf 61241956 78925215) (.lf 70940908 91395297))) (.spC (.spT (.lf 61481712 78841841) (.lf 71218635 91360742)) (.spT (.lf 61503237 78500974) (.lf 71567404 91360742)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_84_p1 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 61803543 78437844) (.lf 71916850 91360403)) (.spT (.lf 62136308 78721107) (.lf 72304067 91430806))) (.spC (.spT (.lf 62663050 78671362) (.lf 72587062 91430806)) (.spT (.lf 62746085 78667474) (.lf 73013626 91501900)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_84_p2 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 63340238 78925024) (.lf 73371498 91535751)) (.spT (.lf 63506117 78899224) (.lf 73730458 91571647))) (.spC (.spT (.lf 63816635 78908983) (.lf 74090968 91643368)) (.spT (.lf 64191659 78979282) (.lf 74526371 91788502)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_84_p3 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64358623 78989780) (.lf 74890034 91861505)) (.spT (.lf 64736833 78987488) (.lf 75330132 91934854))) (.spC (.spT (.lf 65053368 79145667) (.lf 75698465 92008492)) (.spT (.lf 65435660 79218360) (.lf 76143314 92156775)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_84 :
    evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60973481 79014437) (.lf 70629915 91429851)) (.spT (.lf 61241956 78925215) (.lf 70940908 91395297))) (.spC (.spT (.lf 61481712 78841841) (.lf 71218635 91360742)) (.spT (.lf 61503237 78500974) (.lf 71567404 91360742)))) (.spC (.spC (.spT (.lf 61803543 78437844) (.lf 71916850 91360403)) (.spT (.lf 62136308 78721107) (.lf 72304067 91430806))) (.spC (.spT (.lf 62663050 78671362) (.lf 72587062 91430806)) (.spT (.lf 62746085 78667474) (.lf 73013626 91501900))))) (.spC (.spC (.spC (.spT (.lf 63340238 78925024) (.lf 73371498 91535751)) (.spT (.lf 63506117 78899224) (.lf 73730458 91571647))) (.spC (.spT (.lf 63816635 78908983) (.lf 74090968 91643368)) (.spT (.lf 64191659 78979282) (.lf 74526371 91788502)))) (.spC (.spC (.spT (.lf 64358623 78989780) (.lf 74890034 91861505)) (.spT (.lf 64736833 78987488) (.lf 75330132 91934854))) (.spC (.spT (.lf 65053368 79145667) (.lf 75698465 92008492)) (.spT (.lf 65435660 79218360) (.lf 76143314 92156775)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) c4_B11_sub_84_p0 c4_B11_sub_84_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) c4_B11_sub_84_p2 c4_B11_sub_84_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36751247 47718885) (.lf 41629731 53898298)) (.spT (.lf 36823097 47503176) (.lf 41711119 53857605))) (.spC (.spT (.lf 36877143 47514296) (.lf 41772339 53796464)) (.spT (.lf 36931189 47464276) (.lf 41833559 53755651)))) (.spC (.spC (.spT (.lf 36985287 47414147) (.lf 41894839 53714738)) (.spT (.lf 37039492 47363980) (.lf 41956238 53673805))) (.spC (.spT (.lf 37093855 47313686) (.lf 42017818 53632772)) (.spT (.lf 37148218 47263372) (.lf 42079397 53591719))))) (.spC (.spC (.spC (.spT (.lf 37220875 47230325) (.lf 42161699 53571049)) (.spT (.lf 37275451 47221048) (.lf 42223520 53529835))) (.spC (.spT (.lf 37265697 47146762) (.lf 42306068 53509198)) (.spT (.lf 37361687 47137478) (.lf 42368070 53467863)))) (.spC (.spC (.spT (.lf 37393124 47063054) (.lf 42450730 53447246)) (.spT (.lf 37447952 47032945) (.lf 42512975 53426498))) (.spC (.spT (.lf 37521111 47062154) (.lf 42596028 53385002)) (.spT (.lf 37594430 47049799) (.lf 42679264 53385002)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37666453 47014759) (.lf 42761029 53362099)) (.spT (.lf 37721656 46984567) (.lf 42823698 53341210))) (.spC (.spT (.lf 37711599 46951250) (.lf 42907420 53320320)) (.spT (.lf 37785327 46917827) (.lf 42991305 53299349)))) (.spC (.spC (.spT (.lf 37859200 46884297) (.lf 43075356 53278295)) (.spT (.lf 37933216 46871797) (.lf 43159570 53278295))) (.spC (.spT (.lf 38007377 46838136) (.lf 43243949 53257160)) (.spT (.lf 38081682 46825587) (.lf 43328492 53257160))))) (.spC (.spC (.spC (.spT (.lf 38174848 46809614) (.lf 43434493 53256921)) (.spT (.lf 38249481 46797009) (.lf 43519409 53256921))) (.spC (.spT (.lf 38324260 46763109) (.lf 43604491 53235651)) (.spT (.lf 38399185 46750455) (.lf 43689740 53235651)))) (.spC (.spC (.spT (.lf 38474002 46737819) (.lf 43774864 53235651)) (.spT (.lf 38568070 46807639) (.lf 43881893 53235651))) (.spC (.spT (.lf 38643472 46795072) (.lf 43967684 53235651)) (.spT (.lf 38737909 46693248) (.lf 44075132 53235651))))))) = true) ∧
    (evalC4Tree fn4_B11_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60973481 79014437) (.lf 70629915 91429851)) (.spT (.lf 61241956 78925215) (.lf 70940908 91395297))) (.spC (.spT (.lf 61481712 78841841) (.lf 71218635 91360742)) (.spT (.lf 61503237 78500974) (.lf 71567404 91360742)))) (.spC (.spC (.spT (.lf 61803543 78437844) (.lf 71916850 91360403)) (.spT (.lf 62136308 78721107) (.lf 72304067 91430806))) (.spC (.spT (.lf 62663050 78671362) (.lf 72587062 91430806)) (.spT (.lf 62746085 78667474) (.lf 73013626 91501900))))) (.spC (.spC (.spC (.spT (.lf 63340238 78925024) (.lf 73371498 91535751)) (.spT (.lf 63506117 78899224) (.lf 73730458 91571647))) (.spC (.spT (.lf 63816635 78908983) (.lf 74090968 91643368)) (.spT (.lf 64191659 78979282) (.lf 74526371 91788502)))) (.spC (.spC (.spT (.lf 64358623 78989780) (.lf 74890034 91861505)) (.spT (.lf 64736833 78987488) (.lf 75330132 91934854))) (.spC (.spT (.lf 65053368 79145667) (.lf 75698465 92008492)) (.spT (.lf 65435660 79218360) (.lf 76143314 92156775)))))) = true) :=
  ⟨c4_B11_sub_83, c4_B11_sub_84⟩
