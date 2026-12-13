-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P08_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:12:31.503186+00:00
-- url     : https://prove2.me/submissions/3552aced-7ab9-4089-9309-82b5e4f98c90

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

private theorem c4_B0a_sub_123_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53793407 53793407) (.lf 63727870 63727870)) (.spT (.lf 53703941 53703941) (.lf 63631363 63631363))) (.spC (.spT (.lf 73662332 73662332) (.lf 78120427 79106538)) (.spT (.lf 73558785 73558785) (.lf 78044138 79030249)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53617040 53617040) (.lf 63537777 63537777)) (.spT (.lf 53532640 53532640) (.lf 63447038 63447038))) (.spC (.spT (.lf 73458514 73458514) (.lf 77929927 78915481)) (.spT (.lf 73361435 73361435) (.lf 77815827 78801382)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53450681 53450681) (.lf 63359076 63359076)) (.spT (.lf 53371102 53371102) (.lf 63273824 63273824))) (.spC (.spT (.lf 73267471 73267471) (.lf 77739871 78724870)) (.spT (.lf 73176545 73176545) (.lf 77626105 78611105)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53293846 53293846) (.lf 63191215 63191215)) (.spT (.lf 53218857 53218857) (.lf 63111186 63111186))) (.spC (.spT (.lf 73088584 73088584) (.lf 77550354 78534892)) (.spT (.lf 73003516 73003516) (.lf 77474695 78459233)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53146080 53146080) (.lf 63033676 63033676)) (.spT (.lf 53075464 53075464) (.lf 62958626 62958626))) (.spC (.spT (.lf 72921272 72921272) (.lf 77361276 78345354)) (.spT (.lf 72841787 72841787) (.lf 77285802 78269879)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 53006959 53006959) (.lf 62885977 62885977)) (.spT (.lf 52940515 52940515) (.lf 62815675 62815675))) (.spC (.spT (.lf 72764995 72764995) (.lf 77210254 78193964)) (.spT (.lf 72690835 72690835) (.lf 77134927 78118637)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52876085 52876085) (.lf 62747665 62747665)) (.spT (.lf 52813623 52813623) (.lf 62681896 62681896))) (.spC (.spT (.lf 72619246 72619246) (.lf 77059783 78043126)) (.spT (.lf 72550169 72550169) (.lf 76984602 77967946)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_123_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52753086 52753086) (.lf 62618318 62618318)) (.spT (.lf 52694430 52694430) (.lf 62556880 62556880))) (.spC (.spT (.lf 72483549 72483549) (.lf 76909422 77892309)) (.spT (.lf 72419331 72419331) (.lf 76834425 77817312)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_123 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 53793407 53793407) (.lf 63727870 63727870)) (.spT (.lf 53703941 53703941) (.lf 63631363 63631363))) (.spC (.spT (.lf 73662332 73662332) (.lf 78120427 79106538)) (.spT (.lf 73558785 73558785) (.lf 78044138 79030249)))) (.spT (.spC (.spT (.lf 53617040 53617040) (.lf 63537777 63537777)) (.spT (.lf 53532640 53532640) (.lf 63447038 63447038))) (.spC (.spT (.lf 73458514 73458514) (.lf 77929927 78915481)) (.spT (.lf 73361435 73361435) (.lf 77815827 78801382))))) (.spC (.spT (.spC (.spT (.lf 53450681 53450681) (.lf 63359076 63359076)) (.spT (.lf 53371102 53371102) (.lf 63273824 63273824))) (.spC (.spT (.lf 73267471 73267471) (.lf 77739871 78724870)) (.spT (.lf 73176545 73176545) (.lf 77626105 78611105)))) (.spT (.spC (.spT (.lf 53293846 53293846) (.lf 63191215 63191215)) (.spT (.lf 53218857 53218857) (.lf 63111186 63111186))) (.spC (.spT (.lf 73088584 73088584) (.lf 77550354 78534892)) (.spT (.lf 73003516 73003516) (.lf 77474695 78459233)))))) (.spC (.spC (.spT (.spC (.spT (.lf 53146080 53146080) (.lf 63033676 63033676)) (.spT (.lf 53075464 53075464) (.lf 62958626 62958626))) (.spC (.spT (.lf 72921272 72921272) (.lf 77361276 78345354)) (.spT (.lf 72841787 72841787) (.lf 77285802 78269879)))) (.spT (.spC (.spT (.lf 53006959 53006959) (.lf 62885977 62885977)) (.spT (.lf 52940515 52940515) (.lf 62815675 62815675))) (.spC (.spT (.lf 72764995 72764995) (.lf 77210254 78193964)) (.spT (.lf 72690835 72690835) (.lf 77134927 78118637))))) (.spC (.spT (.spC (.spT (.lf 52876085 52876085) (.lf 62747665 62747665)) (.spT (.lf 52813623 52813623) (.lf 62681896 62681896))) (.spC (.spT (.lf 72619246 72619246) (.lf 77059783 78043126)) (.spT (.lf 72550169 72550169) (.lf 76984602 77967946)))) (.spT (.spC (.spT (.lf 52753086 52753086) (.lf 62618318 62618318)) (.spT (.lf 52694430 52694430) (.lf 62556880 62556880))) (.spC (.spT (.lf 72483549 72483549) (.lf 76909422 77892309)) (.spT (.lf 72419331 72419331) (.lf 76834425 77817312))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) c4_B0a_sub_123_p0 c4_B0a_sub_123_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) c4_B0a_sub_123_p2 c4_B0a_sub_123_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) c4_B0a_sub_123_p4 c4_B0a_sub_123_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) c4_B0a_sub_123_p6 c4_B0a_sub_123_p7)))

private theorem c4_B0a_sub_124_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112537967 112537967) (.lf 134489457 134489457)) (.spT (.lf 111398985 111398985) (.lf 133169130 133169130))) (.spC (.spT (.lf 156440947 156440947) (.lf 165196535 169796064)) (.spT (.lf 154939275 154939275) (.lf 163512492 168112022)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110337889 110337889) (.lf 131940028 131940028)) (.spT (.lf 109348207 109348207) (.lf 130794564 130794564))) (.spC (.spT (.lf 153542166 153542166) (.lf 162118443 166580954)) (.spT (.lf 152240922 152240922) (.lf 160699119 165161629)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108424168 108424168) (.lf 129725978 129725978)) (.spT (.lf 107560613 107560613) (.lf 128728221 128728221))) (.spC (.spT (.lf 151027788 151027788) (.lf 159538123 163759586)) (.spT (.lf 149895829 149895829) (.lf 158450716 162516835)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106752911 106752911) (.lf 127795870 127795870)) (.spT (.lf 105996899 105996899) (.lf 126924044 126924044))) (.spC (.spT (.lf 148838828 148838828) (.lf 157295464 161367687)) (.spT (.lf 147851188 147851188) (.lf 156299923 160295566)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105288820 105288820) (.lf 126108342 126108342)) (.spT (.lf 104625275 104625275) (.lf 125344783 125344783))) (.spC (.spT (.lf 146927864 146927864) (.lf 155357371 159294593)) (.spT (.lf 146064291 146064291) (.lf 154524558 158310360)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 104003184 104003184) (.lf 124629759 124629759)) (.spT (.lf 103419748 103419748) (.lf 123959988 123959988))) (.spC (.spT (.lf 145256333 145256333) (.lf 153658163 157441978)) (.spT (.lf 144500228 144500228) (.lf 152908611 156542515)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102872417 102872417) (.lf 123332486 123332486)) (.spT (.lf 102358862 102358862) (.lf 122744524 122744524))) (.spC (.spT (.lf 143792555 143792555) (.lf 152161597 155818781)) (.spT (.lf 143130187 143130187) (.lf 151567796 155150755)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_124_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101876955 101876955) (.lf 122193611 122193611)) (.spT (.lf 101424746 101424746) (.lf 121677460 121677460))) (.spC (.spT (.lf 142510266 142510266) (.lf 150905606 154405984)) (.spT (.lf 141930174 141930174) (.lf 150390570 153817371)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_124 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 112537967 112537967) (.lf 134489457 134489457)) (.spT (.lf 111398985 111398985) (.lf 133169130 133169130))) (.spC (.spT (.lf 156440947 156440947) (.lf 165196535 169796064)) (.spT (.lf 154939275 154939275) (.lf 163512492 168112022)))) (.spT (.spC (.spT (.lf 110337889 110337889) (.lf 131940028 131940028)) (.spT (.lf 109348207 109348207) (.lf 130794564 130794564))) (.spC (.spT (.lf 153542166 153542166) (.lf 162118443 166580954)) (.spT (.lf 152240922 152240922) (.lf 160699119 165161629))))) (.spC (.spT (.spC (.spT (.lf 108424168 108424168) (.lf 129725978 129725978)) (.spT (.lf 107560613 107560613) (.lf 128728221 128728221))) (.spC (.spT (.lf 151027788 151027788) (.lf 159538123 163759586)) (.spT (.lf 149895829 149895829) (.lf 158450716 162516835)))) (.spT (.spC (.spT (.lf 106752911 106752911) (.lf 127795870 127795870)) (.spT (.lf 105996899 105996899) (.lf 126924044 126924044))) (.spC (.spT (.lf 148838828 148838828) (.lf 157295464 161367687)) (.spT (.lf 147851188 147851188) (.lf 156299923 160295566)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105288820 105288820) (.lf 126108342 126108342)) (.spT (.lf 104625275 104625275) (.lf 125344783 125344783))) (.spC (.spT (.lf 146927864 146927864) (.lf 155357371 159294593)) (.spT (.lf 146064291 146064291) (.lf 154524558 158310360)))) (.spT (.spC (.spT (.lf 104003184 104003184) (.lf 124629759 124629759)) (.spT (.lf 103419748 103419748) (.lf 123959988 123959988))) (.spC (.spT (.lf 145256333 145256333) (.lf 153658163 157441978)) (.spT (.lf 144500228 144500228) (.lf 152908611 156542515))))) (.spC (.spT (.spC (.spT (.lf 102872417 102872417) (.lf 123332486 123332486)) (.spT (.lf 102358862 102358862) (.lf 122744524 122744524))) (.spC (.spT (.lf 143792555 143792555) (.lf 152161597 155818781)) (.spT (.lf 143130187 143130187) (.lf 151567796 155150755)))) (.spT (.spC (.spT (.lf 101876955 101876955) (.lf 122193611 122193611)) (.spT (.lf 101424746 101424746) (.lf 121677460 121677460))) (.spC (.spT (.lf 142510266 142510266) (.lf 150905606 154405984)) (.spT (.lf 141930174 141930174) (.lf 150390570 153817371))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) c4_B0a_sub_124_p0 c4_B0a_sub_124_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) c4_B0a_sub_124_p2 c4_B0a_sub_124_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) c4_B0a_sub_124_p4 c4_B0a_sub_124_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) c4_B0a_sub_124_p6 c4_B0a_sub_124_p7)))

private theorem c4_B0a_sub_125_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101000444 101000444) (.lf 121193976 121193976)) (.spT (.lf 100602401 100602401) (.lf 120741229 120741229))) (.spC (.spT (.lf 141387508 141387508) (.lf 149829217 153124927)) (.spT (.lf 140880057 140880057) (.lf 149245088 152613814)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 100229101 100229101) (.lf 120317442 120317442)) (.spT (.lf 99879143 99879143) (.lf 119920977 119920977))) (.spC (.spT (.lf 140405784 140405784) (.lf 148808838 152036373)) (.spT (.lf 139962811 139962811) (.lf 148446067 151601047)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 99551233 99551233) (.lf 119550318 119550318)) (.spT (.lf 99244173 99244173) (.lf 119204062 119204062))) (.spC (.spT (.lf 139549403 139549403) (.lf 148013266 151110759)) (.spT (.lf 139163951 139163951) (.lf 147580479 150750103)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98956854 98956854) (.lf 118880911 118880911)) (.spT (.lf 98688245 98688245) (.lf 118579658 118579658))) (.spC (.spT (.lf 138804968 138804968) (.lf 147220876 150252134)) (.spT (.lf 138471072 138471072) (.lf 146861976 149893234)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 98437388 98437388) (.lf 118299183 118299183)) (.spT (.lf 98203392 98203392) (.lf 118038441 118038441))) (.spC (.spT (.lf 138160978 138160978) (.lf 146578293 149536811)) (.spT (.lf 137873491 137873491) (.lf 146292565 149251084)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 97985427 97985427) (.lf 117796463 117796463)) (.spT (.lf 97782719 97782719) (.lf 117572340 117572340))) (.spC (.spT (.lf 137607498 137607498) (.lf 146077991 148971889)) (.spT (.lf 137361961 137361961) (.lf 145793377 148687275)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 97594544 97594544) (.lf 117365227 117365227)) (.spT (.lf 97420225 97420225) (.lf 117174333 117174333))) (.spC (.spT (.lf 137135911 137135911) (.lf 145580157 148462194)) (.spT (.lf 136928441 136928441) (.lf 145367424 148249461)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_125_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 97259130 97259130) (.lf 116998916 116998916)) (.spT (.lf 97110666 97110666) (.lf 116838283 116838283))) (.spC (.spT (.lf 136738702 136738702) (.lf 145154276 148034470)) (.spT (.lf 136565901 136565901) (.lf 144942166 147822360)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_125 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101000444 101000444) (.lf 121193976 121193976)) (.spT (.lf 100602401 100602401) (.lf 120741229 120741229))) (.spC (.spT (.lf 141387508 141387508) (.lf 149829217 153124927)) (.spT (.lf 140880057 140880057) (.lf 149245088 152613814)))) (.spT (.spC (.spT (.lf 100229101 100229101) (.lf 120317442 120317442)) (.spT (.lf 99879143 99879143) (.lf 119920977 119920977))) (.spC (.spT (.lf 140405784 140405784) (.lf 148808838 152036373)) (.spT (.lf 139962811 139962811) (.lf 148446067 151601047))))) (.spC (.spT (.spC (.spT (.lf 99551233 99551233) (.lf 119550318 119550318)) (.spT (.lf 99244173 99244173) (.lf 119204062 119204062))) (.spC (.spT (.lf 139549403 139549403) (.lf 148013266 151110759)) (.spT (.lf 139163951 139163951) (.lf 147580479 150750103)))) (.spT (.spC (.spT (.lf 98956854 98956854) (.lf 118880911 118880911)) (.spT (.lf 98688245 98688245) (.lf 118579658 118579658))) (.spC (.spT (.lf 138804968 138804968) (.lf 147220876 150252134)) (.spT (.lf 138471072 138471072) (.lf 146861976 149893234)))))) (.spC (.spC (.spT (.spC (.spT (.lf 98437388 98437388) (.lf 118299183 118299183)) (.spT (.lf 98203392 98203392) (.lf 118038441 118038441))) (.spC (.spT (.lf 138160978 138160978) (.lf 146578293 149536811)) (.spT (.lf 137873491 137873491) (.lf 146292565 149251084)))) (.spT (.spC (.spT (.lf 97985427 97985427) (.lf 117796463 117796463)) (.spT (.lf 97782719 97782719) (.lf 117572340 117572340))) (.spC (.spT (.lf 137607498 137607498) (.lf 146077991 148971889)) (.spT (.lf 137361961 137361961) (.lf 145793377 148687275))))) (.spC (.spT (.spC (.spT (.lf 97594544 97594544) (.lf 117365227 117365227)) (.spT (.lf 97420225 97420225) (.lf 117174333 117174333))) (.spC (.spT (.lf 137135911 137135911) (.lf 145580157 148462194)) (.spT (.lf 136928441 136928441) (.lf 145367424 148249461)))) (.spT (.spC (.spT (.lf 97259130 97259130) (.lf 116998916 116998916)) (.spT (.lf 97110666 97110666) (.lf 116838283 116838283))) (.spC (.spT (.lf 136738702 136738702) (.lf 145154276 148034470)) (.spT (.lf 136565901 136565901) (.lf 144942166 147822360))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) c4_B0a_sub_125_p0 c4_B0a_sub_125_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) c4_B0a_sub_125_p2 c4_B0a_sub_125_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) c4_B0a_sub_125_p4 c4_B0a_sub_125_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B0a_sub_125_p6 c4_B0a_sub_125_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 53793407 53793407) (.lf 63727870 63727870)) (.spT (.lf 53703941 53703941) (.lf 63631363 63631363))) (.spC (.spT (.lf 73662332 73662332) (.lf 78120427 79106538)) (.spT (.lf 73558785 73558785) (.lf 78044138 79030249)))) (.spT (.spC (.spT (.lf 53617040 53617040) (.lf 63537777 63537777)) (.spT (.lf 53532640 53532640) (.lf 63447038 63447038))) (.spC (.spT (.lf 73458514 73458514) (.lf 77929927 78915481)) (.spT (.lf 73361435 73361435) (.lf 77815827 78801382))))) (.spC (.spT (.spC (.spT (.lf 53450681 53450681) (.lf 63359076 63359076)) (.spT (.lf 53371102 53371102) (.lf 63273824 63273824))) (.spC (.spT (.lf 73267471 73267471) (.lf 77739871 78724870)) (.spT (.lf 73176545 73176545) (.lf 77626105 78611105)))) (.spT (.spC (.spT (.lf 53293846 53293846) (.lf 63191215 63191215)) (.spT (.lf 53218857 53218857) (.lf 63111186 63111186))) (.spC (.spT (.lf 73088584 73088584) (.lf 77550354 78534892)) (.spT (.lf 73003516 73003516) (.lf 77474695 78459233)))))) (.spC (.spC (.spT (.spC (.spT (.lf 53146080 53146080) (.lf 63033676 63033676)) (.spT (.lf 53075464 53075464) (.lf 62958626 62958626))) (.spC (.spT (.lf 72921272 72921272) (.lf 77361276 78345354)) (.spT (.lf 72841787 72841787) (.lf 77285802 78269879)))) (.spT (.spC (.spT (.lf 53006959 53006959) (.lf 62885977 62885977)) (.spT (.lf 52940515 52940515) (.lf 62815675 62815675))) (.spC (.spT (.lf 72764995 72764995) (.lf 77210254 78193964)) (.spT (.lf 72690835 72690835) (.lf 77134927 78118637))))) (.spC (.spT (.spC (.spT (.lf 52876085 52876085) (.lf 62747665 62747665)) (.spT (.lf 52813623 52813623) (.lf 62681896 62681896))) (.spC (.spT (.lf 72619246 72619246) (.lf 77059783 78043126)) (.spT (.lf 72550169 72550169) (.lf 76984602 77967946)))) (.spT (.spC (.spT (.lf 52753086 52753086) (.lf 62618318 62618318)) (.spT (.lf 52694430 52694430) (.lf 62556880 62556880))) (.spC (.spT (.lf 72483549 72483549) (.lf 76909422 77892309)) (.spT (.lf 72419331 72419331) (.lf 76834425 77817312))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 112537967 112537967) (.lf 134489457 134489457)) (.spT (.lf 111398985 111398985) (.lf 133169130 133169130))) (.spC (.spT (.lf 156440947 156440947) (.lf 165196535 169796064)) (.spT (.lf 154939275 154939275) (.lf 163512492 168112022)))) (.spT (.spC (.spT (.lf 110337889 110337889) (.lf 131940028 131940028)) (.spT (.lf 109348207 109348207) (.lf 130794564 130794564))) (.spC (.spT (.lf 153542166 153542166) (.lf 162118443 166580954)) (.spT (.lf 152240922 152240922) (.lf 160699119 165161629))))) (.spC (.spT (.spC (.spT (.lf 108424168 108424168) (.lf 129725978 129725978)) (.spT (.lf 107560613 107560613) (.lf 128728221 128728221))) (.spC (.spT (.lf 151027788 151027788) (.lf 159538123 163759586)) (.spT (.lf 149895829 149895829) (.lf 158450716 162516835)))) (.spT (.spC (.spT (.lf 106752911 106752911) (.lf 127795870 127795870)) (.spT (.lf 105996899 105996899) (.lf 126924044 126924044))) (.spC (.spT (.lf 148838828 148838828) (.lf 157295464 161367687)) (.spT (.lf 147851188 147851188) (.lf 156299923 160295566)))))) (.spC (.spC (.spT (.spC (.spT (.lf 105288820 105288820) (.lf 126108342 126108342)) (.spT (.lf 104625275 104625275) (.lf 125344783 125344783))) (.spC (.spT (.lf 146927864 146927864) (.lf 155357371 159294593)) (.spT (.lf 146064291 146064291) (.lf 154524558 158310360)))) (.spT (.spC (.spT (.lf 104003184 104003184) (.lf 124629759 124629759)) (.spT (.lf 103419748 103419748) (.lf 123959988 123959988))) (.spC (.spT (.lf 145256333 145256333) (.lf 153658163 157441978)) (.spT (.lf 144500228 144500228) (.lf 152908611 156542515))))) (.spC (.spT (.spC (.spT (.lf 102872417 102872417) (.lf 123332486 123332486)) (.spT (.lf 102358862 102358862) (.lf 122744524 122744524))) (.spC (.spT (.lf 143792555 143792555) (.lf 152161597 155818781)) (.spT (.lf 143130187 143130187) (.lf 151567796 155150755)))) (.spT (.spC (.spT (.lf 101876955 101876955) (.lf 122193611 122193611)) (.spT (.lf 101424746 101424746) (.lf 121677460 121677460))) (.spC (.spT (.lf 142510266 142510266) (.lf 150905606 154405984)) (.spT (.lf 141930174 141930174) (.lf 150390570 153817371))))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101000444 101000444) (.lf 121193976 121193976)) (.spT (.lf 100602401 100602401) (.lf 120741229 120741229))) (.spC (.spT (.lf 141387508 141387508) (.lf 149829217 153124927)) (.spT (.lf 140880057 140880057) (.lf 149245088 152613814)))) (.spT (.spC (.spT (.lf 100229101 100229101) (.lf 120317442 120317442)) (.spT (.lf 99879143 99879143) (.lf 119920977 119920977))) (.spC (.spT (.lf 140405784 140405784) (.lf 148808838 152036373)) (.spT (.lf 139962811 139962811) (.lf 148446067 151601047))))) (.spC (.spT (.spC (.spT (.lf 99551233 99551233) (.lf 119550318 119550318)) (.spT (.lf 99244173 99244173) (.lf 119204062 119204062))) (.spC (.spT (.lf 139549403 139549403) (.lf 148013266 151110759)) (.spT (.lf 139163951 139163951) (.lf 147580479 150750103)))) (.spT (.spC (.spT (.lf 98956854 98956854) (.lf 118880911 118880911)) (.spT (.lf 98688245 98688245) (.lf 118579658 118579658))) (.spC (.spT (.lf 138804968 138804968) (.lf 147220876 150252134)) (.spT (.lf 138471072 138471072) (.lf 146861976 149893234)))))) (.spC (.spC (.spT (.spC (.spT (.lf 98437388 98437388) (.lf 118299183 118299183)) (.spT (.lf 98203392 98203392) (.lf 118038441 118038441))) (.spC (.spT (.lf 138160978 138160978) (.lf 146578293 149536811)) (.spT (.lf 137873491 137873491) (.lf 146292565 149251084)))) (.spT (.spC (.spT (.lf 97985427 97985427) (.lf 117796463 117796463)) (.spT (.lf 97782719 97782719) (.lf 117572340 117572340))) (.spC (.spT (.lf 137607498 137607498) (.lf 146077991 148971889)) (.spT (.lf 137361961 137361961) (.lf 145793377 148687275))))) (.spC (.spT (.spC (.spT (.lf 97594544 97594544) (.lf 117365227 117365227)) (.spT (.lf 97420225 97420225) (.lf 117174333 117174333))) (.spC (.spT (.lf 137135911 137135911) (.lf 145580157 148462194)) (.spT (.lf 136928441 136928441) (.lf 145367424 148249461)))) (.spT (.spC (.spT (.lf 97259130 97259130) (.lf 116998916 116998916)) (.spT (.lf 97110666 97110666) (.lf 116838283 116838283))) (.spC (.spT (.lf 136738702 136738702) (.lf 145154276 148034470)) (.spT (.lf 136565901 136565901) (.lf 144942166 147822360))))))) = true) :=
  ⟨c4_B0a_sub_123, c4_B0a_sub_124, c4_B0a_sub_125⟩
